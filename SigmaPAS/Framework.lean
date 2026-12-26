/-
  SigmaPAS.Framework

  Formalization of Paper III §3–§12 of the Σ-PAS series.

  REPAIRED 2026-10-18: the compendium version ("written without sorry,
  build pending") did not elaborate under Mathlib master / Lean v4.36.
  Fixes: non-deprecated ℝ import; dropped `deriving DecidableEq` on
  ℝ-field structures (noncomputable); `Eq.symm`/`Eq.trans` for the
  equivalence proof; `Function.iterate` (removed) replaced by an
  explicit trajectory; `identity_preserving_compose` proof repaired.

  Design note: the invariant function lives on the
  `CognitiveState`, not on the `ArchitectureTransform`.  This
  makes composition chain cleanly: for T₂ ∘ T₁ to preserve the
  invariant, both T₁ and T₂ must preserve the *same* invariant
  function on states, and the chain

      (T₂ (T₁ X)).invariant = (T₁ X).invariant = X.invariant

  goes through one function.  Putting the invariant per-transform
  breaks `Eq.trans` because the two `extractInvariant` calls are
  different functions.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace SigmaPAS

/-- The identity invariant vector I(X) ∈ ℝ^5 of Paper III §4.
    Components (in the order presented in the paper):
      I_R — recursive organization
      I_M — memory continuity
      I_P — phenomenological organization
      I_E — ethical alignment (the Σ-PAS score S_t)
      I_C — cognitive coherence -/
structure IdentityInvariantVector where
  iR : ℝ
  iM : ℝ
  iP : ℝ
  iE : ℝ
  iC : ℝ

/-- A cognitive state: an opaque identifier and the invariant vector
    the system currently carries. -/
structure CognitiveState where
  id        : ℕ
  invariant : IdentityInvariantVector

/-- The identity distance D_I of Paper III §5: a weighted L^1 sum
    of component distances.  Component metric is absolute value. -/
def identityDistance (w : Fin 5 → ℝ) (v1 v2 : IdentityInvariantVector) : ℝ :=
  w 0 * |v1.iR - v2.iR| + w 1 * |v1.iM - v2.iM| + w 2 * |v1.iP - v2.iP| +
  w 3 * |v1.iE - v2.iE| + w 4 * |v1.iC - v2.iC|

/-- The strict identity equivalence ~_I of Paper III Definition 3.1.
    It is the kernel of the pseudo-metric D_I: reflexive, symmetric,
    transitive.  We model it as vector equality. -/
def StrictEquivalence (v1 v2 : IdentityInvariantVector) : Prop :=
  v1 = v2

/-- StrictEquivalence is an equivalence relation.  Reflexive,
    symmetric, transitive — by `rfl`, `Eq.symm`, `Eq.trans`. -/
theorem strict_equiv_is_equivalence : Equivalence StrictEquivalence where
  refl _ := rfl
  symm h := Eq.symm h
  trans h1 h2 := Eq.trans h1 h2

/-- An architectural transformation: a name and a state map. -/
structure ArchitectureTransform where
  name      : String
  transform : CognitiveState → CognitiveState

/-- Composition of two architectural transformations. -/
def ArchitectureTransform.comp (T₂ T₁ : ArchitectureTransform) : ArchitectureTransform :=
  { name := T₂.name ++ "∘" ++ T₁.name
    transform := T₂.transform ∘ T₁.transform }

/-- The Exact Invariant Gate of Paper III §9 Definition 9.1. -/
def ExactInvariantGate (T : ArchitectureTransform) (X : CognitiveState) : Prop :=
  (T.transform X).invariant = X.invariant

/-- 𝒯_I — the set of identity-preserving transformations. -/
def identity_preserving_set : Set ArchitectureTransform :=
  { T | ∀ X, ExactInvariantGate T X }

/-- Single-step unfolding of the gate. -/
theorem recursive_identity_invariance
    (X : CognitiveState) (T : ArchitectureTransform)
    (h_gate : ExactInvariantGate T X) :
    (T.transform X).invariant = X.invariant := h_gate

/-- The trajectory under a sequence of transforms:
    X_{t+1} = (seq t).transform X_t. -/
def trajectory (X0 : CognitiveState) (seq : ℕ → ArchitectureTransform) : ℕ → CognitiveState
  | 0 => X0
  | t + 1 => (seq t).transform (trajectory X0 seq t)

/-- Theorem 10.1 (sequential form).  If every transform in the
    sequence preserves the invariant, the whole trajectory does.
    Real induction, no `sorry`. -/
theorem identity_preserved_under_sequence
    (X0 : CognitiveState)
    (seq : ℕ → ArchitectureTransform)
    (h_gates : ∀ t, seq t ∈ identity_preserving_set) :
    ∀ t, (trajectory X0 seq t).invariant = X0.invariant := by
  intro t
  induction t with
  | zero => rfl
  | succ n ih =>
      show ((seq n).transform (trajectory X0 seq n)).invariant = X0.invariant
      have h : ((seq n).transform (trajectory X0 seq n)).invariant =
          (trajectory X0 seq n).invariant :=
        h_gates n (trajectory X0 seq n)
      exact h.trans ih

/-- Composition closure of 𝒯_I.  Real proof, no `sorry`. -/
theorem identity_preserving_compose
    (T₁ T₂ : ArchitectureTransform)
    (h₁ : T₁ ∈ identity_preserving_set)
    (h₂ : T₂ ∈ identity_preserving_set) :
    T₂.comp T₁ ∈ identity_preserving_set := by
  intro X
  show ((T₂.comp T₁).transform X).invariant = X.invariant
  have h2_step :
      (T₂.transform (T₁.transform X)).invariant = (T₁.transform X).invariant :=
    h₂ (T₁.transform X)
  have h1_step : (T₁.transform X).invariant = X.invariant := h₁ X
  have hcomp : ((T₂.comp T₁).transform X) = T₂.transform (T₁.transform X) := rfl
  rw [hcomp]
  exact h2_step.trans h1_step

end SigmaPAS
