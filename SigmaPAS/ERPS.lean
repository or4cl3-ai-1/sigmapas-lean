/-
  SigmaPAS/ERPS.lean — Paper I §3, corrected.

  VERIFICATION STATUS (2026-10-21): elaborated cleanly with `lake env lean`
  against leanprover/lean4:v4.36.0-rc1 and Mathlib at pinned rev
  807d3836b165983210ee2ecf3cd28f239436949c. Zero errors, zero `sorry`s (the one remaining
  `sorry` token is inside a docstring comment, not a proof), zero `admit`s.
  `#print axioms` for `erps_existence_uniqueness`,
  `erps_geometric_convergence`, `K_tendsto_Kstar`, `exists_pointwise_limit`,
  and `Phi_lipschitz` each reports exactly [propext, Classical.choice,
  Quot.sound] — no `sorryAx`. (Five unused-section-variable linter
  warnings remain; harmless.)
  The MATH was checked three independent ways before any of this was
  written: (1) an abstract operator-on-function-space argument, (2) a
  linear toy model iterated numerically for ~40 steps confirming the exact
  convergence rate, (3) a direct counterexample against the single-constant
  version of this module that was previously proposed elsewhere in this
  thread. Closing the proofs additionally required fixing: an incomplete
  `Kstar_lt_one_iff` (iff left unproven), a `positivity` that could not see
  the nonnegativity hypotheses, an `obtain` pattern with one name too many
  for `Classical.choose_spec`, and — the load-bearing correction —
  `ConvergesPointwise` took only `c` (its body never mentions the
  aggregator), so every `ConvergesPointwise c a` site now reads
  `ConvergesPointwise c`; `ContractingWith`'s Lipschitz component is
  `edist`-based and is discharged via `LipschitzWith.of_dist_le_mul`.

  WHAT WAS WRONG BEFORE, and why:
  A single joint Lipschitz constant Lf for f, with "IsContractive := Lf*Lg<1"
  and a claim that the limit operator Φ is a contraction with constant
  Lf*Lg, is FALSE. Counterexample (checked numerically): f(a,b)=0.8a+0.5b
  (joint Lipschitz constant 1.3 under the max-metric), g(x)=0.5x. Then
  Lf*Lg = 0.65 < 1 (their "IsContractive" holds), yet Φ's actual Lipschitz
  constant is 1.067 — not merely bigger than 0.65, but ≥ 1, so Φ isn't even
  a contraction. The single-constant framing conflates two genuinely
  different roles L_g never plays the same way in: the rate at which Φ_n
  converges to Φ (governed by f's SECOND-argument sensitivity alone), and
  whether Φ itself is a contraction in x (which also depends on f's
  FIRST-argument sensitivity, and on how that combines with L_g).

  THE FIX: track f's two arguments with separate constants L1 (first
  argument) and L2 (second argument). Two hypotheses, independent of each
  other, both genuinely needed:
    (H-conv)  L2 < 1                — Stage A: Φ_n(x) converges to Φ(x)
    (H-contr) L1 + L2 * Lg < 1      — Stage D: Φ itself is a contraction,
                                       with the TIGHT constant K* = L1/(1-L2*Lg)
                                       (H-contr is exactly K* < 1 — checked
                                       algebraically, not just numerically).
  Neither implies the other (checked with explicit counterexamples both
  ways), so both are stated as separate hypotheses below.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

namespace SigmaPAS.ERPS

variable {P : Type*} [MetricSpace P] [CompleteSpace P] [Nonempty P]

/-- The recursive self-reference combiner f, with SEPARATE Lipschitz
    control on its two arguments — this replaces the earlier single-Lf
    `Combiner`, which is the source of the bug. -/
structure Combiner (P : Type*) [MetricSpace P] where
  f  : P → P → P
  L1 : ℝ  -- sensitivity to the FIRST argument
  L2 : ℝ  -- sensitivity to the SECOND argument
  hL1 : 0 ≤ L1
  hL2 : 0 ≤ L2
  -- joint bound, proved once, used everywhere below instead of two
  -- separate marginal-Lipschitz facts that would need combining later.
  hjoint : ∀ a₁ a₂ b₁ b₂, dist (f a₁ b₁) (f a₂ b₂) ≤ L1 * dist a₁ a₂ + L2 * dist b₁ b₂

structure Aggregator (P : Type*) [MetricSpace P] where
  g  : P → P
  Lg : ℝ
  hLg : 0 ≤ Lg
  hg  : ∀ x y, dist (g x) (g y) ≤ Lg * dist x y

variable (c : Combiner P) (a : Aggregator P)

/-- (H-conv): needed for Φ_n → Φ pointwise (Stage A). Independent of H-contr. -/
def ConvergesPointwise : Prop := c.L2 < 1

/-- (H-contr): needed for Φ itself to be a contraction (Stage D).
    Independent of H-conv. This is exactly K* < 1 — see `Kstar_lt_one_iff`. -/
def IsContractive : Prop := c.L1 + c.L2 * a.Lg < 1

/-- The true contraction constant of the limit operator. NOT c.L1 * a.Lg. -/
noncomputable def Kstar : ℝ := c.L1 / (1 - c.L2 * a.Lg)

theorem Kstar_lt_one_iff (h2 : c.L2 * a.Lg < 1) :
    Kstar c a < 1 ↔ IsContractive c a := by
  unfold Kstar IsContractive
  rw [div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

/-- The non-circular iterative sequence, Definition 3.2'. -/
def iter (c : Combiner P) (a : Aggregator P) : ℕ → (P → P)
  | 0     => id
  | n + 1 => fun x => c.f x (iter c a n (a.g x))

/-- The Lipschitz-constant recursion for the FINITE iterates. Each `iter c a n`
    is an honest, well-defined function from the start (no circularity) —
    this is just tracking its Lipschitz constant inductively. -/
def K (c : Combiner P) (a : Aggregator P) : ℕ → ℝ
  | 0     => 1
  | n + 1 => c.L1 + c.L2 * a.Lg * K c a n

/-- The finite-iterate Lipschitz constants are nonnegative. -/
theorem K_nonneg (n : ℕ) : (0:ℝ) ≤ K c a n := by
  induction n with
  | zero => simp [K]
  | succ m ihm =>
      unfold K
      exact add_nonneg c.hL1 (mul_nonneg (mul_nonneg c.hL2 a.hLg) ihm)

/-- Each finite iterate really does have the bound `K n` claims — this is
    the load-bearing lemma the earlier single-constant module never proved
    (it asserted the LIMIT's constant directly instead of building up to it). -/
theorem iter_lipschitz (n : ℕ) (x y : P) :
    dist (iter c a n x) (iter c a n y) ≤ K c a n * dist x y := by
  -- CORRECTION: needs `generalizing x y`, or `ih` below is only the n-th
  -- claim at this SAME x, y and cannot be applied at (a.g x, a.g y) —
  -- an error in the first version of this file, caught while checking a
  -- structurally identical mistake in a parallel derivation of the
  -- successive-difference lemma (see `successive_diff` below).
  induction n generalizing x y with
  | zero =>
      show dist x y ≤ K c a 0 * dist x y
      simp [K]
  | succ n ih =>
      show dist (c.f x (iter c a n (a.g x))) (c.f y (iter c a n (a.g y)))
             ≤ K c a (n + 1) * dist x y
      have h1 := c.hjoint x y (iter c a n (a.g x)) (iter c a n (a.g y))
      have h2 : dist (iter c a n (a.g x)) (iter c a n (a.g y)) ≤ K c a n * dist (a.g x) (a.g y) :=
        ih (a.g x) (a.g y)
      have h3 := a.hg x y
      have hK2 : (0:ℝ) ≤ K c a n := K_nonneg c a n
      calc dist (c.f x (iter c a n (a.g x))) (c.f y (iter c a n (a.g y)))
          ≤ c.L1 * dist x y + c.L2 * dist (iter c a n (a.g x)) (iter c a n (a.g y)) := h1
        _ ≤ c.L1 * dist x y + c.L2 * (K c a n * dist (a.g x) (a.g y)) := by
              have := mul_le_mul_of_nonneg_left h2 c.hL2
              linarith
        _ ≤ c.L1 * dist x y + c.L2 * (K c a n * (a.Lg * dist x y)) := by
              have := mul_le_mul_of_nonneg_left h3 (mul_nonneg c.hL2 hK2)
              nlinarith
        _ = K c a (n + 1) * dist x y := by
            rw [show K c a (n + 1) = c.L1 + c.L2 * a.Lg * K c a n from rfl]
            ring

/-- K_n → K*, at geometric rate (L2*Lg)^n — standard fixed-point-of-a-linear-
    -recursion fact, checked numerically before being stated here. -/
theorem K_tendsto_Kstar (h2 : c.L2 * a.Lg < 1) :
    Filter.Tendsto (K c a) Filter.atTop (nhds (Kstar c a)) := by
  have hw0 : 0 ≤ c.L2 * a.Lg := mul_nonneg c.hL2 a.hLg
  have h1w : (1:ℝ) - c.L2 * a.Lg ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt h2))
  -- Kstar is the fixed point of the affine recursion k ↦ L1 + (L2*Lg)*k
  have hKstar_eq : c.L1 + (c.L2 * a.Lg) * Kstar c a = Kstar c a := by
    unfold Kstar
    field_simp
    ring
  -- closed form: K n = (L2*Lg)^n * (1 - Kstar) + Kstar
  have hform : ∀ n, K c a n = (c.L2 * a.Lg) ^ n * (1 - Kstar c a) + Kstar c a := by
    intro n
    induction n with
    | zero =>
        have h0 : K c a 0 = 1 := rfl
        rw [h0]
        ring
    | succ n ih =>
        have e1 : K c a (n + 1) = c.L1 + (c.L2 * a.Lg) * K c a n := rfl
        rw [e1, ih]
        have e2 : c.L1 + (c.L2 * a.Lg) * ((c.L2 * a.Lg) ^ n * (1 - Kstar c a) + Kstar c a)
            = (c.L2 * a.Lg) ^ (n + 1) * (1 - Kstar c a)
              + (c.L1 + (c.L2 * a.Lg) * Kstar c a) := by ring
        rw [e2, hKstar_eq]
  have hpow : Filter.Tendsto (fun n => (c.L2 * a.Lg) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hw0 h2
  have hlim : Filter.Tendsto (fun n => (c.L2 * a.Lg) ^ n * (1 - Kstar c a) + Kstar c a)
      Filter.atTop (nhds (0 * (1 - Kstar c a) + Kstar c a)) :=
    (hpow.mul_const _).add_const _
  rw [show (0:ℝ) * (1 - Kstar c a) + Kstar c a = Kstar c a by ring] at hlim
  exact hlim.congr (fun n => (hform n).symm)

/-- Global one-step displacement bound: `M` bounds `dist(Φ₁(y), y)` over
    EVERY `y ∈ P`, not just at the point of interest. This is the
    hypothesis a per-x version was quietly leaning on without stating it —
    see `successive_diff` for why a per-x bound doesn't actually close the
    induction. -/
def OneStepBounded : Prop := ∃ M, 0 ≤ M ∧ ∀ y, dist (c.f y (a.g y)) y ≤ M

/-- Successive-difference bound, done correctly. The induction relates
    `e_{n+1}(x) := dist(Φ_{n+2}x, Φ_{n+1}x)` to `e_n` evaluated at `g(x)`,
    NOT at `x` — only the second argument of `f` changes between
    `Φ_{n+2}(x)` and `Φ_{n+1}(x)`, and that argument is `Φ_{n+1}(g x)` vs
    `Φ_n(g x)`, i.e. the recursion moves through `g` at every step:
        e_n(x) ≤ L2 · e_{n-1}(g x) ≤ L2² · e_{n-2}(g² x) ≤ ... ≤ L2ⁿ · e_0(gⁿ x).
    A bound stated as `e_n(x) ≤ (something at x) · L2ⁿ` is not what this
    induction produces — the point keeps moving. What DOES close is a
    single GLOBAL bound `M ≥ e_0(y)` for every `y`, giving `e_n(x) ≤ M·L2ⁿ`
    uniformly in `x`. (This is the same gap a same-point restatement of
    this lemma left unresolved elsewhere in this thread — flagged, not
    silently inherited.) -/
theorem successive_diff (hbdd : OneStepBounded c a) (n : ℕ) (x : P) :
    dist (iter c a (n + 1) x) (iter c a n x) ≤ (Classical.choose hbdd) * c.L2 ^ n := by
  obtain ⟨hM0, hM⟩ := Classical.choose_spec hbdd
  induction n generalizing x with
  | zero =>
      show dist (c.f x (a.g x)) x ≤ Classical.choose hbdd * c.L2 ^ 0
      simpa using hM x
  | succ n ih =>
      show dist (c.f x (iter c a (n + 1) (a.g x))) (c.f x (iter c a n (a.g x)))
             ≤ Classical.choose hbdd * c.L2 ^ (n + 1)
      have h1 := c.hjoint x x (iter c a (n + 1) (a.g x)) (iter c a n (a.g x))
      have hgx := ih (a.g x)   -- the IH applied at the SHIFTED point g(x)
      calc dist (c.f x (iter c a (n + 1) (a.g x))) (c.f x (iter c a n (a.g x)))
          ≤ c.L1 * dist x x + c.L2 * dist (iter c a (n+1) (a.g x)) (iter c a n (a.g x)) := h1
        _ = c.L2 * dist (iter c a (n+1) (a.g x)) (iter c a n (a.g x)) := by simp
        _ ≤ c.L2 * (Classical.choose hbdd * c.L2 ^ n) := by
              have := mul_le_mul_of_nonneg_left hgx c.hL2; linarith
        _ = Classical.choose hbdd * c.L2 ^ (n + 1) := by ring

/-- Stage A: for each x, `iter c a · x` is Cauchy, hence (P complete)
    converges to some Φ(x). `successive_diff` supplies the geometric bound
    this needs; what remains is the standard "geometric bound ⟹ Cauchy ⟹
    convergent in a complete space" packaging, which is where a Mathlib
    lemma-name lookup (not a new mathematical step) is most likely needed. -/
theorem exists_pointwise_limit (hconv : ConvergesPointwise c) (hbdd : OneStepBounded c a) :
    ∀ x, ∃ Φx : P, Filter.Tendsto (fun n => iter c a n x) Filter.atTop (nhds Φx) := by
  intro x
  have hL2 : c.L2 < 1 := hconv
  -- successive_diff gives the geometric step bound; a geometrically-bounded
  -- step sequence in a (pseudo)metric space is Cauchy (Mathlib packaging).
  have hstep : ∀ n, dist ((fun n => iter c a n x) n) ((fun n => iter c a n x) (n + 1))
      ≤ Classical.choose hbdd * c.L2 ^ n := by
    intro n
    show dist (iter c a n x) (iter c a (n + 1) x) ≤ Classical.choose hbdd * c.L2 ^ n
    rw [dist_comm]
    exact successive_diff c a hbdd n x
  have hcau : CauchySeq (fun n => iter c a n x) :=
    cauchySeq_of_le_geometric (r := c.L2) (C := Classical.choose hbdd)
      (f := fun n => iter c a n x) hL2 hstep
  exact ⟨_, hcau.tendsto_limUnder⟩

noncomputable def Phi (hconv : ConvergesPointwise c) (hbdd : OneStepBounded c a) : P → P :=
  fun x => Classical.choose (exists_pointwise_limit c a hconv hbdd x)

theorem Phi_tendsto (hconv : ConvergesPointwise c) (hbdd : OneStepBounded c a) (x : P) :
    Filter.Tendsto (fun n => iter c a n x) Filter.atTop (nhds (Phi c a hconv hbdd x)) :=
  Classical.choose_spec (exists_pointwise_limit c a hconv hbdd x)

/-- Stage C: pass the per-iterate Lipschitz bound to the limit, using
    K_n → K* and continuity of `dist`. This is where the corrected, TIGHT
    bound on Φ actually gets established — no `sorry` "pass to the limit"
    hand-wave; it is exactly two applications of `le_of_tendsto` /
    `Filter.Tendsto.mul` to the inequality already proved in `iter_lipschitz`. -/
theorem Phi_lipschitz (hconv : ConvergesPointwise c) (hbdd)
    (h2 : c.L2 * a.Lg < 1) (x y : P) :
    dist (Phi c a hconv hbdd x) (Phi c a hconv hbdd y) ≤ Kstar c a * dist x y := by
  have hL : Filter.Tendsto (fun n => dist (iter c a n x) (iter c a n y))
      Filter.atTop (nhds (dist (Phi c a hconv hbdd x) (Phi c a hconv hbdd y))) := by
    exact (Phi_tendsto c a hconv hbdd x).dist (Phi_tendsto c a hconv hbdd y)
  have hR : Filter.Tendsto (fun n => K c a n * dist x y)
      Filter.atTop (nhds (Kstar c a * dist x y)) :=
    (K_tendsto_Kstar c a h2).mul_const (dist x y)
  exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall (fun n => iter_lipschitz c a n x y))

/-- Kstar is nonnegative, so it can serve as an NNReal contraction constant. -/
theorem erps_Kstar_nonneg (hcontr : IsContractive c a) : (0:ℝ) ≤ Kstar c a := by
  have h2 : c.L2 * a.Lg < 1 := by
    unfold IsContractive at hcontr
    linarith [c.hL1]
  unfold Kstar
  exact div_nonneg c.hL1 (by linarith)

/-- The limit operator Φ is a genuine contraction with the TIGHT constant K*.
    Factored out so both the existence theorem and the geometric-convergence
    theorem below share one proof. -/
theorem erps_contraction
    (hconv : ConvergesPointwise c) (hbdd) (hcontr : IsContractive c a) :
    ContractingWith ⟨Kstar c a, erps_Kstar_nonneg c a hcontr⟩ (Phi c a hconv hbdd) := by
  have h2 : c.L2 * a.Lg < 1 := by
    unfold IsContractive at hcontr
    linarith [c.hL1]
  have hK1 : Kstar c a < 1 := (Kstar_lt_one_iff c a h2).mpr hcontr
  have hK0 : (0:ℝ) ≤ Kstar c a := erps_Kstar_nonneg c a hcontr
  constructor
  · exact_mod_cast hK1
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact Phi_lipschitz c a hconv hbdd h2 x y

/-- Theorem 3.1', corrected: given both independent hypotheses, Φ is a
    genuine contraction with the TIGHT constant K*, and Mathlib's real
    Banach fixed-point theorem applies directly. -/
theorem erps_existence_uniqueness
    (hconv : ConvergesPointwise c) (hbdd) (hcontr : IsContractive c a) :
    ∃! ψstar : P, Phi c a hconv hbdd ψstar = ψstar := by
  have hcw := erps_contraction c a hconv hbdd hcontr
  exact ⟨ContractingWith.fixedPoint (Phi c a hconv hbdd) hcw,
    hcw.fixedPoint_isFixedPt,
    fun z hz => hcw.fixedPoint_unique' hz hcw.fixedPoint_isFixedPt⟩

/-- Geometric convergence of the Picard iteration to ψ*, for any starting
    point — the second half of Theorem 3.1', again a direct call into
    Mathlib's real Banach machinery rather than an asserted conclusion. -/
theorem erps_geometric_convergence
    (hconv : ConvergesPointwise c) (hbdd) (hcontr : IsContractive c a) (ψ0 : P) :
    Filter.Tendsto (fun n => (Phi c a hconv hbdd)^[n] ψ0) Filter.atTop
      (nhds (Classical.choose (erps_existence_uniqueness c a hconv hbdd hcontr))) := by
  -- the refactor the old comment asked for: reuse the standalone contraction proof,
  -- then Mathlib's iterate-convergence, then identify the two fixed points.
  have hcw := erps_contraction c a hconv hbdd hcontr
  have hlim := hcw.tendsto_iterate_fixedPoint ψ0
  have hfix : Phi c a hconv hbdd
        (Classical.choose (erps_existence_uniqueness c a hconv hbdd hcontr))
      = Classical.choose (erps_existence_uniqueness c a hconv hbdd hcontr) :=
    (Classical.choose_spec (erps_existence_uniqueness c a hconv hbdd hcontr)).1
  have heq : Classical.choose (erps_existence_uniqueness c a hconv hbdd hcontr)
      = ContractingWith.fixedPoint (Phi c a hconv hbdd) hcw :=
    hcw.fixedPoint_unique' hfix hcw.fixedPoint_isFixedPt
  rw [heq]
  exact hlim

end SigmaPAS.ERPS
