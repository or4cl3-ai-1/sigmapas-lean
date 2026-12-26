/-
  SigmaPAS.Arrow

  The Arrow closing argument for Paper IV, Remark 3.0 (earn-program).

  Part A (Tietze realization): every strict ranking on a triple of distinct
  points in a T4 space is realized by a continuous real-valued function.
  This is the continuous-domain transfer: strict rankings on triples are
  exactly the restrictions of continuous real functions.

  Part B (decisive coalitions): the ordinal core of Arrow's impossibility
  for a social *choice* function on three alternatives — unanimity + IIA
  force a dictator, via the field-expansion / group-contraction argument
  on decisive coalitions (Geanakoplos-style proof).

  Honest scope note: Part B is the finite ordinal core (voters `Fin n`,
  alternatives `Fin 3`); Part A is the bridge that lets the ordinal
  argument transfer to continuous domains. Neither part claims anything
  about machine consciousness or ethical guarantees — this module is pure
  social-choice mathematics supporting Paper IV's Arrow-style reduction.
-/

import Mathlib.Topology.TietzeExtension
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! ## Part A: Tietze realization of strict rankings on a triple -/

/-- Part A: every strict ranking on a triple of distinct points in a T4 space
    is realized by a continuous real-valued function. -/
theorem tietze_realize {X : Type*} [TopologicalSpace X] [T4Space X]
    (t : Fin 3 → X) (ht : Function.Injective t) (σ : Fin 3 ≃ Fin 3) :
    ∃ f : C(X, ℝ), ∀ i j : Fin 3, i < j → f (t (σ i)) > f (t (σ j)) := by
  set_option linter.style.haveILetI false in
  -- the triple is a closed set (T4 → T1)
  have hs : IsClosed (Set.range t) := (Set.finite_range t).isClosed
  -- the subtype is finite, hence discrete
  haveI : Fintype (Set.range t) := Set.Finite.fintype (Set.finite_range t)
  -- the ranking function on the subtype, extended by Tietze
  obtain ⟨G, hG⟩ :=
    ContinuousMap.exists_restrict_eq hs
      { toFun := fun x : Set.range t =>
          (3 : ℝ) - ((σ.symm ((Equiv.ofInjective t ht).symm x)).val : ℝ)
        continuous_toFun := continuous_of_discreteTopology }
  refine ⟨G, fun i j hij => ?_⟩
  have key : ∀ k : Fin 3, G (t (σ k)) = 3 - ((k.val : ℝ)) := by
    intro k
    have h2 : G (t (σ k)) =
        (3 : ℝ) - ((σ.symm ((Equiv.ofInjective t ht).symm ⟨t (σ k), σ k, rfl⟩)).val : ℝ) :=
      DFunLike.congr_fun hG ⟨t (σ k), σ k, rfl⟩
    have h3 : (Equiv.ofInjective t ht).symm ⟨t (σ k), σ k, rfl⟩ = σ k :=
      Equiv.ofInjective_symm_apply ht (σ k)
    rw [h3, Equiv.symm_apply_apply] at h2
    exact h2
  rw [key i, key j]
  have h : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  linarith

/-! ## Part B: decisive coalitions — Arrow for a social choice function -/

/-- A ballot: rank → alternative. `σ 0` is the top choice. -/
abbrev Ballot := Fin 3 ≃ Fin 3

/-- `above σ x y`: alternative `x` is ranked above `y` (smaller rank number). -/
abbrev above (σ : Ballot) (x y : Fin 3) : Prop := σ.symm x < σ.symm y

/-- A profile: each voter submits a ballot. -/
abbrev Profile (n : ℕ) := Fin n → Ballot

/-- Weak decisiveness of coalition `G` for `x` over `y`. -/
def WDec {n : ℕ} (F : Profile n → Fin 3) (G : Finset (Fin n)) (x y : Fin 3) : Prop :=
  x ≠ y ∧ ∀ P, (∀ i ∈ G, above (P i) x y) → (∀ i ∉ G, above (P i) y x) → F P ≠ y

/-- Strong decisiveness of coalition `G` for `x` over `y`. -/
def SDec {n : ℕ} (F : Profile n → Fin 3) (G : Finset (Fin n)) (x y : Fin 3) : Prop :=
  x ≠ y ∧ ∀ P, (∀ i ∈ G, above (P i) x y) → F P ≠ y

/-! ### The six explicit ballots (verified by `decide` below) -/

/-- 0 > 1 > 2 -/
def b012 : Ballot := Equiv.refl _
/-- 0 > 2 > 1 -/
def b021 : Ballot := Equiv.swap 1 2
/-- 1 > 0 > 2 -/
def b102 : Ballot := Equiv.swap 0 1
/-- 1 > 2 > 0 -/
def b120 : Ballot := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
/-- 2 > 0 > 1 -/
def b201 : Ballot := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
/-- 2 > 1 > 0 -/
def b210 : Ballot := Equiv.swap 0 2

-- sanity checks on the ballot definitions
example : b120 0 = 1 ∧ b120 1 = 2 ∧ b120 2 = 0 := by decide
example : b201 0 = 2 ∧ b201 1 = 0 ∧ b201 2 = 1 := by decide
example : above b012 0 1 ∧ above b012 0 2 ∧ above b012 1 2 := by decide
example : above b021 0 2 ∧ above b021 0 1 ∧ above b021 2 1 := by decide
example : above b102 1 0 ∧ above b102 1 2 ∧ above b102 0 2 := by decide
example : above b120 1 2 ∧ above b120 1 0 ∧ above b120 2 0 := by decide
example : above b201 2 0 ∧ above b201 2 1 ∧ above b201 0 1 := by decide
example : above b210 2 1 ∧ above b210 2 0 ∧ above b210 1 0 := by decide

/-! ### Closed `decide` lemmas over `Fin 3` -/

/-- Elimination on three alternatives. -/
theorem elim3 : ∀ (x y z v : Fin 3), x ≠ y → y ≠ z → z ≠ x →
    v ≠ y → v ≠ z → v = x := by decide

/-- A value differing from every alternative except possibly `v` equals `v`. -/
theorem dictKey : ∀ (v w : Fin 3), (∀ y, y ≠ v → w ≠ y) → w = v := by decide

/-- Case split: not 1 means 0 or 2. -/
theorem fin3_or : ∀ (v : Fin 3), v ≠ 1 → v = 0 ∨ v = 2 := by decide

/-- Every nonzero element of `Fin 3` is positive. -/
theorem fin3_pos : ∀ (v : Fin 3), v ≠ 0 → (0 : Fin 3) < v := by decide

/-- Given two distinct alternatives, a third distinct one exists. -/
theorem fin3_third : ∀ (x y : Fin 3), x ≠ y → ∃ z, z ≠ x ∧ z ≠ y := by decide

/-! ### Pareto / neutrality core -/

/-- Core of `pareto_ne`: modify `P` so `x` is on top everywhere (keeping
    the `x`-vs-`y` comparisons), then transfer via unanimity + IIA. -/
theorem pareto_ne_core {n : ℕ} (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (P : Profile n) (x y u v : Fin 3)
    (hxy : y ≠ x)
    (bT bB : Ballot)
    (hT : ∀ z, z ≠ x → above bT x z) (hB : ∀ z, z ≠ x → above bB x z)
    (h : ∀ i, above (P i) x y) : F P ≠ y := by
  classical
  set P' : Profile n := fun i => if above (P i) u v then bT else bB with hP'def
  have hP' : ∀ i, ∀ z, z ≠ x → above (P' i) x z := by
    intro i z hz
    by_cases hc : above (P i) u v
    · have hPi : P' i = bT := by simp [hP'def, hc]
      rw [hPi]; exact hT z hz
    · have hPi : P' i = bB := by simp [hP'def, hc]
      rw [hPi]; exact hB z hz
  have hFP' : F P' = x := hU P' x (fun i z hz => hP' i z hz)
  have hiia := hIIA P P' x y (fun i => iff_of_true (h i) (hP' i y hxy))
  have hFP : F P = x := hiia.1.mpr hFP'
  exact fun heq => hxy (heq.symm.trans hFP)

/-- If every voter ranks `x` above `y`, the choice cannot be `y`. -/
theorem pareto_ne {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (P : Profile n) (x y : Fin 3)
    (h : ∀ i, above (P i) x y) : F P ≠ y := by
  by_cases hxy : x = y
  · subst hxy
    exact (lt_irrefl _ (h ⟨0, hn⟩)).elim
  · fin_cases x
    · exact pareto_ne_core F hU hIIA P 0 y 1 2 (Ne.symm hxy) b012 b021
        (fun z hz => by fin_cases z <;> first | exact (hz rfl).elim | decide)
        (fun z hz => by fin_cases z <;> first | exact (hz rfl).elim | decide) h
    · exact pareto_ne_core F hU hIIA P 1 y 0 2 (Ne.symm hxy) b102 b120
        (fun z hz => by fin_cases z <;> first | exact (hz rfl).elim | decide)
        (fun z hz => by fin_cases z <;> first | exact (hz rfl).elim | decide) h
    · exact pareto_ne_core F hU hIIA P 2 y 0 1 (Ne.symm hxy) b201 b210
        (fun z hz => by fin_cases z <;> first | exact (hz rfl).elim | decide)
        (fun z hz => by fin_cases z <;> first | exact (hz rfl).elim | decide) h

/-! ### Field expansion: weak decisiveness spreads to strong decisiveness -/

/-- Field expansion, first claim: `WDec G x y` gives `SDec G x z`.
    The modified profile puts `x>y>z` on `G` and `y` above `x` (keeping
    the `x`-vs-`z` comparison) outside; then `F P' = x` by weak
    decisiveness + Pareto, and IIA on `(x,z)` transfers. -/
theorem field_expansion_A {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (P : Profile n) (G : Finset (Fin n)) (x y z : Fin 3)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (bG bO1 bO2 : Ballot)
    (g_xy : above bG x y) (g_yz : above bG y z)
    (o1_yx : above bO1 y x) (o1_yz : above bO1 y z) (o1_xz : above bO1 x z)
    (o2_yx : above bO2 y x) (o2_yz : above bO2 y z) (o2_zx : above bO2 z x)
    (hW : WDec F G x y)
    (hP : ∀ i ∈ G, above (P i) x z) : F P ≠ z := by
  classical
  set P' : Profile n := fun i => if i ∈ G then bG
    else if above (P i) x z then bO1 else bO2 with hP'def
  have hP'G : ∀ i ∈ G, P' i = bG := fun i hi => by simp [hP'def, hi]
  have hP'O : ∀ i, i ∉ G → P' i = (if above (P i) x z then bO1 else bO2) := by
    intro i hi; simp [hP'def, hi]
  have hWy : F P' ≠ y := by
    apply hW.2 P'
    · intro i hi; rw [hP'G i hi]; exact g_xy
    · intro i hi
      rw [hP'O i hi]
      by_cases hc : above (P i) x z
      · rw [ite_eq_left hc]; exact o1_yx
      · rw [ite_eq_right hc]; exact o2_yx
  have hPz : F P' ≠ z := by
    apply pareto_ne hn F hU hIIA P' y z
    intro i
    by_cases hiG : i ∈ G
    · rw [hP'G i hiG]; exact g_yz
    · rw [hP'O i hiG]
      by_cases hc : above (P i) x z
      · rw [ite_eq_left hc]; exact o1_yz
      · rw [ite_eq_right hc]; exact o2_yz
  have hFP' : F P' = x := elim3 x y z (F P') hxy hyz (Ne.symm hxz) hWy hPz
  have hagree : ∀ i, above (P i) x z ↔ above (P' i) x z := by
    intro i
    by_cases hiG : i ∈ G
    · have gxz : above bG x z := lt_trans g_xy g_yz
      rw [hP'G i hiG]
      exact iff_of_true (hP i hiG) gxz
    · rw [hP'O i hiG]
      by_cases hc : above (P i) x z
      · rw [ite_eq_left hc]
        exact iff_of_true hc o1_xz
      · rw [ite_eq_right hc]
        exact iff_of_false hc (not_lt_of_gt o2_zx)
  have hFP : F P = x := (hIIA P P' x z hagree).1.mpr hFP'
  exact fun heq => (Ne.symm hxz) (heq.symm.trans hFP)

/-- Field expansion, second claim: `WDec G x y` gives `SDec G z y`.
    The modified profile puts `z>x>y` on `G`; outside it keeps `y>x`,
    `z>x` and matches `P`'s `z`-vs-`y` comparison. Then `F P' = z` and
    IIA on `(z,y)` transfers. -/
theorem field_expansion_B {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (P : Profile n) (G : Finset (Fin n)) (x y z : Fin 3)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (bG bO1 bO2 : Ballot)
    (g_xy : above bG x y) (g_zx : above bG z x) (g_zy : above bG z y)
    (o1_yx : above bO1 y x) (o1_zx : above bO1 z x) (o1_zy : above bO1 z y)
    (o2_yx : above bO2 y x) (o2_zx : above bO2 z x) (o2_yz : above bO2 y z)
    (hW : WDec F G x y)
    (hP : ∀ i ∈ G, above (P i) z y) : F P ≠ y := by
  classical
  set P' : Profile n := fun i => if i ∈ G then bG
    else if above (P i) z y then bO1 else bO2 with hP'def
  have hP'G : ∀ i ∈ G, P' i = bG := fun i hi => by simp [hP'def, hi]
  have hP'O : ∀ i, i ∉ G → P' i = (if above (P i) z y then bO1 else bO2) := by
    intro i hi; simp [hP'def, hi]
  have hWy : F P' ≠ y := by
    apply hW.2 P'
    · intro i hi; rw [hP'G i hi]; exact g_xy
    · intro i hi
      rw [hP'O i hi]
      by_cases hc : above (P i) z y
      · rw [ite_eq_left hc]; exact o1_yx
      · rw [ite_eq_right hc]; exact o2_yx
  have hPx : F P' ≠ x := by
    apply pareto_ne hn F hU hIIA P' z x
    intro i
    by_cases hiG : i ∈ G
    · rw [hP'G i hiG]; exact g_zx
    · rw [hP'O i hiG]
      by_cases hc : above (P i) z y
      · rw [ite_eq_left hc]; exact o1_zx
      · rw [ite_eq_right hc]; exact o2_zx
  have hFP' : F P' = z := elim3 z y x (F P') (Ne.symm hyz) (Ne.symm hxy) hxz hWy hPx
  have hagree : ∀ i, above (P i) z y ↔ above (P' i) z y := by
    intro i
    by_cases hiG : i ∈ G
    · rw [hP'G i hiG]
      exact iff_of_true (hP i hiG) g_zy
    · rw [hP'O i hiG]
      by_cases hc : above (P i) z y
      · rw [ite_eq_left hc]
        exact iff_of_true hc o1_zy
      · rw [ite_eq_right hc]
        exact iff_of_false hc (not_lt_of_gt o2_yz)
  have hFP : F P = z := (hIIA P P' z y hagree).1.mpr hFP'
  exact fun heq => hyz (heq.symm.trans hFP)

/-- Field expansion for the permutation `(0,1,2)`. -/
theorem fe_012 {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (hW : WDec F G 0 1) :
    SDec F G 0 2 ∧ SDec F G 2 1 :=
  ⟨⟨by decide, fun P hP => field_expansion_A hn F hU hIIA P G 0 1 2
      (by decide) (by decide) (by decide) b012 b102 b120
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩,
    ⟨by decide, fun P hP => field_expansion_B hn F hU hIIA P G 0 1 2
      (by decide) (by decide) (by decide) b201 b210 b120
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩⟩

/-- Field expansion for the permutation `(0,2,1)`. -/
theorem fe_021 {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (hW : WDec F G 0 2) :
    SDec F G 0 1 ∧ SDec F G 1 2 :=
  ⟨⟨by decide, fun P hP => field_expansion_A hn F hU hIIA P G 0 2 1
      (by decide) (by decide) (by decide) b021 b201 b210
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩,
    ⟨by decide, fun P hP => field_expansion_B hn F hU hIIA P G 0 2 1
      (by decide) (by decide) (by decide) b102 b120 b210
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩⟩

/-- Field expansion for the permutation `(1,0,2)`. -/
theorem fe_102 {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (hW : WDec F G 1 0) :
    SDec F G 1 2 ∧ SDec F G 2 0 :=
  ⟨⟨by decide, fun P hP => field_expansion_A hn F hU hIIA P G 1 0 2
      (by decide) (by decide) (by decide) b102 b012 b021
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩,
    ⟨by decide, fun P hP => field_expansion_B hn F hU hIIA P G 1 0 2
      (by decide) (by decide) (by decide) b210 b201 b021
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩⟩

/-- Field expansion for the permutation `(1,2,0)`. -/
theorem fe_120 {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (hW : WDec F G 1 2) :
    SDec F G 1 0 ∧ SDec F G 0 2 :=
  ⟨⟨by decide, fun P hP => field_expansion_A hn F hU hIIA P G 1 2 0
      (by decide) (by decide) (by decide) b120 b210 b201
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩,
    ⟨by decide, fun P hP => field_expansion_B hn F hU hIIA P G 1 2 0
      (by decide) (by decide) (by decide) b012 b021 b201
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩⟩

/-- Field expansion for the permutation `(2,0,1)`. -/
theorem fe_201 {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (hW : WDec F G 2 0) :
    SDec F G 2 1 ∧ SDec F G 1 0 :=
  ⟨⟨by decide, fun P hP => field_expansion_A hn F hU hIIA P G 2 0 1
      (by decide) (by decide) (by decide) b201 b021 b012
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩,
    ⟨by decide, fun P hP => field_expansion_B hn F hU hIIA P G 2 0 1
      (by decide) (by decide) (by decide) b120 b102 b012
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩⟩

/-- Field expansion for the permutation `(2,1,0)`. -/
theorem fe_210 {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (hW : WDec F G 2 1) :
    SDec F G 2 0 ∧ SDec F G 0 1 :=
  ⟨⟨by decide, fun P hP => field_expansion_A hn F hU hIIA P G 2 1 0
      (by decide) (by decide) (by decide) b210 b120 b102
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩,
    ⟨by decide, fun P hP => field_expansion_B hn F hU hIIA P G 2 1 0
      (by decide) (by decide) (by decide) b021 b012 b102
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hW hP⟩⟩

/-- Field expansion: `WDec G x y` spreads to `SDec G x z` and `SDec G z y`
    for the third alternative `z`, by enumerating the six permutations. -/
theorem field_expansion {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (x y z : Fin 3)
    (hxy : x ≠ y) (hxz : z ≠ x) (hyz : z ≠ y)
    (hW : WDec F G x y) : SDec F G x z ∧ SDec F G z y := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals
    (first
      | exact (hxy rfl).elim
      | exact (hxz rfl).elim
      | exact (hyz rfl).elim
      | exact fe_012 hn F hU hIIA G hW
      | exact fe_021 hn F hU hIIA G hW
      | exact fe_102 hn F hU hIIA G hW
      | exact fe_120 hn F hU hIIA G hW
      | exact fe_201 hn F hU hIIA G hW
      | exact fe_210 hn F hU hIIA G hW)

/-- Strong decisiveness implies weak decisiveness. -/
theorem strong_to_weak {n : ℕ} (F : Profile n → Fin 3) (G : Finset (Fin n)) (x y : Fin 3)
    (h : SDec F G x y) : WDec F G x y :=
  ⟨h.1, fun P hG _ => h.2 P hG⟩

/-- One weakly decisive pair makes the coalition strongly decisive on
    every ordered pair of distinct alternatives. -/
theorem all_pairs {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n)) (x y : Fin 3) (hxy : x ≠ y)
    (hW : WDec F G x y) : ∀ a b : Fin 3, a ≠ b → SDec F G a b := by
  obtain ⟨z, hzx, hzy⟩ := fin3_third x y hxy
  obtain ⟨hxz, hzy'⟩ := field_expansion hn F hU hIIA G x y z hxy hzx hzy hW
  have hWxz := strong_to_weak F G x z hxz
  obtain ⟨hxy2, hyz⟩ :=
    field_expansion hn F hU hIIA G x z y hxz.1 (Ne.symm hxy) (Ne.symm hzy'.1) hWxz
  have hWyz := strong_to_weak F G y z hyz
  obtain ⟨hyx, hxz2⟩ :=
    field_expansion hn F hU hIIA G y z x (Ne.symm hzy'.1) hxy (Ne.symm hzx) hWyz
  have hWzy := strong_to_weak F G z y hzy'
  obtain ⟨hzx2, _hxy3⟩ :=
    field_expansion hn F hU hIIA G z y x hzy'.1 (Ne.symm hzx) hxy hWzy
  intro a b hab
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases a <;> fin_cases b
  all_goals
    (first
      | exact (hxy rfl).elim
      | exact (hzx rfl).elim
      | exact (hzy rfl).elim
      | exact (hab rfl).elim
      | exact hxy2
      | exact hyx
      | exact hxz
      | exact hzx2
      | exact hyz
      | exact hzy')

/-- The whole electorate is weakly decisive for `0` over `1`. -/
theorem univ_weakDec {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b))) :
    WDec F Finset.univ 0 1 := by
  refine ⟨by decide, fun P h1 _ => ?_⟩
  exact pareto_ne hn F hU hIIA P 0 1 (fun i => h1 i (Finset.mem_univ i))

/-! ### Group contraction -/

/-- Group contraction: a decisive-everywhere coalition with at least two
    members contains a strictly smaller decisive-everywhere coalition.
    The Condorcet profile `P₀` (d₁: 0>1>2; rest of G: 2>0>1; outside: 1>2>0)
    forces `F P₀ ∈ {0, 2}`, and each case yields the smaller coalition. -/
theorem group_contraction {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (G : Finset (Fin n))
    (hS : ∀ a b, a ≠ b → SDec F G a b) (hcard : 2 ≤ G.card) :
    ∃ G' : Finset (Fin n), G' ⊂ G ∧ G'.Nonempty ∧ (∀ a b, a ≠ b → SDec F G' a b) := by
  classical
  obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
  set P₀ : Profile n := fun i => if i = d₁ then b012
    else if i ∈ G then b201 else b120 with hP₀def
  have hP₀d₁ : P₀ d₁ = b012 := by simp [hP₀def]
  have hP₀G : ∀ i ∈ G, i ≠ d₁ → P₀ i = b201 := by
    intro i hi hne'
    simp [hP₀def, hne', hi]
  have hP₀O : ∀ i, i ∉ G → P₀ i = b120 := by
    intro i hi
    have hne' : i ≠ d₁ := fun hcon => hi (hcon.symm ▸ hd₁)
    simp [hP₀def, hne', hi]
  have h01 : ∀ i ∈ G, above (P₀ i) 0 1 := by
    intro i hi
    by_cases heq : i = d₁
    · rw [heq, hP₀d₁]; decide
    · rw [hP₀G i hi heq]; decide
  have hFP₀ne1 : F P₀ ≠ 1 := (hS 0 1 (by decide)).2 P₀ h01
  have hFP₀ : F P₀ = 0 ∨ F P₀ = 2 := fin3_or (F P₀) hFP₀ne1
  rcases hFP₀ with h0 | h2
  · -- `F P₀ = 0`: the singleton `{d₁}` is decisive everywhere
    have hsub1 : ({d₁} : Finset (Fin n)) ⊂ G := by
      rw [Finset.ssubset_iff_of_subset (Finset.singleton_subset_iff.mpr hd₁)]
      exact ⟨d₂, hd₂, by simp only [Finset.mem_singleton]; exact Ne.symm hne⟩
    have hW : WDec F {d₁} 0 2 := by
      refine ⟨by decide, fun Q hQ1 hQ2 => ?_⟩
      have hagree : ∀ i, above (Q i) 0 2 ↔ above (P₀ i) 0 2 := by
        intro i
        by_cases heq : i = d₁
        · rw [heq, hP₀d₁]
          exact iff_of_true (hQ1 d₁ (Finset.mem_singleton_self d₁)) (by decide)
        · have hni : i ∉ ({d₁} : Finset (Fin n)) := by
            simp only [Finset.mem_singleton]; exact heq
          have hQ' : ¬ above (Q i) 0 2 := not_lt_of_gt (hQ2 i hni)
          by_cases hiG : i ∈ G
          · rw [hP₀G i hiG heq]; exact iff_of_false hQ' (by decide)
          · rw [hP₀O i hiG]; exact iff_of_false hQ' (by decide)
      have hFQ : F Q = 0 := (hIIA Q P₀ 0 2 hagree).1.mpr h0
      exact fun heq => (by decide : (0:Fin 3) ≠ 2) (hFQ.symm.trans heq)
    exact ⟨{d₁}, hsub1, ⟨d₁, Finset.mem_singleton_self d₁⟩,
      all_pairs hn F hU hIIA {d₁} 0 2 (by decide) hW⟩
  · -- `F P₀ = 2`: `G \ {d₁}` is decisive everywhere
    have hsub : G \ {d₁} ⊂ G := by
      rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
      exact ⟨d₁, hd₁, by simp⟩
    have hW : WDec F (G \ {d₁}) 2 1 := by
      refine ⟨by decide, fun Q hQ1 hQ2 => ?_⟩
      have hagree : ∀ i, above (Q i) 2 1 ↔ above (P₀ i) 2 1 := by
        intro i
        by_cases hiG₂ : i ∈ G \ {d₁}
        · have hiG : i ∈ G := (Finset.mem_sdiff.mp hiG₂).1
          have hne' : i ≠ d₁ := by
            intro hcon
            have hmem := (Finset.mem_sdiff.mp hiG₂).2
            simp only [Finset.mem_singleton] at hmem
            exact hmem hcon
          rw [hP₀G i hiG hne']
          exact iff_of_true (hQ1 i hiG₂) (by decide)
        · have hQ' : ¬ above (Q i) 2 1 := not_lt_of_gt (hQ2 i hiG₂)
          by_cases heq : i = d₁
          · rw [heq] at hQ'; rw [heq, hP₀d₁]; exact iff_of_false hQ' (by decide)
          · by_cases hiG : i ∈ G
            · exfalso
              exact hiG₂ (Finset.mem_sdiff.mpr ⟨hiG, by
                simp only [Finset.mem_singleton]; exact heq⟩)
            · rw [hP₀O i hiG]; exact iff_of_false hQ' (by decide)
      have hFQ : F Q = 2 := (hIIA Q P₀ 2 1 hagree).1.mpr h2
      exact fun heq => (by decide : (2:Fin 3) ≠ 1) (hFQ.symm.trans heq)
    refine ⟨G \ {d₁}, hsub, ⟨d₂, Finset.mem_sdiff.mpr ⟨hd₂, ?_⟩⟩,
      all_pairs hn F hU hIIA (G \ {d₁}) 2 1 (by decide) hW⟩
    simp only [Finset.mem_singleton]
    exact Ne.symm hne

/-! ### Main theorem -/

/-- Arrow's impossibility for a social choice function on three
    alternatives: unanimity + IIA force a dictator. -/
theorem arrow_impossibility {n : ℕ} (hn : 0 < n) (F : Profile n → Fin 3)
    (hU : ∀ P x, (∀ i, ∀ y, y ≠ x → above (P i) x y) → F P = x)
    (hIIA : ∀ P P' a b, (∀ i, (above (P i) a b ↔ above (P' i) a b)) →
      ((F P = a ↔ F P' = a) ∧ (F P = b ↔ F P' = b)))
    (hND : ¬ ∃ d : Fin n, ∀ P, F P = (P d) 0) : False := by
  classical
  have hmem : (Finset.univ : Finset (Fin n)).Nonempty ∧
      ∀ a b : Fin 3, a ≠ b → SDec F Finset.univ a b :=
    ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩,
      all_pairs hn F hU hIIA Finset.univ 0 1 (by decide) (univ_weakDec hn F hU hIIA)⟩
  have hne_set : ∃ k, ∃ G : Finset (Fin n),
      (G.Nonempty ∧ ∀ a b : Fin 3, a ≠ b → SDec F G a b) ∧ G.card = k :=
    ⟨_, _, hmem, rfl⟩
  set k := Nat.find hne_set with hkdef
  obtain ⟨G₀, hG₀S, hG₀card⟩ := Nat.find_spec hne_set
  have hmin : ∀ G' : Finset (Fin n),
      (G'.Nonempty ∧ ∀ a b : Fin 3, a ≠ b → SDec F G' a b) → k ≤ G'.card := by
    intro G' hG'
    exact Nat.find_min' hne_set ⟨G', hG', rfl⟩
  rcases lt_or_ge G₀.card 2 with hlt | hge
  · -- minimal coalition is a singleton: it is a dictator
    have hcard1 : G₀.card = 1 := by
      have hpos := Finset.card_pos.mpr hG₀S.1
      omega
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard1
    subst hd
    apply hND
    refine ⟨d, fun P => ?_⟩
    apply dictKey _ (F P)
    intro y hyx
    have hSdec := hG₀S.2 ((P d) 0) y (Ne.symm hyx)
    apply hSdec.2 P
    intro i hi
    have hid : i = d := Finset.mem_singleton.mp hi
    rw [hid]
    show (P d).symm ((P d) 0) < (P d).symm y
    rw [Equiv.symm_apply_apply]
    have hne0 : (P d).symm y ≠ 0 := by
      intro hcon
      have h2 : (P d).symm y = (P d).symm ((P d) 0) := by
        rw [hcon, Equiv.symm_apply_apply]
      exact hyx ((P d).symm.injective h2)
    exact fin3_pos _ hne0
  · -- otherwise group contraction contradicts minimality
    obtain ⟨G', hsub, hne', hS'⟩ := group_contraction hn F hU hIIA G₀ hG₀S.2 hge
    have hle := hmin G' ⟨hne', hS'⟩
    have hlt' := Finset.card_lt_card hsub
    omega
