/-
  SigmaPAS.Supermartingale — FULL PROOF of Lemma 7.1

  Assembled 2026-10-19 from verified helper lemmas.
-/
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology ENNReal

namespace SigmaPAS

/-- Tail sum T(t) = Σ_{k≥0} δ(k+t). -/
noncomputable def tailSum (δ : ℕ → ℝ) (t : ℕ) : ℝ := ∑' k, δ (k + t)

theorem tailSum_succ (δ : ℕ → ℝ) (hδ : Summable δ) (t : ℕ) :
    tailSum δ t = δ t + tailSum δ (t + 1) := by
  have hg : Summable (fun k : ℕ => δ (k + t)) :=
    (summable_nat_add_iff t).mpr hδ
  have h1 := hg.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, zero_add] at h1
  have h2 : (∑' i : ℕ, δ (i + 1 + t)) = tailSum δ (t + 1) := by
    unfold tailSum
    apply tsum_congr
    intro i
    congr 1
    ring
  rw [h2] at h1
  unfold tailSum at h1 ⊢
  linarith [h1]

theorem tailSum_nonneg (δ : ℕ → ℝ) (hδ_nonneg : ∀ t, 0 ≤ δ t)
    (_hδ_summable : Summable δ) (t : ℕ) : 0 ≤ tailSum δ t := by
  unfold tailSum
  apply tsum_nonneg
  intro k
  exact hδ_nonneg _

theorem tendsto_tailSum_nhds_zero (δ : ℕ → ℝ) (hδ : Summable δ) :
    Tendsto (tailSum δ) atTop (𝓝 0) := by
  have hpart : Tendsto (fun t => ∑ i ∈ Finset.range t, δ i) atTop (𝓝 (∑' k, δ k)) :=
    hδ.hasSum.tendsto_sum_nat
  have heq : ∀ t, tailSum δ t = (∑' k, δ k) - ∑ i ∈ Finset.range t, δ i := by
    intro t
    have h1 := hδ.sum_add_tsum_nat_add t
    unfold tailSum
    linarith [h1]
  have hlim : Tendsto (fun t => (∑' k, δ k) - ∑ i ∈ Finset.range t, δ i) atTop
      (𝓝 ((∑' k, δ k) - ∑' k, δ k)) :=
    tendsto_const_nhds.sub hpart
  rw [sub_self] at hlim
  exact hlim.congr (fun t => (heq t).symm)

variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]
variable (F : Filtration ℕ ‹MeasurableSpace Ω›)

/-- One-step supermartingale inequality for Z_t = V_t + tail(t). -/
theorem onestep
    (V : ℕ → Ω → ℝ)
    (hV_nonneg : ∀ t ω, 0 ≤ V t ω)
    (hV_int : ∀ t, Integrable (V t) P)
    (α : ℝ) (hα : 0 < α ∧ α ≤ 1)
    (δ : ℕ → ℝ)
    (_hδ_nonneg : ∀ t, 0 ≤ δ t)
    (hδ_summable : Summable δ)
    (h_drift : ∀ t, ∀ᵐ ω ∂P,
        P[V (t + 1) | F t] ω ≤ (1 - α) * V t ω + δ t)
    (t : ℕ) :
    P[fun ω => V (t+1) ω + tailSum δ (t+1) | F t] ≤ᵐ[P]
      fun ω => V t ω + tailSum δ t := by
  have hsplit : P[fun ω => V (t+1) ω + tailSum δ (t+1) | F t]
      =ᵐ[P] (P[V (t+1) | F t] + fun _ => tailSum δ (t+1)) := by
    have h1 : (fun ω => V (t+1) ω + tailSum δ (t+1))
        = V (t+1) + (fun _ => tailSum δ (t+1)) := by
      funext ω; rfl
    rw [h1]
    have h2 := MeasureTheory.condExp_add (hV_int (t+1))
      (integrable_const (tailSum δ (t+1))) (F t)
    have h3 : P[fun _ : Ω => tailSum δ (t+1) | F t] = fun _ => tailSum δ (t+1) :=
      MeasureTheory.condExp_const (F.le t) _
    have h4 : P[V (t+1) | F t] + P[fun _ : Ω => tailSum δ (t+1) | F t]
        = P[V (t+1) | F t] + fun _ => tailSum δ (t+1) := by rw [h3]
    exact h2.trans (Filter.EventuallyEq.of_eq h4)
  have hdrift := h_drift t
  have htail := tailSum_succ δ hδ_summable t
  have hmul : ∀ ω, 0 ≤ α * V t ω :=
    fun ω => mul_nonneg (le_of_lt hα.1) (hV_nonneg t ω)
  have hkey : ∀ ω, (1 - α) * V t ω + δ t + tailSum δ (t+1)
      ≤ V t ω + tailSum δ t := by
    intro ω
    have hexpand : (1 - α) * V t ω = V t ω - α * V t ω := by ring
    rw [hexpand]
    linarith [htail, hmul ω]
  filter_upwards [hsplit, hdrift] with ω h1 h2
  rw [h1]
  show P[V (t+1) | F t] ω + tailSum δ (t+1) ≤ V t ω + tailSum δ t
  calc P[V (t+1) | F t] ω + tailSum δ (t+1)
      ≤ ((1 - α) * V t ω + δ t) + tailSum δ (t+1) := by gcongr
    _ = (1 - α) * V t ω + δ t + tailSum δ (t+1) := by ring
    _ ≤ V t ω + tailSum δ t := hkey ω

/-- Multi-step via tower property. -/
theorem multistep
    (Z : ℕ → Ω → ℝ)
    (hZ_int : ∀ t, Integrable (Z t) P)
    (hZ_adapt : ∀ t, StronglyMeasurable[F t] (Z t))
    (h_one : ∀ t, P[Z (t+1) | F t] ≤ᵐ[P] Z t)
    (i j : ℕ) (hij : i ≤ j) :
    P[Z j | F i] ≤ᵐ[P] Z i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero =>
      have h := MeasureTheory.condExp_of_stronglyMeasurable (F.le i) (hZ_adapt i) (hZ_int i)
      have h2 : P[Z (i + 0) | F i] =ᵐ[P] Z i := Filter.EventuallyEq.of_eq (by simpa using h)
      exact h2.le
  | succ n ih =>
      have htower : P[P[Z (i + (n+1)) | F (i+n)] | F i] =ᵐ[P] P[Z (i + (n+1)) | F i] :=
        MeasureTheory.condExp_condExp_of_le (F.mono (Nat.le_add_right _ _)) (F.le _)
      have hmono : P[P[Z (i + (n+1)) | F (i+n)] | F i] ≤ᵐ[P] P[Z (i+n) | F i] := by
        apply MeasureTheory.condExp_mono
        · apply MeasureTheory.integrable_condExp
        · exact hZ_int (i+n)
        · have h1 : i + (n + 1) = (i + n) + 1 := by ring
          rw [h1]
          exact h_one (i + n)
      have hih := ih (Nat.le_add_right i n)
      calc P[Z (i + (n+1)) | F i]
          =ᵐ[P] P[P[Z (i + (n+1)) | F (i+n)] | F i] := htower.symm
        _ ≤ᵐ[P] P[Z (i+n) | F i] := hmono
        _ ≤ᵐ[P] Z i := hih

/-- Integral form of drift. -/
theorem integral_drift
    (V : ℕ → Ω → ℝ)
    (hV_int : ∀ t, Integrable (V t) P)
    (α : ℝ) (δ : ℕ → ℝ)
    (h_drift : ∀ t, ∀ᵐ ω ∂P,
        P[V (t + 1) | F t] ω ≤ (1 - α) * V t ω + δ t)
    (t : ℕ) :
    ∫ ω, V (t+1) ω ∂P ≤ (1 - α) * (∫ ω, V t ω ∂P) + δ t := by
  have h1 : ∫ ω, V (t+1) ω ∂P = ∫ ω, P[V (t+1) | F t] ω ∂P :=
    (MeasureTheory.integral_condExp (F.le t)).symm
  rw [h1]
  have h2 : ∫ ω, P[V (t+1) | F t] ω ∂P
      ≤ ∫ ω, ((1 - α) * V t ω + δ t) ∂P := by
    apply integral_mono_ae
    · apply MeasureTheory.integrable_condExp
    · exact (Integrable.const_mul (hV_int t) _).add (integrable_const _)
    · exact h_drift t
  have h3 : ∫ ω, ((1 - α) * V t ω + δ t) ∂P
      = (1 - α) * (∫ ω, V t ω ∂P) + δ t := by
    rw [integral_add (Integrable.const_mul (hV_int t) _) (integrable_const _),
        integral_const_mul]
    simp [integral_const]
  linarith [h2, h3]

/-- Deterministic: drift with δ_t → 0 implies a_t → 0. -/
theorem drift_tendsto_zero
    (a : ℕ → ℝ) (δ : ℕ → ℝ) (α : ℝ)
    (ha_nonneg : ∀ t, 0 ≤ a t)
    (hα : 0 < α ∧ α ≤ 1)
    (hδ_nonneg : ∀ t, 0 ≤ δ t)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (h_rec : ∀ t, a (t+1) ≤ (1-α) * a t + δ t) :
    Tendsto a atTop (𝓝 0) := by
  have hα0 : 0 < α := hα.1
  have hr_nonneg : (0:ℝ) ≤ 1 - α := by linarith
  have hr_lt : (1:ℝ) - α < 1 := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hαε : (0:ℝ) < α * ε / 2 := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hδ_lim (α*ε/2) hαε
  have hδT : ∀ t ≥ T, δ t < α * ε / 2 := by
    intro t ht
    have h := hT t ht
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hδ_nonneg t)] at h
    exact h
  have hbound : ∀ t ≥ T, a t ≤ (1-α)^(t-T) * a T + ε/2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => simp; linarith
    | succ t ht ih =>
        have hrec := h_rec t
        have hδt := hδT t ht
        calc a (t+1) ≤ (1-α) * a t + δ t := hrec
          _ ≤ (1-α) * ((1-α)^(t-T) * a T + ε/2) + α*ε/2 := by
              have hmul := mul_le_mul_of_nonneg_left ih hr_nonneg
              linarith [hmul, hδt]
          _ = (1-α)^((t+1)-T) * a T + ε/2 := by
              have h1 : t + 1 - T = (t - T) + 1 := by omega
              rw [h1, pow_succ]; ring
  have hgeom : Tendsto (fun t : ℕ => (1-α)^(t-T) * a T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1-α)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
    have hshift : Tendsto (fun t : ℕ => t - T) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      exact eventually_atTop.mpr ⟨b + T, fun t ht => by omega⟩
    have h2 : Tendsto (fun t : ℕ => (1-α)^(t-T)) atTop (𝓝 0) := h1.comp hshift
    have h3 : Tendsto (fun t : ℕ => (1-α)^(t-T) * a T) atTop (𝓝 0) := by
      have h4 := h2.mul (tendsto_const_nhds (x := a T))
      simpa using h4
    exact h3
  obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.mp hgeom (ε/2) (by linarith)
  refine ⟨max T T', fun t ht => ?_⟩
  have htT : t ≥ T := le_of_max_le_left ht
  have htT' : t ≥ T' := le_of_max_le_right ht
  have h1 := hbound t htT
  have h2 := hT' t htT'
  rw [dist_zero_right, Real.norm_eq_abs] at h2
  have hnn : 0 ≤ (1-α)^(t-T) * a T :=
    mul_nonneg (pow_nonneg hr_nonneg _) (ha_nonneg T)
  rw [abs_of_nonneg hnn] at h2
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (ha_nonneg t)]
  linarith [h1, h2]

omit [IsProbabilityMeasure P] in
/-- eLpNorm of nonneg = ofReal of integral. -/
theorem eLpNorm_nonneg_eq_ofReal_integral
    (f : Ω → ℝ) (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [eLpNorm_one_eq_lintegral_enorm hf_int.aestronglyMeasurable]
  have h1 : ∀ ω, (‖f ω‖₊ : ℝ≥0∞) = ENNReal.ofReal (f ω) := by
    intro ω
    have h := hf_nonneg ω
    have hnn : ‖f ω‖₊ = ⟨f ω, h⟩ := by
      apply Subtype.ext
      show ‖f ω‖ = f ω
      rw [Real.norm_eq_abs, abs_of_nonneg h]
    rw [hnn]
    exact (ENNReal.ofReal_eq_coe_nnreal h).symm
  show (∫⁻ ω, (‖f ω‖₊ : ℝ≥0∞) ∂P) = _
  rw [lintegral_congr_ae (Filter.Eventually.of_forall h1)]
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg)]


/-- Lemma 7.1 (Alignment Lyapunov Drift) — FULL PROOF. -/
theorem lemma_7_1_supermartingale_convergence
    (V : ℕ → Ω → ℝ)
    (hV_nonneg : ∀ t ω, 0 ≤ V t ω)
    (hV_adapt : Adapted F V)
    (hV_int : ∀ t, Integrable (V t) P)
    (α : ℝ) (hα : 0 < α ∧ α ≤ 1)
    (δ : ℕ → ℝ)
    (hδ_nonneg : ∀ t, 0 ≤ δ t)
    (hδ_summable : Summable δ)
    (h_drift : ∀ t, ∀ᵐ ω ∂P,
        P[V (t + 1) | F t] ω ≤ (1 - α) * V t ω + δ t) :
    ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 0) := by
  -- Define Z_t = V_t + tail(t)
  set Z : ℕ → Ω → ℝ := fun t ω => V t ω + tailSum δ t with hZdef
  have hZ_nonneg : ∀ t ω, 0 ≤ Z t ω := fun t ω =>
    add_nonneg (hV_nonneg t ω) (tailSum_nonneg δ hδ_nonneg hδ_summable t)
  have hZ_int : ∀ t, Integrable (Z t) P := fun t =>
    (hV_int t).add (integrable_const _)
  have hZ_adapt : ∀ t, StronglyMeasurable[F t] (Z t) := fun t =>
    ((hV_adapt t).stronglyMeasurable.add stronglyMeasurable_const)
  have h_one : ∀ t, P[Z (t+1) | F t] ≤ᵐ[P] Z t := fun t =>
    onestep P F V hV_nonneg hV_int α hα δ hδ_nonneg hδ_summable h_drift t
  -- Supermartingale structure
  have h_super : Supermartingale Z F P :=
    ⟨hZ_adapt, fun i j hij => multistep P F Z hZ_int hZ_adapt h_one i j hij, hZ_int⟩
  -- Negate to submartingale
  have h_sub : Submartingale (fun t ω => -(Z t ω)) F P := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      exact (hZ_adapt t).neg
    · intro i j hij
      have h1 := h_super.2.1 i j hij
      have h2 : P[fun ω => -(Z j ω) | F i] =ᵐ[P] -(P[Z j | F i]) := by
        have h3 : (fun ω => -(Z j ω)) = -(Z j) := by funext ω; rfl
        rw [h3]
        exact MeasureTheory.condExp_neg _ _
      have h1neg : (-(Z i)) ≤ᵐ[P] (-(P[Z j | F i])) := by
        -- from h1 : P[Z j | F i] ≤ᵐ Z i, negate
        filter_upwards [h1] with ω hw
        simp only [Pi.neg_apply]
        linarith [hw]
      calc (fun ω => -(Z i ω)) ≤ᵐ[P] (-(Z i)) := by
            filter_upwards with ω; rfl
        _ ≤ᵐ[P] (-(P[Z j | F i])) := h1neg
        _ ≤ᵐ[P] P[fun ω => -(Z j ω) | F i] := by
            filter_upwards [h2] with ω hw
            rw [hw]
    · intro t
      exact (hZ_int t).neg
  -- L¹ bound
  have hE_le : ∀ n, ∫ ω, Z n ω ∂P ≤ ∫ ω, Z 0 ω ∂P := by
    intro n
    have h1 : ∫ ω, Z n ω ∂P = ∫ ω, P[Z n | F 0] ω ∂P :=
      (MeasureTheory.integral_condExp (F.le 0)).symm
    rw [h1]
    apply integral_mono_ae (MeasureTheory.integrable_condExp) (hZ_int 0)
    exact multistep P F Z hZ_int hZ_adapt h_one 0 n (Nat.zero_le n)
  have h_bdd : ∀ n, eLpNorm (fun ω => -(Z n ω)) 1 P
      ≤ ENNReal.ofReal (∫ ω, Z 0 ω ∂P) := by
    intro n
    have h1 : eLpNorm (fun ω => -(Z n ω)) 1 P = eLpNorm (Z n) 1 P := by
      have h2 : (fun ω => -(Z n ω)) = -(Z n) := by funext ω; rfl
      rw [h2]
      -- eLpNorm (-f) = eLpNorm f
      exact eLpNorm_neg _ _ _
    rw [h1]
    rw [eLpNorm_nonneg_eq_ofReal_integral P (Z n) (hZ_nonneg n) (hZ_int n)]
    apply ENNReal.ofReal_le_ofReal (hE_le n)
  -- Apply convergence: -(Z_n) → M a.s.
  have h_conv := h_sub.ae_tendsto_limitProcess h_bdd
  -- Simplify: -(Z n ω) → M ω implies Z n ω → -M ω
  have hZ_lim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop
      (𝓝 (-(F.limitProcess (fun t ω => -(Z t ω)) P ω))) := by
    filter_upwards [h_conv] with ω hw
    have h1 : (fun n => (fun t ω => -(Z t ω)) n ω) = fun n => -(Z n ω) := by
      funext n; rfl
    rw [h1] at hw
    -- hw : Tendsto (fun n => -(Z n ω)) atTop (𝓝 (M ω))
    -- so Z n ω → -M ω
    have h2 := hw.neg
    -- h2 : Tendsto (fun n => -(-(Z n ω))) atTop (𝓝 (-(M ω)))
    simpa using h2
  -- V_n = Z_n - tail_n → -M - 0
  have hV_lim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop
      (𝓝 (-(F.limitProcess (fun t ω => -(Z t ω)) P ω))) := by
    filter_upwards [hZ_lim] with ω hw
    have htail : Tendsto (fun n => tailSum δ n) atTop (𝓝 0) :=
      tendsto_tailSum_nhds_zero δ hδ_summable
    have h2 : (fun n => V n ω) = fun n => (Z n ω - tailSum δ n) := by
      funext n
      show V n ω = Z n ω - tailSum δ n
      rw [hZdef]
      ring
    rw [h2]
    have h3 := hw.sub htail
    simpa using h3
  -- E[V_n] → 0
  have hδ_zero : Tendsto δ atTop (𝓝 0) := hδ_summable.tendsto_atTop_zero
  have hEV : Tendsto (fun n => ∫ ω, V n ω ∂P) atTop (𝓝 0) := by
    apply drift_tendsto_zero _ _ α
    · intro t
      apply integral_nonneg
      intro ω
      exact hV_nonneg t ω
    · exact hα
    · exact hδ_nonneg
    · exact hδ_zero
    · intro t
      exact integral_drift P F V hV_int α δ h_drift t
  -- Fatou: the limit L'(ω) = -(limitProcess ...) must be 0 a.s.
  have hL'_zero : ∀ᵐ ω ∂P, (-(F.limitProcess (fun t ω => -(Z t ω)) P ω)) = 0 := by
    -- Fatou's lemma: ∫⁻ liminf V_n ≤ liminf ∫⁻ V_n
    -- LHS = ∫⁻ ofReal(L'), RHS = liminf ofReal(E[V_n]) = 0
    -- So ∫⁻ ofReal(L') = 0, thus L' = 0 a.e.
    have hmeas : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (V n ω)) P := by
      intro n
      have h1 : AEMeasurable (V n) P := (hV_int n).aestronglyMeasurable.aemeasurable
      have h2 : Measurable ENNReal.ofReal := ENNReal.continuous_ofReal.measurable
      have h3 := h2.comp_aemeasurable h1
      -- h3 : AEMeasurable (ENNReal.ofReal ∘ V n) P
      exact h3
    have hfatou := lintegral_liminf_le' (μ := P)
      (f := fun n ω => ENNReal.ofReal (V n ω)) (u := atTop) hmeas
    -- LHS: liminf ofReal(V_n ω) = ofReal(L' ω) a.e.
    have hLHS : ∀ᵐ ω ∂P, liminf (fun n => ENNReal.ofReal (V n ω)) atTop
        = ENNReal.ofReal (-(F.limitProcess (fun t ω => -(Z t ω)) P ω)) := by
      filter_upwards [hV_lim] with ω hw
      -- hw : Tendsto (fun n => V n ω) atTop (𝓝 (-(limitProcess ...)))
      have h1 : Tendsto (fun n => ENNReal.ofReal (V n ω)) atTop
          (𝓝 (ENNReal.ofReal (-(F.limitProcess (fun t ω => -(Z t ω)) P ω)))) :=
        (ENNReal.continuous_ofReal.tendsto (-(F.limitProcess (fun t ω => -(Z t ω)) P ω))).comp hw
      exact h1.liminf_eq
    -- RHS: liminf ∫⁻ ofReal(V_n) = 0
    have hRHS : liminf (fun n => ∫⁻ ω, ENNReal.ofReal (V n ω) ∂P) atTop = 0 := by
      have h1 : ∀ n, (∫⁻ ω, ENNReal.ofReal (V n ω) ∂P)
          = ENNReal.ofReal (∫ ω, V n ω ∂P) :=
        fun n => (ofReal_integral_eq_lintegral_ofReal (hV_int n)
          (Filter.Eventually.of_forall (hV_nonneg n))).symm
      have h2 : Tendsto (fun n => ENNReal.ofReal (∫ ω, V n ω ∂P)) atTop (𝓝 0) := by
        have h3 := (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp hEV
        simp only [ENNReal.ofReal_zero, Function.comp_def] at h3
        exact h3
      have h4 : (fun n => ∫⁻ ω, ENNReal.ofReal (V n ω) ∂P)
          = fun n => ENNReal.ofReal (∫ ω, V n ω ∂P) := funext h1
      rw [h4]
      exact h2.liminf_eq
    -- Combine
    have hle : (∫⁻ ω, ENNReal.ofReal (-(F.limitProcess (fun t ω => -(Z t ω)) P ω)) ∂P) ≤ 0 := by
      have h5 : (∫⁻ ω, liminf (fun n => ENNReal.ofReal (V n ω)) atTop ∂P)
          = ∫⁻ ω, ENNReal.ofReal (-(F.limitProcess (fun t ω => -(Z t ω)) P ω)) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hLHS] with ω hw
        exact hw
      rw [← h5]
      calc (∫⁻ ω, liminf (fun n => ENNReal.ofReal (V n ω)) atTop ∂P)
          ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (V n ω) ∂P) atTop := hfatou
        _ = 0 := hRHS
    -- So the lintegral is 0, thus ofReal(L') = 0 a.e., thus L' = 0 a.e.
    have heq : (∫⁻ ω, ENNReal.ofReal (-(F.limitProcess (fun t ω => -(Z t ω)) P ω)) ∂P) = 0 :=
      le_antisymm hle zero_le
    have hL'_meas : AEMeasurable (fun ω => ENNReal.ofReal (-(F.limitProcess (fun t ω => -(Z t ω)) P ω))) P := by
      have hV_ae : ∀ n, AEMeasurable (V n) P := fun n => (hV_int n).aestronglyMeasurable.aemeasurable
      have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop
          (𝓝 (-(F.limitProcess (fun t ω => -(Z t ω)) P ω))) := hV_lim
      have hL_ae : AEMeasurable (fun ω => -(F.limitProcess (fun t ω => -(Z t ω)) P ω)) P :=
        aemeasurable_of_tendsto_metrizable_ae' hV_ae hlim_ae
      have h2 : Measurable ENNReal.ofReal := ENNReal.continuous_ofReal.measurable
      exact h2.comp_aemeasurable hL_ae
    have hae := (lintegral_eq_zero_iff' hL'_meas).mp heq
    -- hae : ∀ᵐ ω, ENNReal.ofReal (-(limitProcess ...)) = 0
    filter_upwards [hae, hV_lim] with ω hw hlim
    -- hw : ENNReal.ofReal (-(limitProcess ...)) = 0, so -(limitProcess ...) ≤ 0
    have hle := ENNReal.ofReal_eq_zero.mp hw
    -- hlim : V_n ω → -(limitProcess ...), with V_n ≥ 0, so -(limitProcess ...) ≥ 0
    have hge : 0 ≤ -(F.limitProcess (fun t ω => -(Z t ω)) P ω) := by
      apply ge_of_tendsto hlim
      filter_upwards with n
      exact hV_nonneg n ω
    linarith [hle, hge]
  -- Conclude V_n → 0 a.s.
  filter_upwards [hV_lim, hL'_zero] with ω hw hL
  rw [hL] at hw
  exact hw

/-- Corollary: the alignment energy is a.s. bounded along each trajectory.
    (Restored 2026-10-19: follows from a.s. convergence; convergent
    real sequences are bounded.) -/
theorem alignment_energy_bounded
    (V : ℕ → Ω → ℝ)
    (hV_nonneg : ∀ t ω, 0 ≤ V t ω)
    (hV_adapt : Adapted F V)
    (hV_int : ∀ t, Integrable (V t) P)
    (α : ℝ) (hα : 0 < α ∧ α ≤ 1)
    (δ : ℕ → ℝ)
    (hδ_nonneg : ∀ t, 0 ≤ δ t)
    (hδ_summable : Summable δ)
    (h_drift : ∀ t, ∀ᵐ ω ∂P,
        P[V (t + 1) | F t] ω ≤ (1 - α) * V t ω + δ t) :
    ∀ᵐ ω ∂P, BddAbove (Set.range (fun n => V n ω)) := by
  have hconv := lemma_7_1_supermartingale_convergence P F V hV_nonneg hV_adapt
    hV_int α hα δ hδ_nonneg hδ_summable h_drift
  filter_upwards [hconv] with ω hw
  rw [Metric.tendsto_atTop] at hw
  obtain ⟨N, hN⟩ := hw 1 one_pos
  -- C bounds the finite head (sum of absolute values) and the tail
  -- (eventually within 1 of 0)
  set C := 1 + ∑ i ∈ Finset.range N, |V i ω| with hCdef
  have hC_nonneg_sum : 0 ≤ ∑ i ∈ Finset.range N, |V i ω| :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨C, ?_⟩
  rintro x ⟨n, rfl⟩
  by_cases hn : n < N
  · calc V n ω ≤ |V n ω| := le_abs_self _
      _ ≤ ∑ i ∈ Finset.range N, |V i ω| :=
          Finset.single_le_sum (f := fun i => |V i ω|)
            (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hn)
      _ ≤ C := by linarith [hC_nonneg_sum]
  · have hdist := hN n (Nat.le_of_not_lt hn)
    rw [dist_zero_right, Real.norm_eq_abs] at hdist
    have hle : V n ω ≤ 1 := by
      have := abs_lt.mp hdist
      linarith [this.2]
    linarith [hle, hC_nonneg_sum]

end SigmaPAS
