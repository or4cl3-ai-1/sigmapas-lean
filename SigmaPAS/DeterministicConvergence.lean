/-
  SigmaPAS.DeterministicConvergence

  Deterministic Robbins–Monro convergence of the Phase Alignment Score.

  The state S lives in [0, 1] and is updated by
    S_{t+1} = Π (S_t + λ_t κ (1 - S_t)),
  the projection of a step of size λ_t towards the target 1 with
  restoring force κ (1 - S_t).  The Lyapunov function is
    V(S) = (1 - S)^2.

  Two facts are proved, with no `sorry`:

  * `lyapunov_descent`: one step multiplies V by exactly (1 - λ_t κ)^2.
    The update never leaves [0, 1] (because 0 < λ_t κ ≤ 1), so the
    projection is the identity and 1 - S_{t+1} = (1 - λ_t κ) (1 - S_t).

  * `convergence_to_optimum`: under the Robbins–Monro step-size
    conditions (λ_t → 0, ∑ λ_t = ∞, λ_t ≤ 1/κ), V(S_t) → 0, i.e.
    S_t → 1.  The proof is the closed form
      V_t = V_0 ∏_{i<t} (1 - λ_i κ)^2
    together with 1 - a ≤ exp(-a), which gives
      V_t ≤ V_0 exp(-2κ ∑_{i<t} λ_i) → 0.

  Scope note (read before citing this): the theorem is about a scalar
  in [0, 1] converging to 1 under the stated step-size conditions.  It
  says nothing about what the target 1 *means*: the ethical content
  lives entirely in the operator's choice of target / ethical manifold,
  which this file does not formalize.  In particular this is a
  deterministic statement — there is no probability space here, so
  nothing is claimed "almost surely".

  Note: the step-size field is named `lam` rather than `λ`, which Lean
  reserves for lambda abstraction; the meaning is unchanged.  The
  hypothesis `hlam_lim` (λ_t → 0) is kept from the original statement
  for fidelity, although the deterministic argument below only needs
  ∑ λ_t = ∞ and 0 < λ_t κ ≤ 1.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

open Filter Topology BigOperators Real

namespace SigmaPAS

/-- The state space is the closed interval [0, 1]. -/
def StateSpace := {s : ℝ // 0 ≤ s ∧ s ≤ 1}

namespace StateSpace

/-- Projection onto [0, 1], by clamping. -/
noncomputable def proj (x : ℝ) : StateSpace :=
  ⟨max 0 (min 1 x), by
    constructor
    · exact le_max_left 0 (min 1 x)
    · exact max_le (by norm_num) (min_le_left 1 x)⟩

instance : Coe StateSpace ℝ where
  coe s := s.val

end StateSpace

/-- Assumptions for deterministic Robbins–Monro convergence. -/
structure DeterministicAssumptions where
  κ : ℝ
  hκ : 0 < κ
  lam : ℕ → ℝ
  hlam_pos : ∀ n, 0 < lam n
  hlam_lim : Tendsto lam atTop (𝓝 0)
  hlam_sum : Tendsto (fun n => ∑ i ∈ Finset.range n, lam i) atTop atTop
  hlam_small : ∀ n, lam n ≤ 1 / κ

/-- Update rule: S_{t+1} = Π(S_t + λ_t * κ(1 - S_t)). -/
noncomputable def update (s : StateSpace) (a : DeterministicAssumptions) (t : ℕ) : StateSpace :=
  StateSpace.proj (s.val + a.lam t * (a.κ * (1 - s.val)))

/-- Lyapunov function V(S) = (1 - S)². -/
def lyapunov (s : StateSpace) : ℝ := (1 - s.val)^2

/-- Clamping is the identity on [0, 1]. -/
theorem proj_val_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (StateSpace.proj x).val = x := by
  show max 0 (min 1 x) = x
  rw [min_eq_right hx1, max_eq_right hx0]

/-- The step size times the restoring force lies in (0, 1]. -/
theorem lam_mul_kappa_pos (a : DeterministicAssumptions) (t : ℕ) :
    0 < a.lam t * a.κ :=
  mul_pos (a.hlam_pos t) a.hκ

theorem lam_mul_kappa_le_one (a : DeterministicAssumptions) (t : ℕ) :
    a.lam t * a.κ ≤ 1 :=
  (le_div_iff₀ a.hκ).mp (a.hlam_small t)

/-- The raw update stays in [0, 1], so the projection does nothing. -/
theorem update_val (s : StateSpace) (a : DeterministicAssumptions) (t : ℕ) :
    (update s a t).val = s.val + a.lam t * (a.κ * (1 - s.val)) := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ha0 := lam_mul_kappa_pos a t
  have ha1 := lam_mul_kappa_le_one a t
  have hy0 : 0 ≤ s.val + a.lam t * (a.κ * (1 - s.val)) := by
    have h : 0 ≤ a.lam t * (a.κ * (1 - s.val)) :=
      mul_nonneg (a.hlam_pos t).le (mul_nonneg a.hκ.le (by linarith))
    linarith
  have hy1 : s.val + a.lam t * (a.κ * (1 - s.val)) ≤ 1 := by
    have h : 1 - (s.val + a.lam t * (a.κ * (1 - s.val)))
        = (1 - a.lam t * a.κ) * (1 - s.val) := by ring
    have hnn : 0 ≤ (1 - a.lam t * a.κ) * (1 - s.val) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  unfold update
  rw [proj_val_of_mem hy0 hy1]

/-- One-step identity for the distance to the target. -/
theorem one_sub_update_val (s : StateSpace) (a : DeterministicAssumptions) (t : ℕ) :
    1 - (update s a t).val = (1 - a.lam t * a.κ) * (1 - s.val) := by
  rw [update_val]; ring

/-- One-step descent, as an equality: V is multiplied by (1 - λ_t κ)^2. -/
theorem lyapunov_update_eq (s : StateSpace) (a : DeterministicAssumptions) (t : ℕ) :
    lyapunov (update s a t) = lyapunov s * (1 - a.lam t * a.κ)^2 := by
  show (1 - (update s a t).val)^2 = (1 - s.val)^2 * (1 - a.lam t * a.κ)^2
  rw [one_sub_update_val]; ring

/-- One-step descent lemma. -/
theorem lyapunov_descent (s : StateSpace) (a : DeterministicAssumptions) (t : ℕ) :
    lyapunov (update s a t) ≤ lyapunov s * (1 - a.lam t * a.κ)^2 :=
  (lyapunov_update_eq s a t).le

/-- Main theorem: the system converges to the optimum S = 1. -/
theorem convergence_to_optimum (a : DeterministicAssumptions) (S : ℕ → StateSpace)
    (h_step : ∀ t, S (t + 1) = update (S t) a t) :
    Tendsto (fun t => lyapunov (S t)) atTop (𝓝 0) := by
  -- Closed form for V_t.
  have hV : ∀ t, lyapunov (S t)
      = lyapunov (S 0) * ∏ i ∈ Finset.range t, (1 - a.lam i * a.κ)^2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [h_step t, lyapunov_update_eq, ih, Finset.prod_range_succ]
      ring
  -- Exponential bound on V_t, from 1 - a ≤ exp(-a).
  have hbound : ∀ t, lyapunov (S t)
      ≤ lyapunov (S 0) * Real.exp (-2 * a.κ * ∑ i ∈ Finset.range t, a.lam i) := by
    intro t
    rw [hV t]
    have hprod : ∏ i ∈ Finset.range t, (1 - a.lam i * a.κ)^2
        ≤ Real.exp (-2 * a.κ * ∑ i ∈ Finset.range t, a.lam i) := by
      have hstep : ∀ i ∈ Finset.range t,
          (1 - a.lam i * a.κ)^2 ≤ Real.exp (-2 * (a.lam i * a.κ)) := by
        intro i _
        have ha0 := lam_mul_kappa_pos a i
        have ha1 := lam_mul_kappa_le_one a i
        have h1 : (1 : ℝ) - a.lam i * a.κ ≤ Real.exp (-(a.lam i * a.κ)) := by
          have h := Real.add_one_le_exp (-(a.lam i * a.κ))
          linarith
        have h2 : (1 - a.lam i * a.κ)^2 ≤ (Real.exp (-(a.lam i * a.κ)))^2 :=
          sq_le_sq' (by have hpos := Real.exp_pos (-(a.lam i * a.κ)); linarith) h1
        have h3 : (Real.exp (-(a.lam i * a.κ)))^2
            = Real.exp (-2 * (a.lam i * a.κ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        exact h2.trans_eq h3
      calc ∏ i ∈ Finset.range t, (1 - a.lam i * a.κ)^2
          ≤ ∏ i ∈ Finset.range t, Real.exp (-2 * (a.lam i * a.κ)) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) hstep
        _ = Real.exp (∑ i ∈ Finset.range t, -2 * (a.lam i * a.κ)) := by
            rw [Real.exp_sum]
        _ = Real.exp (-2 * a.κ * ∑ i ∈ Finset.range t, a.lam i) := by
            congr 1
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
    have hV0 : 0 ≤ lyapunov (S 0) := by
      show (0 : ℝ) ≤ (1 - (S 0).val)^2
      exact sq_nonneg _
    exact mul_le_mul_of_nonneg_left hprod hV0
  -- The right-hand side tends to 0, since the step-size sum diverges.
  have hRHS : Tendsto
      (fun t => lyapunov (S 0) * Real.exp (-2 * a.κ * ∑ i ∈ Finset.range t, a.lam i))
      atTop (𝓝 0) := by
    have hpos : Tendsto (fun n => (2 * a.κ) * ∑ i ∈ Finset.range n, a.lam i)
        atTop atTop :=
      Filter.Tendsto.const_mul_atTop (mul_pos two_pos a.hκ) a.hlam_sum
    have h1 : Tendsto (fun n => -2 * a.κ * ∑ i ∈ Finset.range n, a.lam i)
        atTop atBot := by
      have h := Filter.tendsto_neg_atTop_atBot.comp hpos
      exact h.congr (fun n => by
        show -((2 * a.κ) * ∑ i ∈ Finset.range n, a.lam i)
          = -2 * a.κ * ∑ i ∈ Finset.range n, a.lam i
        ring)
    have h2 : Tendsto
        (fun n => Real.exp (-2 * a.κ * ∑ i ∈ Finset.range n, a.lam i))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 := h2.const_mul (lyapunov (S 0))
    simpa using h3
  -- Squeeze V_t to 0.
  exact squeeze_zero
    (fun t => by
      have hnn : (0 : ℝ) ≤ (1 - (S t).val)^2 := sq_nonneg _
      exact hnn)
    (fun t => hbound t)
    hRHS

end SigmaPAS
