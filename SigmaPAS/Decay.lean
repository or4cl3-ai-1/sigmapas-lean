/-
  SigmaPAS.Decay

  Formalization of Assumption 4.3 of Paper I §4.3.

  The verification-degradation sequence is
  δ(t) = 1 / (t+1)^(2+η) for some η > 0.  Under this assumption
  both Σ δ(t) < ∞ and Σ √δ(t) < ∞ hold, by the p-series test
  with exponents p = 2+η > 1 and p = (2+η)/2 = 1+η/2 > 1.

  REPAIRED 2026-10-18: the compendium version did not elaborate under
  Mathlib master / Lean v4.36.  Fixes: import `Mathlib.Analysis.PSeries`;
  use `Real.summable_one_div_nat_rpow` (real exponent) instead of
  `Real.summable_one_div_nat_pow` (natural exponent); give `f`
  explicitly to `summable_nat_add_iff` (higher-order unification
  otherwise shifts twice); direct rpow computation for the √ lemma.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SigmaPAS

/-- Configuration parameters for the stochastic verification decay. -/
structure DecayConfig where
  eta  : ℝ
  h_eta : 0 < eta

/-- Verification degradation sequence δ(t) = 1/(t+1)^(2+η). -/
noncomputable def delta_U (cfg : DecayConfig) (t : ℕ) : ℝ :=
  1 / ((t : ℝ) + 1) ^ (2 + cfg.eta)

/-- Summability of δ(t) (p-series test, p = 2+η > 1). -/
theorem delta_U_summable (cfg : DecayConfig) :
    Summable (fun t : ℕ => delta_U cfg t) := by
  have hp : 1 < (2 + cfg.eta : ℝ) := by linarith [cfg.h_eta]
  have hbase : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ)^(2 + cfg.eta)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have heq : (fun t : ℕ => delta_U cfg t)
      = fun n : ℕ => (fun m : ℕ => (1:ℝ) / (m:ℝ)^(2 + cfg.eta)) (n + 1) := by
    funext t
    simp only [delta_U]
    push_cast
    ring_nf
  rw [heq]
  exact (summable_nat_add_iff (f := fun n : ℕ => (1:ℝ) / (n:ℝ)^(2 + cfg.eta)) 1).mpr hbase

/-- Pointwise: √(δ(t)) = 1/(t+1)^((2+η)/2). -/
theorem sqrt_delta_U_eq (cfg : DecayConfig) (t : ℕ) :
    Real.sqrt (delta_U cfg t) = 1 / ((t : ℝ) + 1) ^ ((2 + cfg.eta) / 2) := by
  have hx : (0:ℝ) ≤ (t:ℝ) + 1 := by positivity
  have h1 : Real.sqrt (1 / ((t:ℝ)+1)^(2+cfg.eta))
      = 1 / Real.sqrt (((t:ℝ)+1)^(2+cfg.eta)) := by
    rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ 1)]
    simp
  have h2 : Real.sqrt (((t:ℝ)+1)^(2+cfg.eta)) = ((t:ℝ)+1)^((2+cfg.eta)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    congr 1
    ring
  simp only [delta_U]
  rw [h1, h2]

/-- Summability of √δ(t) (p-series test, p = 1+η/2 > 1). -/
theorem sqrt_delta_U_summable (cfg : DecayConfig) :
    Summable (fun t : ℕ => Real.sqrt (delta_U cfg t)) := by
  have hp : 1 < ((2 + cfg.eta) / 2 : ℝ) := by linarith [cfg.h_eta]
  have hbase : Summable (fun n : ℕ => (1:ℝ) / (n:ℝ)^((2 + cfg.eta)/2)) :=
    Real.summable_one_div_nat_rpow.mpr hp
  have heq : (fun t : ℕ => Real.sqrt (delta_U cfg t))
      = fun n : ℕ => (fun m : ℕ => (1:ℝ) / (m:ℝ)^((2 + cfg.eta)/2)) (n + 1) := by
    funext t
    rw [sqrt_delta_U_eq]
    push_cast
    ring_nf
  rw [heq]
  exact (summable_nat_add_iff (f := fun n : ℕ => (1:ℝ) / (n:ℝ)^((2 + cfg.eta)/2)) 1).mpr hbase

/-- The combined assumption of Paper I §4.3, packaged. -/
theorem decay_assumption (cfg : DecayConfig) :
    Summable (fun t : ℕ => delta_U cfg t) ∧
    Summable (fun t : ℕ => Real.sqrt (delta_U cfg t)) :=
  ⟨delta_U_summable cfg, sqrt_delta_U_summable cfg⟩

end SigmaPAS
