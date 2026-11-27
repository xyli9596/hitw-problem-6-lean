import Challenge
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Growth order from characteristic bounds and stability under polynomial addition. -/

open Asymptotics Filter Metric Polynomial Real Set ValueDistribution
open scoped Topology

namespace HITW

/-- For entire functions the characteristic is the circle mean of the
positive logarithm of the norm. -/
theorem characteristic_eq_circleAverage_of_entire {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) (r : ℝ) :
    characteristic f ⊤ r = circleAverage (fun z => log⁺ ‖f z‖) 0 r := by
  rw [characteristic, Pi.add_apply, proximity_top, logCounting_top,
    negPart_eq_zero.mpr (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf), map_zero, Pi.zero_apply, add_zero]

/-- Two-sided characteristic power bounds determine its logarithmic growth order. -/
theorem growthOrder_eq_of_characteristic_bounds {g : ℂ → ℂ} {q : ℕ} {c C : ℝ}
    (hc : 0 < c) (_hC : 0 < C)
    (h : ∀ᶠ r : ℝ in atTop, c * r^q ≤ characteristic g ⊤ r ∧
      characteristic g ⊤ r ≤ C * r^q) :
    growthOrder g = (q : EReal) := by
  let F (r : ℝ) := log (max 1 (characteristic g ⊤ r)) / log r
  let D := max 1 C
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hlim (a : ℝ) : Tendsto (fun r : ℝ => log a / log r + q) atTop (𝓝 (q : ℝ)) := by
    simpa only [zero_add] using
      (tendsto_log_atTop.const_div_atTop (log a)).add_const (q : ℝ)
  have hb : ∀ᶠ r : ℝ in atTop, log c / log r + q ≤ F r ∧ F r ≤ log D / log r + q := by
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with r hr hr₁
    have hr₀ : 0 < r := zero_lt_one.trans hr₁
    have hlog : 0 < log r := log_pos hr₁
    have hp : 0 < r^q := pow_pos hr₀ _
    have hform {a : ℝ} (ha : 0 < a) : log (a * r^q) / log r = log a / log r + q := by
      rw [log_mul ha.ne' hp.ne', log_pow, add_div, mul_div_cancel_right₀ _ hlog.ne']
    have hl : c * r^q ≤ max 1 (characteristic g ⊤ r) := hr.1.trans (le_max_right ..)
    have hu : max 1 (characteristic g ⊤ r) ≤ D * r^q :=
      max_le ((one_le_pow₀ hr₁.le).trans
        (le_mul_of_one_le_left hp.le (le_max_left ..)))
        (hr.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le))
    dsimp [F]
    rw [← hform hc, ← hform hD]
    exact ⟨div_le_div_of_nonneg_right (log_le_log (mul_pos hc hp) hl) hlog.le,
      div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans_le (le_max_left ..)) hu) hlog.le⟩
  have ht : Tendsto F atTop (𝓝 (q : ℝ)) :=
    (hlim c).squeeze' (hlim D) (hb.mono fun _ hr => hr.1) (hb.mono fun _ hr => hr.2)
  have ht' := EReal.tendsto_coe.mpr ht
  simpa only [growthOrder, F, EReal.coe_natCast] using ht'.limsup_eq

/-- The characteristic of a polynomial has a logarithmic upper bound. -/
theorem characteristic_polynomial_le (P : Polynomial ℂ) {r : ℝ} (hr : 1 ≤ r) :
    characteristic P.eval ⊤ r ≤
      log (max 1 (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖)) +
        (P.natDegree : ℝ) * log r := by
  let A : ℝ := max 1 (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖)
  have hA : 1 ≤ A := le_max_left ..
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hf : AnalyticOnNhd ℂ P.eval univ := AnalyticOnNhd.eval_polynomial P
  rw [characteristic_eq_circleAverage_of_entire hf]
  apply circleAverage_mono_on_of_le_circle
  · have hc : Continuous P.eval := continuous_iff_continuousAt.mpr fun z =>
      (hf z (mem_univ z)).continuousAt
    exact (continuous_posLog.comp (continuous_norm.comp hc)).continuousOn.circleIntegrable'
  · intro z hz
    have hz' : ‖z‖ = r := by simpa only [mem_sphere_zero_iff_norm, abs_of_nonneg hr₀.le] using hz
    have hp : ‖P.eval z‖ ≤ A * r^P.natDegree := by
      rw [eval_eq_sum_range]
      calc
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z^i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * r^P.natDegree := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul, norm_pow, hz']
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
        _ ≤ A * r^P.natDegree := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr₀.le _)
    have hlog : 1 ≤ A * r^P.natDegree := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hr)
    have hh := posLog_le_posLog (norm_nonneg _) hp
    rwa [posLog_eq_log (hlog.trans (le_abs_self _)), log_mul hAp.ne' (pow_ne_zero _ hr₀.ne'),
      log_pow] at hh

/-- A polynomial contributes a negligible characteristic even after the
constant from the characteristic sum inequality is included. -/
theorem characteristic_polynomial_add_log_two_eventually_le (P : Polynomial ℂ)
    {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, characteristic P.eval ⊤ r + log 2 ≤ ε * r^q := by
  let a := log (max 1 (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖))
  have hl : log =o[atTop] (fun r : ℝ => r^q) := by
    simpa only [rpow_natCast] using isLittleO_log_rpow_atTop (show (0 : ℝ) < q by exact_mod_cast hq)
  have ha : (fun _ : ℝ => a + log 2) =o[atTop] (fun r : ℝ => r^q) :=
    isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop hq.ne')))
  have hp : (fun r : ℝ => a + log 2 + (P.natDegree : ℝ) * log r) =o[atTop] (fun r : ℝ => r^q) :=
    ha.add (hl.const_mul_left _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hp.bound hε] with r hr h
  have hrpos : 0 ≤ r := zero_le_one.trans hr
  have hb : a + log 2 + (P.natDegree : ℝ) * log r ≤ ε * r^q :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hrpos q)] using h)
  have hP := characteristic_polynomial_le P hr
  change characteristic P.eval ⊤ r ≤ a + (P.natDegree : ℝ) * log r at hP
  linarith

/-- Adding a polynomial preserves two-sided characteristic bounds of positive power order. -/
theorem exists_characteristic_bounds_polynomial_add {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    (P : Polynomial ℂ) {q : ℕ} (hq : 0 < q) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ r : ℝ in atTop, c * r^q ≤ characteristic g ⊤ r ∧
      characteristic g ⊤ r ≤ C * r^q) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ᶠ r : ℝ in atTop,
      c' * r^q ≤ characteristic (fun z => P.eval z + g z) ⊤ r ∧
      characteristic (fun z => P.eval z + g z) ⊤ r ≤ C' * r^q := by
  have hP : AnalyticOnNhd ℂ P.eval univ := AnalyticOnNhd.eval_polynomial P
  have hPneg : AnalyticOnNhd ℂ (-P).eval univ := AnalyticOnNhd.eval_polynomial (-P)
  have he : (fun z => P.eval z + g z) + (-P).eval = g := by
    ext z
    simp [add_assoc, add_comm (g z)]
  have addM : ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f univ → Meromorphic f :=
    fun hf z => (hf z (mem_univ z)).meromorphicAt
  have heps : 0 < c/2 := by positivity
  refine ⟨c/2, C+c/2, heps, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ),
    characteristic_polynomial_add_log_two_eventually_le P hq heps,
    characteristic_polynomial_add_log_two_eventually_le (-P) hq heps] with r hrc hr hpr hnpr
  have ha := characteristic_add_top_le (addM hP) (addM hg) hr
  have hb := characteristic_add_top_le (addM (hP.add hg)) (addM hPneg) hr
  change characteristic ((fun z => P.eval z + g z) + (-P).eval) ⊤ r ≤
    characteristic (fun z => P.eval z + g z) ⊤ r + characteristic (-P).eval ⊤ r + log 2 at hb
  rw [he] at hb
  change characteristic (fun z => P.eval z + g z) ⊤ r ≤
    characteristic P.eval ⊤ r + characteristic g ⊤ r + log 2 at ha
  constructor <;> linarith

end HITW
