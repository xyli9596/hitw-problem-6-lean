import Verified.CharacteristicGrowthOrder
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The Nevanlinna characteristic of the exponential of a polynomial. -/

open Filter Set Metric Polynomial Real ValueDistribution
open scoped BigOperators

namespace HITW

private theorem characteristic_exp_eq (Q : Polynomial ℂ) (r : ℝ) :
    characteristic (fun z => Complex.exp (Q.eval z)) ⊤ r =
      circleAverage (fun z => max 0 (Q.eval z).re) 0 r := by
  let f := fun z => Complex.exp (Q.eval z)
  have hf : AnalyticOnNhd ℂ f univ := fun z hz =>
    (AnalyticOnNhd.eval_polynomial Q z hz).cexp'
  change characteristic f ⊤ r = _
  rw [characteristic_eq_circleAverage_of_entire hf]
  congr 1
  funext z
  simp [f, Complex.norm_exp, posLog_apply]

private theorem positive_circleAverage_monomial (a : ℂ) (ha : a ≠ 0) (q : ℕ) (hq : 0 < q) :
    0 < circleAverage (fun z : ℂ => max 0 (a * z ^ q).re) 0 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq ((‖a‖ : ℂ) / a) hq
  have hun : ‖u‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg u) hq.ne').mp
    rw [← norm_pow, hu, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr ha)]
  have hw : circleMap 0 1 u.arg = u := calc
    _ = (‖u‖ : ℂ) * Complex.exp (u.arg * Complex.I) := by rw [circleMap_zero, hun]
    _ = u := Complex.norm_mul_exp_arg_mul_I u
  have hreal : (a * u ^ q).re = ‖a‖ := by
    rw [hu, ← mul_div_assoc, mul_comm a _, mul_div_cancel_right₀ _ ha, Complex.ofReal_re]
  rw [circleAverage_eq_integral_add (u.arg - π), smul_eq_mul]
  refine mul_pos (inv_pos.mpr two_pi_pos) (intervalIntegral.integral_pos two_pi_pos ?_ ?_ ?_)
  · exact (show Continuous (fun θ : ℝ =>
      max 0 (a * circleMap 0 1 (θ + (u.arg - π)) ^ q).re) by fun_prop).continuousOn
  · exact fun θ _ => le_max_left _ _
  · refine ⟨π, ⟨pi_pos.le, by linarith [pi_pos]⟩, ?_⟩
    have hθ : π + (u.arg - π) = u.arg := by ring
    simp only [hθ, hw, hreal]
    exact (norm_pos_iff.mpr ha).trans_le (le_max_right _ _)

private theorem circleAverage_monomial_scale (a : ℂ) (q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    circleAverage (fun z : ℂ => max 0 (a * z ^ q).re) 0 r =
      r ^ q * circleAverage (fun z : ℂ => max 0 (a * z ^ q).re) 0 1 := by
  conv_lhs => rw [circleAverage_eq_circleAverage_zero_one]
  have h (z : ℂ) : max 0 (a * ((r : ℂ) * z + 0) ^ q).re =
      r ^ q • max 0 (a * z ^ q).re := by
    have hc : a * ((r : ℂ) * z + 0) ^ q = (r : ℂ) ^ q * (a * z ^ q) := by
      rw [add_zero, mul_pow]
      ring
    rw [hc, ← Complex.ofReal_pow, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
    rw [mul_max_of_nonneg _ _ (pow_nonneg hr q), mul_zero]
  simp_rw [h, circleAverage_fun_smul, smul_eq_mul]

private theorem norm_eval_le_pow_of_natDegree_le (P : Polynomial ℂ) {d : ℕ}
    (hd : P.natDegree ≤ d) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ K * ‖z‖ ^ d := by
  let s := Finset.range (P.natDegree + 1)
  refine ⟨∑ i ∈ s, ‖P.coeff i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro z hz
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz
    ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd)) (norm_nonneg _)

/-- The characteristic of `exp Q` is bounded above and below by positive
constant multiples of `r ^ Q.natDegree` when the polynomial has positive degree. -/
theorem exists_characteristic_exp_polynomial_bounds (Q : Polynomial ℂ) (hq : 0 < Q.natDegree) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      c * r ^ Q.natDegree ≤ characteristic (fun z => Complex.exp (Q.eval z)) ⊤ r ∧
      characteristic (fun z => Complex.exp (Q.eval z)) ⊤ r ≤ C * r ^ Q.natDegree := by
  let q := Q.natDegree
  let a := Q.leadingCoeff
  let L := fun z : ℂ => max 0 (a * z ^ q).re
  let M := circleAverage L 0 1
  have hQ : Q ≠ 0 := fun h => by simp [h] at hq
  have hM : 0 < M := positive_circleAverage_monomial a (leadingCoeff_ne_zero.mpr hQ) q hq
  obtain ⟨K, hK, hbound⟩ := norm_eval_le_pow_of_natDegree_le Q.eraseLead Q.eraseLead_natDegree_le
  refine ⟨M / 2, M + K, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * K / M)] with r hr hrK
  let F := fun z => max 0 (Q.eval z).re
  have hFc : Continuous F := by dsimp [F]; fun_prop
  have hLc : Continuous L := by dsimp [L]; fun_prop
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hFint : CircleIntegrable F 0 r := hFc.continuousOn.circleIntegrable hr₀
  have hLint : CircleIntegrable L 0 r := hLc.continuousOn.circleIntegrable hr₀
  have heval (z : ℂ) : Q.eval z = Q.eraseLead.eval z + a * z ^ q := by
    have he := congrArg (fun P : Polynomial ℂ => P.eval z) Q.eraseLead_add_monomial_natDegree_leadingCoeff
    simpa only [eval_add, eval_monomial] using he.symm
  have hlocal (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |r|) : |F z - L z| ≤ K * r ^ (q - 1) := by
    have hzr : ‖z‖ = r := by simpa [abs_of_nonneg hr₀] using mem_sphere_zero_iff_norm.mp hz
    calc
      |F z - L z| ≤ |(Q.eval z).re - (a * z ^ q).re| := by
        simpa only [F, L, max_comm] using abs_max_sub_max_le_abs (Q.eval z).re (a * z ^ q).re 0
      _ = |(Q.eraseLead.eval z).re| := by rw [heval, Complex.add_re, add_sub_cancel_right]
      _ ≤ ‖Q.eraseLead.eval z‖ := Complex.abs_re_le_norm _
      _ ≤ _ := by simpa only [hzr] using hbound z (hzr ▸ hr)
  have herr : |circleAverage F 0 r - circleAverage L 0 r| ≤ K * r ^ (q - 1) := by
    rw [← circleAverage_fun_sub hFint hLint]
    apply (abs_circleAverage_le_circleAverage_abs (f := fun z => F z - L z)).trans
    exact circleAverage_mono_on_of_le_circle
      (hFc.sub hLc).abs.continuousOn.circleIntegrable' hlocal
  have hScale : circleAverage L 0 r = M * r ^ q := by
    simpa only [L, M, mul_comm] using circleAverage_monomial_scale a q hr₀
  rw [hScale] at herr
  rw [characteristic_exp_eq]
  change (M / 2) * r ^ q ≤ circleAverage F 0 r ∧ circleAverage F 0 r ≤ (M + K) * r ^ q
  have hp : r ^ q = r ^ (q - 1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ q from hq)]
  have hKsmall : K ≤ (M / 2) * r := by
    rw [div_le_iff₀ hM] at hrK
    linarith [mul_comm r M]
  have hlower : K * r ^ (q - 1) ≤ (M / 2) * r ^ q := by
    rw [hp]
    calc
      K * r ^ (q - 1) ≤ ((M / 2) * r) * r ^ (q - 1) :=
        mul_le_mul_of_nonneg_right hKsmall (pow_nonneg hr₀ _)
      _ = _ := by ring
  have hupper : K * r ^ (q - 1) ≤ K * r ^ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le _ _)) hK
  have hh := abs_le.mp herr
  constructor <;> nlinarith

end HITW
