import Mathlib.Analysis.Complex.JensenFormula

/-! Jensen's inequality bounds the zero divisor of an entire function of
exponential type by a linear function of the disk radius. -/

open MeromorphicOn Metric Set

namespace HITW.JensenLinearBound

private theorem divisor_mass_mono {F : ℂ → ℂ} {K L : Set ℂ}
    (hF : AnalyticOnNhd ℂ F L) (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L) :
    ∑ᶠ z, (MeromorphicOn.divisor F K z : ℝ) ≤
      ∑ᶠ z, (MeromorphicOn.divisor F L z : ℝ) := by
  refine finsum_le_finsum' ?_ ?_ fun z => ?_
  · exact ((MeromorphicOn.divisor F K).finiteSupport hK).subset
      (fun z hz => by simpa using hz)
  · exact ((MeromorphicOn.divisor F L).finiteSupport hL).subset
      (fun z hz => by simpa using hz)
  · by_cases hz : z ∈ K
    · rw [AnalyticOnNhd.divisor_apply (hF.mono hKL) hz,
        AnalyticOnNhd.divisor_apply hF (hKL hz)]
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, Int.cast_zero]
      have hn : (0 : ℤ) ≤ MeromorphicOn.divisor F L z :=
        AnalyticOnNhd.divisor_nonneg hF z
      exact Int.cast_nonneg hn

private theorem divisor_mass_center_le_linear {F : ℂ → ℂ}
    (hF : ∀ z, AnalyticAt ℂ F z) {A B : ℝ}
    (hg : ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) {c : ℂ} (hc : F c ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      (∑ᶠ z, (MeromorphicOn.divisor F (closedBall c r) z : ℝ)) ≤ C * r := by
  let A' := max A 1
  let B' := max B 0
  let D := |Real.log A' - Real.log ‖F c‖| + B' * (‖c‖ + 2)
  have hA : 1 ≤ A' := le_max_right _ _
  have hA₀ : 0 < A' := zero_lt_one.trans_le hA
  have hB : 0 ≤ B' := le_max_right _ _
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (mul_nonneg hB (by positivity))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨D / Real.log 2, div_nonneg hD hlog2.le, fun r hr => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hR₀ : 0 < 2 * r := mul_pos two_pos hr₀
  let M := A' * Real.exp (B' * (‖c‖ + 2 * r))
  have hM : 1 ≤ M := by
    have hExp := Real.one_le_exp (mul_nonneg hB (by positivity : 0 ≤ ‖c‖ + 2 * r))
    calc
      1 ≤ A' := hA
      _ ≤ M := le_mul_of_one_le_right hA₀.le hExp
  have hbound : ∀ z ∈ sphere c |2 * r|, ‖F z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - c‖ = 2 * r := by
      simpa [mem_sphere, dist_eq_norm, abs_of_pos hR₀] using hz
    have hn : ‖z‖ ≤ ‖c‖ + 2 * r := by
      calc
        ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = _ := by rw [hdist, add_comm]
    have he : Real.exp (B * ‖z‖) ≤ Real.exp (B' * (‖c‖ + 2 * r)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn hB))
    exact (hg z).trans ((mul_le_mul_of_nonneg_right
      (le_max_left A 1) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left he hA₀.le))
  -- This is the same radius-doubling step as CRGLevinAnalytic.zero_count_exp_bound.
  have hJ := AnalyticOnNhd.sum_divisor_le
    (c := c) (r := r) (R := 2 * r) (by simpa [abs_of_pos hr₀] using hr₀)
    (by rw [abs_of_pos hr₀, abs_of_pos hR₀]; linarith) hM
    (fun z _ => hF z) hc hbound
  rw [abs_of_pos hr₀, mul_div_cancel_right₀ _ hr₀.ne'] at hJ
  have hcast : ((∑ᶠ z, MeromorphicOn.divisor F (closedBall c r) z : ℤ) : ℝ) =
      ∑ᶠ z, (MeromorphicOn.divisor F (closedBall c r) z : ℝ) := by
    simpa only [Int.coe_castRingHom] using
      map_finsum (Int.castRingHom ℝ)
        ((MeromorphicOn.divisor F (closedBall c r)).finiteSupport (isCompact_closedBall c r))
  have hJ' : (∑ᶠ z, (MeromorphicOn.divisor F (closedBall c r) z : ℝ)) ≤
      Real.log (M / ‖F c‖) / Real.log 2 := by
    rw [← hcast]
    exact hJ
  have hlog : Real.log (M / ‖F c‖) =
      Real.log A' + B' * (‖c‖ + 2 * r) - Real.log ‖F c‖ := by
    rw [Real.log_div (zero_lt_one.trans_le hM).ne' (norm_ne_zero_iff.mpr hc)]
    unfold M
    rw [Real.log_mul hA₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hbound' : Real.log (M / ‖F c‖) ≤ D * r := by
    rw [hlog]
    have h₁ := (le_abs_self (Real.log A' - Real.log ‖F c‖)).trans
      (le_mul_of_one_le_right (abs_nonneg _) hr)
    have h₂ := mul_le_mul_of_nonneg_left hr (mul_nonneg hB (norm_nonneg c))
    dsimp [D]
    nlinarith only [h₁, h₂]
  calc
    _ ≤ Real.log (M / ‖F c‖) / Real.log 2 := hJ'
    _ ≤ (D * r) / Real.log 2 := div_le_div_of_nonneg_right hbound' hlog2.le
    _ = _ := mul_div_right_comm _ _ _

/-- The total multiplicity in a closed disk is at most linear in its
radius for an entire function of exponential type. Jensen's inequality
is applied at a point where the function is nonzero. -/
theorem divisor_mass_le_linear {F : ℂ → ℂ} (hF : ∀ z, AnalyticAt ℂ F z)
    {A B : ℝ} (hg : ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      (∑ᶠ z, (MeromorphicOn.divisor F (closedBall 0 r) z : ℝ)) ≤ C * r := by
  by_cases h : ∃ a, F a ≠ 0
  · obtain ⟨c, hc⟩ := h
    obtain ⟨C, hC, hb⟩ := divisor_mass_center_le_linear hF hg hc
    refine ⟨C * (1 + ‖c‖), mul_nonneg hC (by positivity), fun r hr => ?_⟩
    have hsubset : closedBall (0 : ℂ) r ⊆ closedBall c (r + ‖c‖) := by
      intro z hz
      have hz' : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add_left hz' _)
    have hbig : 1 ≤ r + ‖c‖ := le_trans hr (le_add_of_nonneg_right (norm_nonneg c))
    have hlin : r + ‖c‖ ≤ (1 + ‖c‖) * r := by
      rw [add_mul, one_mul]
      exact add_le_add_right (le_mul_of_one_le_right (norm_nonneg c) hr) r
    calc
      _ ≤ ∑ᶠ z, (MeromorphicOn.divisor F (closedBall c (r + ‖c‖)) z : ℝ) :=
        divisor_mass_mono (fun z _ => hF z) (isCompact_closedBall 0 r)
          (isCompact_closedBall c _) hsubset
      _ ≤ C * (r + ‖c‖) := hb _ hbig
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlin hC
  · push Not at h
    have hf : F = fun _ => 0 := funext h
    refine ⟨0, le_rfl, fun r _ => ?_⟩
    simp [hf]

end HITW.JensenLinearBound
