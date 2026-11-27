import Challenge
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Data.ENNReal.BigOperators

/-! Compare the public zero count with the divisor used in Jensen's formula. -/

open Filter Set Metric
open scoped BigOperators

namespace HITW

private theorem divisor_eq_orderNat {f : ℂ → ℂ} {K : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f K) (hz : z ∈ K) :
    MeromorphicOn.divisor f K z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz]
  by_cases h : analyticOrderAt f z = ⊤
  · simp [h, analyticOrderNatAt]
  · rw [← Nat.cast_analyticOrderNatAt h]
    simp

/-- The public zero count equals the total mass of the analytic divisor on
the same closed disk. Both definitions use weight zero at infinite order. -/
theorem zeroCount_eq_divisor_mass {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (r : ℝ) :
    zeroCount f r =
      ENNReal.ofReal (∑ᶠ z, (MeromorphicOn.divisor f (closedBall 0 r) z : ℝ)) := by
  classical
  let K := closedBall (0 : ℂ) r
  let D := MeromorphicOn.divisor f K
  have ha : AnalyticOnNhd ℂ f K := fun z _ => hf z
  have hD : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  let mass (z : ℂ) := (D z : ℝ)
  have hsupp : Function.support mass ⊆ (S : Set ℂ) := by
    intro z hz
    change mass z ≠ 0 at hz
    apply (D.finiteSupport (isCompact_closedBall _ _)).mem_toFinset.mpr
    intro he
    exact hz (by simp [mass, he])
  have hsupp_nonneg (z : ℂ) : 0 ≤ mass z := by
    change (0 : ℝ) ≤ (D z : ℝ)
    have hh : (0 : ℤ) ≤ D z := hD z
    exact_mod_cast hh
  have hweight (z : ℂ) :
      (if ‖z‖ ≤ r then (analyticOrderNatAt f z : ENNReal) else 0) =
        ENNReal.ofReal (mass z) := by
    have hzK : z ∈ K ↔ ‖z‖ ≤ r := by simp [K]
    by_cases hz : ‖z‖ ≤ r
    · simp [hz, mass, D, divisor_eq_orderNat ha (hzK.mpr hz)]
    · have hzero : D z = 0 := D.apply_eq_zero_of_notMem (fun h => hz (hzK.mp h))
      simp [hz, mass, hzero]
  have haS : ENNReal.ofReal (∑ᶠ z, mass z) = ∑ z ∈ S, ENNReal.ofReal (mass z) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp, ENNReal.ofReal_sum_of_nonneg]
    exact fun z _ => hsupp_nonneg z
  change zeroCount f r = ENNReal.ofReal (∑ᶠ z, mass z)
  rw [haS, zeroCount]
  simp_rw [hweight]
  apply le_antisymm
  · apply iSup_le
    intro s
    calc
      _ ≤ ∑ z ∈ S ∪ s, ENNReal.ofReal (mass z) :=
        Finset.sum_le_sum_of_subset (Finset.subset_union_right)
      _ = _ := by
        symm
        apply Finset.sum_subset Finset.subset_union_left
        intro z hu hz
        have hz0 : mass z = 0 := by
          by_contra h
          exact hz (hsupp h)
        simp [hz0]
  · exact le_iSup (fun s => ∑ z ∈ s, ENNReal.ofReal (mass z)) S

/-- The cast outside the finite sum used in the Jensen estimate agrees with
the cast inside it. -/
theorem zeroCount_eq_int_divisor_mass {f : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (r : ℝ) :
    zeroCount f r =
      ENNReal.ofReal ((∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 r) z : ℤ) : ℝ) := by
  rw [zeroCount_eq_divisor_mass hf r]
  congr 1
  symm
  exact map_finsum (Int.castRingHom ℝ)
    ((MeromorphicOn.divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall _ _))

end HITW
