import Verified.EdgeDegeneration
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! The common disk and uniform boundary setup for Section 3.4. -/

open Filter Topology Set Metric

namespace HITW.Section3

/-- The zero at the center is isolated, and the same circle is zero-free
for all parameters in a fixed neighborhood of `(0,w₀)`. -/
theorem exists_root_cylinder (H : ℂ → ℂ × ℂ → ℂ) (z₀ w₀ : ℂ)
    (hw₀ : w₀ ≠ 0)
    (hA : ∀ p : ℂ × (ℂ × ℂ), p.2.2 ≠ 0 →
      AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => H x.1 x.2) p)
    (hN : (fun z : ℂ => H 0 (z, w₀)) ≠ 0) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ρ < ‖w₀‖ ∧
      (∀ z ∈ closedBall z₀ r, z ≠ z₀ → H 0 (z,w₀) ≠ 0) ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ w ∈ closedBall w₀ ρ,
        ∀ z ∈ sphere z₀ r, H t (z,w) ≠ 0 := by
  have h0 : AnalyticOnNhd ℂ (fun z : ℂ => H 0 (z,w₀)) univ := by
    intro z _
    exact AnalyticAt.comp (f := fun z : ℂ => ((0 : ℂ), (z,w₀))) (hA (0,(z,w₀)) hw₀)
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  have hnot : ¬ (∀ᶠ z in 𝓝 z₀, H 0 (z,w₀) = 0) := by
    intro he
    exact hN (h0.eq_of_eventuallyEq analyticOnNhd_const he)
  have hloc := ((h0 z₀ (mem_univ z₀)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  obtain ⟨R, hR, hlarge⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hloc)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hRr : r < R := half_lt_self hR
  have hiso (z : ℂ) (hz : z ∈ closedBall z₀ r) (hne : z ≠ z₀) : H 0 (z,w₀) ≠ 0 :=
    hlarge (closedBall_subset_ball hRr hz) hne
  have hnear : ∀ᶠ p in 𝓝 ((0 : ℂ), w₀), ∀ z ∈ sphere z₀ r, H p.1 (z,p.2) ≠ 0 := by
    apply (isCompact_sphere z₀ r).eventually_forall_of_forall_eventually
    intro z hz
    have hzne : z ≠ z₀ := ne_of_mem_sphere hz hr.ne'
    have hval := hiso z (sphere_subset_closedBall hz) hzne
    have hc : Continuous (fun p : (ℂ × ℂ) × ℂ => (p.1.1,(p.2,p.1.2))) := by
      fun_prop
    have hca : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => H p.1.1 (p.2,p.1.2)) ((0,w₀),z) :=
      by
        change ContinuousAt ((fun x : ℂ × (ℂ × ℂ) => H x.1 x.2) ∘
          (fun p : (ℂ × ℂ) × ℂ => (p.1.1,(p.2,p.1.2)))) ((0,w₀),z)
        exact ContinuousAt.comp (x := (((0 : ℂ),w₀),z))
          (g := fun x : ℂ × (ℂ × ℂ) => H x.1 x.2)
          (hA (0,(z,w₀)) hw₀).continuousAt hc.continuousAt
    exact hca.eventually_ne hval
  obtain ⟨R', hR', hlarge'⟩ := Metric.mem_nhds_iff.mp hnear
  let ρ := min (R' / 2) (‖w₀‖ / 2)
  have hnw : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  have hρ : 0 < ρ := lt_min (half_pos hR') (half_pos hnw)
  have hρ₁ : ρ < R' := (min_le_left _ _).trans_lt (half_lt_self hR')
  have hρ₂ : ρ < ‖w₀‖ := (min_le_right _ _).trans_lt (half_lt_self hnw)
  refine ⟨r, ρ, hr, hρ, hρ₂, hiso, ?_⟩
  intro t ht w hw
  have hp : (t,w) ∈ ball ((0 : ℂ), w₀) R' := by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball hρ₁.le ht, closedBall_subset_ball hρ₁ hw⟩
  exact hlarge' hp

/-- On a disk avoiding zero in the second variable, the compact uniform
convergence from Section 2 gives locally uniform convergence of each slice. -/
theorem slice_tendstoLocallyUniformly {H : ℂ → ℂ × ℂ → ℂ}
    (hH : ∀ K : Set (ℂ × ℂ), IsCompact K → (∀ zw ∈ K, zw.2 ≠ 0) →
      TendstoUniformlyOn H (H 0) (𝓝 0) K)
    (t : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 0))
    {U : Set ℂ} (hU : IsOpen U) {w : ℂ} (hw : w ≠ 0) :
    TendstoLocallyUniformlyOn (fun n z => H (t n) (z,w))
      (fun z => H 0 (z,w)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K _ hK
  let e : ℂ → (ℂ × ℂ) := fun z => (z,w)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hu := hH (e '' K) (hK.image he) (by rintro _ ⟨z, hz, rfl⟩; exact hw)
  have hc := hu.comp e
  have hmono : K ⊆ e ⁻¹' (e '' K) := fun z hz => mem_image_of_mem e hz
  intro W hW
  exact ht.eventually ((hc.mono hmono) W hW)

end HITW.Section3
