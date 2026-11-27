import Verified.RegularAlgebraicCover
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Holomorphic roots extend meromorphically across a puncture. -/

open Filter Topology Set Polynomial
open scoped BigOperators

namespace HITW.RegularAlgebraicCover

/-- A holomorphic branch of a monic polynomial with meromorphic coefficients
can have at most a pole at the puncture. It is enough that the fixed degree
and the polynomial equation hold on a punctured neighborhood. -/
theorem meromorphicAt_of_monic_root {d : ℕ} (hd : 0 < d)
    (p : ℂ → Polynomial ℂ) (x : ℂ → ℂ)
    (hc : ∀ i < d, MeromorphicAt (fun s => (p s).coeff i) 0)
    (hm : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (p s).Monic ∧ (p s).natDegree = d ∧ (p s).IsRoot (x s))
    (hx : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ x s) :
    MeromorphicAt x 0 := by
  classical
  have hcoef (i : ℕ) (hi : i ∈ Finset.range d) :
      ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ n * ‖(p s).coeff i‖ ≤ C := by
    obtain ⟨n, hn⟩ := hc i (Finset.mem_range.mp hi)
    simp only [sub_zero, smul_eq_mul] at hn
    let C := ‖(0 : ℂ) ^ n * (p 0).coeff i‖ + 1
    refine ⟨n, C, by positivity, ?_⟩
    let f := fun s : ℂ => ‖s ^ n * (p s).coeff i‖
    have hf : ContinuousAt f 0 := hn.continuousAt.norm
    have he : ∀ᶠ s in 𝓝 (0 : ℂ), f s < C :=
      hf.eventually_lt continuousAt_const (lt_add_one _)
    exact (he.filter_mono nhdsWithin_le_nhds).mono (fun s hs => by
      simpa only [f, norm_mul, norm_pow] using hs.le)
  choose n₀ C₀ hC₀ hcoeff₀ using hcoef
  let n (i : ℕ) := if hi : i ∈ Finset.range d then n₀ i hi else 0
  let C (i : ℕ) := if hi : i ∈ Finset.range d then C₀ i hi else 0
  have hC (i : ℕ) (hi : i ∈ Finset.range d) : 0 ≤ C i := by
    simpa only [C, dif_pos hi] using hC₀ i hi
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range d) :
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ n i * ‖(p s).coeff i‖ ≤ C i := by
    simpa only [n, C, dif_pos hi] using hcoeff₀ i hi
  let k := (Finset.range d).sup n
  let M := ∑ i ∈ Finset.range d, C i
  have hM : 0 ≤ M := Finset.sum_nonneg hC
  have hn1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
    have he : ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), ‖s‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    exact (he.filter_mono nhdsWithin_le_nhds).mono (fun _ h => h.le)
  have hscaled : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ k * ‖x s‖ ≤ M + 1 := by
    filter_upwards [hm, hn1, (eventually_all_finset (Finset.range d)).mpr hcoeff]
      with s ⟨hmon, hdeg, hroot⟩ hs1 hsCoeff
    have hbound := hroot.norm_lt_cauchyBound hmon.ne_zero
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range d)
      (Finset.nonempty_range_iff.mpr hd.ne') (fun i => ‖(p s).coeff i‖₊)
    rw [cauchyBound, hdeg, hmon.leadingCoeff, nnnorm_one, div_one, hmax] at hbound
    have hz : ‖x s‖ < ‖(p s).coeff i‖ + 1 := by exact_mod_cast hbound
    have hk : n i ≤ k := Finset.le_sup hi
    have hp : ‖s‖ ^ (k - n i) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs1
    have hq : ‖s‖ ^ k * ‖(p s).coeff i‖ ≤ C i := by
      rw [← Nat.sub_add_cancel hk, pow_add, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hp).trans (hsCoeff i hi)
    calc
      _ ≤ ‖s‖ ^ k * (‖(p s).coeff i‖ + 1) := mul_le_mul_of_nonneg_left hz.le (by positivity)
      _ = ‖s‖ ^ k * ‖(p s).coeff i‖ + ‖s‖ ^ k := by ring
      _ ≤ C i + 1 := add_le_add hq (pow_le_one₀ (norm_nonneg _) hs1)
      _ ≤ M + 1 := by
        exact add_le_add_left (Finset.single_le_sum (fun j hj => hC j hj) hi) 1
  let g : ℂ → ℂ := fun s => s ^ (k + 1) * x s
  have hg₀ : g 0 = 0 := by simp [g]
  have hgB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ ‖s‖ * (M + 1) := by
    filter_upwards [hscaled] with s hs
    simp only [g, norm_mul, norm_pow, pow_succ']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  have hnorm : Tendsto (fun s => ‖g s‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hgB
    have hh : Tendsto (fun s : ℂ => ‖s‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hh : Tendsto (fun s : ℂ => ‖s‖) (𝓝 (0 : ℂ)) (𝓝 ‖(0 : ℂ)‖) :=
        continuous_norm.continuousAt
      simpa using hh.mono_left nhdsWithin_le_nhds
    simpa using hh.mul_const (M + 1)
  have hgCont : ContinuousAt g 0 := by
    rw [← continuousWithinAt_compl_self]
    change Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0))
    rw [hg₀, tendsto_zero_iff_norm_tendsto_zero]
    exact hnorm
  have hgDiff : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g s := by
    filter_upwards [hx] with s hs
    exact (differentiableAt_id.pow _).mul hs
  have hgA := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hgDiff hgCont
  exact ⟨k + 1, by simpa only [sub_zero, smul_eq_mul] using hgA⟩

/-- A continuous lift into the regular root curve is holomorphic in its root
coordinate when its base coordinate is holomorphic. -/
theorem analyticAt_root_of_continuous_lift {H : Polynomial (RatFunc ℂ)}
    {z x : ℂ → ℂ} {s₀ : ℂ} (hz : AnalyticAt ℂ z s₀) (hx : ContinuousAt x s₀)
    (hden : ∀ i, (H.coeff i).denom.eval (z s₀) ≠ 0)
    (hsep : (fiber (z s₀) H).Separable)
    (hroot : ∀ᶠ s in 𝓝 s₀, (fiber (z s) H).eval (x s) = 0) :
    AnalyticAt ℂ x s₀ := by
  obtain ⟨g, _, hg, hge, _⟩ := regular_root_graph hden hsep hroot.self_of_nhds
  have he := (hx.prodMk hz.continuousAt).tendsto.eventually hge
  have heq : x =ᶠ[𝓝 s₀] g ∘ z := by
    filter_upwards [he,hroot] with s hs hr
    exact hs.mp hr
  exact (hg.comp hz).congr heq.symm

private theorem meromorphicAt_eval_poly {z : ℂ → ℂ} (hz : MeromorphicAt z 0)
    (p : Polynomial ℂ) : MeromorphicAt (fun s => p.eval (z s)) 0 := by
  simp only [eval_eq_sum_range]
  apply MeromorphicAt.fun_sum
  intro i _
  exact (MeromorphicAt.const _ _).mul (hz.pow i)

/-- The meromorphic extension theorem applied to a lifted branch of the
rational-coefficient factor. It also applies when the base has a pole,
as in the coordinate over infinity. -/
theorem meromorphicAt_of_rational_fiber_root {H : Polynomial (RatFunc ℂ)}
    {z x : ℂ → ℂ} (hdegree : 0 < H.natDegree) (hz : MeromorphicAt z 0)
    (hm : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (fiber (z s) H).Monic ∧
      (fiber (z s) H).natDegree = H.natDegree ∧ (fiber (z s) H).IsRoot (x s))
    (hx : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ x s) : MeromorphicAt x 0 := by
  apply meromorphicAt_of_monic_root hdegree (fun s => fiber (z s) H) x _ hm hx
  intro i _
  simp only [coeff_fiber, RatFunc.eval, eval₂_id]
  exact (meromorphicAt_eval_poly hz _).div (meromorphicAt_eval_poly hz _)

end HITW.RegularAlgebraicCover
