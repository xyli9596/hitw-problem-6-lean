import Verified.AlgebraicRootExtension
import Verified.PuncturedDiskLift

/-! Apply punctured-disk lifting and meromorphic extension to an algebraic fiber. -/

open Filter Topology Metric Set Polynomial
open scoped BigOperators

namespace HITW.RegularAlgebraicCover

open HITW.Section3

/-- The coordinates of an open puncture chart in the regular root cover
extend meromorphically if its given base coordinate does. -/
theorem meromorphic_root_coordinates (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hdeg : 0 < H.natDegree) (S : Finset ℂ)
    (G : C(puncturedUnitDisc, rootSpace H S)) (hG : IsOpenEmbedding G)
    (z : ℂ → ℂ) (hz : ∀ s : puncturedUnitDisc, (G s).val.2 = z s)
    (hzA : ∀ s ∈ puncturedUnitDisc, AnalyticAt ℂ z s) (hzM : MeromorphicAt z 0)
    (hreg : ∀ s ∈ puncturedUnitDisc, (∀ i, (H.coeff i).denom.eval (z s) ≠ 0) ∧
      (fiber (z s) H).Monic ∧ (fiber (z s) H).natDegree = H.natDegree ∧
      (fiber (z s) H).Separable ∧ fiber (z s) H ∣ P.map (evalRingHom (z s))) :
    ∃ x : ℂ → ℂ, MeromorphicAt x 0 ∧
      (∀ s : puncturedUnitDisc, (G s).val.1 = x s) ∧
      (∀ s ∈ puncturedUnitDisc, AnalyticAt ℂ x s) ∧
      (∀ s ∈ puncturedUnitDisc, P.eval₂ (evalRingHom (z s)) (x s) = 0) ∧
      Set.InjOn (fun s : ℂ => (z s, x s)) puncturedUnitDisc := by
  classical
  let x (s : ℂ) := if hs : s ∈ puncturedUnitDisc then (G ⟨s,hs⟩).val.1 else 0
  have hval (s : ℂ) (hs : s ∈ puncturedUnitDisc) : (G ⟨s,hs⟩).val = (x s, z s) :=
    Prod.ext (by simp [x, hs]) (hz ⟨s,hs⟩)
  have hroot (s : ℂ) (hs : s ∈ puncturedUnitDisc) : (fiber (z s) H).eval (x s) = 0 := by
    have hh := (G ⟨s,hs⟩).property.2
    rw [hval s hs] at hh
    exact hh
  have hopen : IsOpen puncturedUnitDisc := isOpen_ball.sdiff isClosed_singleton
  have hxC : ContinuousOn x puncturedUnitDisc := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : puncturedUnitDisc.domRestrict x = fun s : puncturedUnitDisc => (G s).val.1 := by
      funext s
      simp [x, s.2]
    rw [eq]
    exact continuous_fst.comp (continuous_subtype_val.comp G.continuous)
  have hxa (s : ℂ) (hs : s ∈ puncturedUnitDisc) : AnalyticAt ℂ x s := by
    have hdata := hreg s hs
    exact analyticAt_root_of_continuous_lift (hzA s hs)
      ((hxC s hs).continuousAt (hopen.mem_nhds hs)) hdata.1 hdata.2.2.2.1
      (Filter.mem_of_superset (hopen.mem_nhds hs) (fun y hy => hroot y hy))
  have hnear : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedUnitDisc :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin
  have hxm : MeromorphicAt x 0 :=
    meromorphicAt_of_rational_fiber_root hdeg hzM
      (hnear.mono fun s hs => let hd := hreg s hs
        ⟨hd.2.1, hd.2.2.1, hroot s hs⟩)
      (hnear.mono fun s hs => (hxa s hs).differentiableAt)
  refine ⟨x, hxm, fun s => congrArg Prod.fst (hval s s.2), hxa, ?_, ?_⟩
  · intro s hs
    have hdiv := (hreg s hs).2.2.2.2
    have heq := eval_eq_zero_of_dvd_of_eval_eq_zero hdiv (hroot s hs)
    simpa only [eval_map] using heq
  · intro s hs t ht hp'
    have heq : (G ⟨s,hs⟩).val = (G ⟨t,ht⟩).val := by
      rw [hval s hs, hval t ht]
      exact Prod.ext (congrArg Prod.snd hp') (congrArg Prod.fst hp')
    exact congrArg Subtype.val (hG.injective (Subtype.ext heq))

/-- A normalized finite puncture chart for an irreducible algebraic factor.
The disk in the base is translated and scaled by `a + c t`. -/
theorem exists_finite_mero_chart (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hdeg : 0 < H.natDegree)
    (S : Finset ℂ)
    (hcover : ∀ z ∉ S, IsEvenlyCovered (fun p : rootSpace H S => p.val.2) z (Fin H.natDegree))
    (a c : ℂ) (hc : c ≠ 0)
    (hdisk : ∀ t ∈ puncturedUnitDisc, a + c*t ∉ S ∧
      (∀ i, (H.coeff i).denom.eval (a+c*t) ≠ 0) ∧ (fiber (a+c*t) H).Monic ∧
      (fiber (a+c*t) H).natDegree = H.natDegree ∧ (fiber (a+c*t) H).Separable ∧
      fiber (a+c*t) H ∣ P.map (evalRingHom (a+c*t)))
    (e : rootSpace H S) (he : e.val.2 = a + c * Complex.exp (-1)) :
    ∃ (N : ℕ) (x : ℂ → ℂ), 0 < N ∧ MeromorphicAt x 0 ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), P.eval₂ (evalRingHom (a + c*s^N)) (x s) = 0) ∧
      Set.InjOn (fun s : ℂ => (a + c*s^N, x s)) puncturedUnitDisc := by
  classical
  let h : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft a)
  have hform (t : ℂ) : h t = a + c * t := by simp [h]
  let π : rootSpace H S → ℂ := fun p => h.symm p.val.2
  have hπ (t : ℂ) (ht : t ∈ puncturedUnitDisc) : IsEvenlyCovered π t (Fin H.natDegree) := by
    have hs := hcover _ (hdisk t ht).1
    change IsEvenlyCovered (fun p : rootSpace H S => p.val.2) (h t) (Fin H.natDegree) at hs
    simpa only [Homeomorph.symm_apply_apply, Function.comp_def] using
      hs.homeomorph_comp h.symm
  have hcov : IsCoveringMapOn π puncturedUnitDisc :=
    fun t ht => (hπ t ht).to_isEvenlyCovered_preimage
  have htt : Complex.exp (-1) ∈ puncturedUnitDisc := by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simp
  let : Finite {p : rootSpace H S // π p = Complex.exp (-1)} :=
    Finite.of_injective (fun p : {p : rootSpace H S // π p = Complex.exp (-1)} =>
      (hπ _ htt).fiberHomeomorph.symm p) (hπ _ htt).fiberHomeomorph.symm.injective
  have he' : π e = Complex.exp (-1) := by
    change h.symm e.val.2 = _
    rw [show e.val.2 = h (Complex.exp (-1)) from he, Homeomorph.symm_apply_apply]
  obtain ⟨N, hN, _, _, G, _, hG, hp⟩ := exists_primitive_punctured_disk_chart hcov e he'
  let z (s : ℂ) := a + c*s^N
  have hpow (s : ℂ) (hs : s ∈ puncturedUnitDisc) : s^N ∈ puncturedUnitDisc := by
    refine ⟨?_, pow_ne_zero _ hs.2⟩
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs.1) hN.ne'
  have hz (s : puncturedUnitDisc) : (G s).val.2 = z s := calc
    (G s).val.2 = h (π (G s)) := (h.apply_symm_apply _).symm
    _ = h ((s : ℂ)^N) := congrArg h (hp s)
    _ = z s := hform _
  have hza (s : ℂ) : AnalyticAt ℂ z s := analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow _))
  have hreg (s : ℂ) (hs : s ∈ puncturedUnitDisc) := (hdisk _ (hpow s hs)).2
  obtain ⟨x, hxm, _, _, hxP, hI⟩ := meromorphic_root_coordinates P H hdeg S G hG z hz
    (fun s _ => hza s) (hza 0).meromorphicAt hreg
  have hnear : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedUnitDisc :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin
  exact ⟨N, x, hN, hxm, hnear.mono (fun s hs => hxP s hs), hI⟩

/-- For the actual selected algebraic factor, a sufficiently small disk
around any finite base value has a meromorphic chart through every sheet
above its chosen regular base point. -/
theorem exists_finite_mero_charts_of_factor (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hH : H.Monic) (hi : Irreducible H)
    (hH₀ : H.coeff 0 ≠ 0) (hP : H ∣ overRationalFunction P) :
    ∃ S : Finset ℂ, ∀ a : ℂ, ∃ ρ : ℝ, 0 < ρ ∧
      (∃ e : rootSpace H S, e.val.2 = a + (ρ : ℂ) * Complex.exp (-1)) ∧
      ∀ e : rootSpace H S, e.val.2 = a + (ρ : ℂ) * Complex.exp (-1) →
        ∃ (N : ℕ) (x : ℂ → ℂ), 0 < N ∧ MeromorphicAt x 0 ∧
          (∀ᶠ s in 𝓝[≠] (0 : ℂ), P.eval₂ (evalRingHom (a + (ρ : ℂ)*s^N)) (x s) = 0) ∧
          Set.InjOn (fun s : ℂ => (a + (ρ : ℂ)*s^N, x s)) puncturedUnitDisc := by
  classical
  obtain ⟨S, _, hcov, hT⟩ := exists_regular_root_cover P H hH hi hH₀ hP
  have hdegree : 0 < H.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  refine ⟨S, ?_⟩
  intro a
  let E := S.erase a
  have hna : a ∈ (↑E : Set ℂ)ᶜ := by simp [E]
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (E.finite_toSet.isClosed.isOpen_compl.mem_nhds hna)
  let c : ℂ := (ρ : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hd (t : ℂ) (ht : t ∈ puncturedUnitDisc) : a + c*t ∉ S := by
    have hb : a + c*t ∈ ball a ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
      have hnc : ‖c‖ = ρ := by simp [c, abs_of_pos hρ]
      rw [hnc]
      exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.mp ht.1)
    have hne : a + c*t ≠ a := by simpa using mul_ne_zero hc ht.2
    intro he
    exact hball hb (Finset.mem_erase.mpr ⟨hne,he⟩)
  have hbase : Complex.exp (-1) ∈ puncturedUnitDisc := by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simp
  have e := (hcov _ (hd _ hbase)).fiberHomeomorph ⟨0,hdegree⟩
  refine ⟨ρ, hρ, ⟨e.val, e.property⟩, ?_⟩
  intro b hb
  exact exists_finite_mero_chart P H hdegree S hcov a c hc (fun t ht =>
    let ⟨hden, hm, hn, hs, _, hdvd⟩ := hT _ (hd t ht)
    ⟨hd t ht, hden, hm, hn, hs, hdvd⟩) b hb

end HITW.RegularAlgebraicCover
