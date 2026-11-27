import Verified.FiniteAlgebraicPuncture

/-! The chart partition of the regular root cover at a finite base point. -/

open Filter Topology Metric Set Polynomial
open HITW.Section3

namespace HITW.RegularAlgebraicCover

/-- A small punctured disk around a finite base point lifts to disjoint
punctured charts whose root coordinates extend meromorphically. -/
theorem exists_finite_chart_partition (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hdeg : 0 < H.natDegree) (S T : Finset ℂ)
    (hcover : ∀ z ∉ S, IsEvenlyCovered (fun p : rootSpace H S => p.val.2) z (Fin H.natDegree))
    (hreg : ∀ z ∉ T, (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
      (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
      fiber z H ∣ P.map (evalRingHom z))
    (a : ℂ) (R : ℝ) (hR : 0 < R) (havoid : ∀ z ∈ ball a R \ {a}, z ∉ S ∪ T) :
    ∃ ι : Type, Finite ι ∧ Nonempty ι ∧
      ∃ (N : ι → ℕ) (G : ι → C(puncturedUnitDisc, rootSpace H S))
        (x : ι → ℂ → ℂ),
        (∀ i, 0 < N i ∧ IsOpenEmbedding (G i) ∧ MeromorphicAt (x i) 0 ∧
          ∀ s : puncturedUnitDisc,
            (G i s).val = (x i s, a + (R : ℂ) * (s : ℂ)^(N i)) ∧
            AnalyticAt ℂ (x i) s ∧
            P.eval₂ (evalRingHom (a + (R : ℂ) * (s : ℂ)^(N i))) (x i s) = 0) ∧
        Pairwise (fun i j => Disjoint (range (G i)) (range (G j))) ∧
        (⋃ i : ι, range (G i)) = {e : rootSpace H S | e.val.2 ∈ ball a R \ {a}} := by
  classical
  let c : ℂ := (R : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let h : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addLeft a)
  have hform (t : ℂ) : h t = a + c * t := by simp [h]
  have hnorm : ‖c‖ = R := by simp [c, abs_of_pos hR]
  have hmem (t : ℂ) : h t ∈ ball a R \ {a} ↔ t ∈ puncturedUnitDisc := by
    simp only [hform, puncturedUnitDisc, Set.mem_sdiff, mem_ball, dist_eq_norm, sub_zero,
      add_sub_cancel_left, norm_mul, hnorm, mem_singleton_iff, add_eq_left,
      mul_eq_zero, hc, false_or, mul_lt_iff_lt_one_right hR]
  let π : rootSpace H S → ℂ := fun e => h.symm e.val.2
  have hp (t : ℂ) (ht : t ∈ puncturedUnitDisc) : IsEvenlyCovered π t (Fin H.natDegree) := by
    have hs := hcover (h t) (fun hs => havoid _ ((hmem t).2 ht) (Finset.mem_union_left _ hs))
    simpa only [Homeomorph.symm_apply_apply, Function.comp_def] using
      hs.homeomorph_comp h.symm
  have hcov : IsCoveringMapOn π puncturedUnitDisc :=
    fun t ht => (hp t ht).to_isEvenlyCovered_preimage
  have hbase : Complex.exp (-1) ∈ puncturedUnitDisc := by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simp
  let : Finite {e : rootSpace H S // π e = Complex.exp (-1)} :=
    Finite.of_injective _ (hp _ hbase).fiberHomeomorph.symm.injective
  obtain ⟨ι, hι, N, G, hN, hG, hπ, hdisj, hunion⟩ :=
    exists_finite_primitive_punctured_disk_charts hcov
  let z (i : ι) (s : ℂ) := a + c * s^(N i)
  have hcoordinates (i : ι) (s : puncturedUnitDisc) : (G i s).val.2 = z i s := calc
    (G i s).val.2 = h (π (G i s)) := (h.apply_symm_apply _).symm
    _ = h ((s : ℂ)^(N i)) := congrArg h (hπ i s)
    _ = z i s := hform _
  have hpow (i : ι) (s : ℂ) (hs : s ∈ puncturedUnitDisc) : s^(N i) ∈ puncturedUnitDisc := by
    refine ⟨?_, pow_ne_zero _ hs.2⟩
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs.1) (hN i).ne'
  have hza (i : ι) (s : ℂ) : AnalyticAt ℂ (z i) s :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow _))
  have hx (i : ι) := meromorphic_root_coordinates P H hdeg S (G i) (hG i)
    (z i) (hcoordinates i) (fun s _ => hza i s) (hza i 0).meromorphicAt
    (fun s hs => hreg _ (fun ht => havoid _ ((hmem _).2 (hpow i s hs))
      (Finset.mem_union_right _ ht)))
  choose x hxM hxf hxA hxP hxI using hx
  have hnonempty : Nonempty ι := by
    let e := (hp _ hbase).fiberHomeomorph (⟨0, hdeg⟩ : Fin H.natDegree)
    have he : e.val ∈ ⋃ i, range (G i) := by
      rw [hunion]
      change π e.val ∈ puncturedUnitDisc
      rw [e.property]
      exact hbase
    obtain ⟨i, _⟩ := mem_iUnion.mp he
    exact ⟨i⟩
  refine ⟨ι, hι, hnonempty, N, G, x, ?_, hdisj, ?_⟩
  · intro i
    exact ⟨hN i, hG i, hxM i, fun s =>
      ⟨Prod.ext (hxf i s) (hcoordinates i s), hxA i s s.2, hxP i s s.2⟩⟩
  · rw [hunion]
    ext e
    change π e ∈ puncturedUnitDisc ↔ e.val.2 ∈ ball a R \ {a}
    rw [← hmem (π e), show h (π e) = e.val.2 from h.apply_symm_apply _]

end HITW.RegularAlgebraicCover
