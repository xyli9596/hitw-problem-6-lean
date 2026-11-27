import Verified.FiniteAlgebraicPuncture
import Mathlib.Analysis.Meromorphic.Order

/-! The finite chart partition at infinity of the regular root cover. -/

open Filter Topology Metric Set Polynomial
open HITW.Section3

namespace HITW.RegularAlgebraicCover

private lemma power_mem_puncturedUnitDisc {t : ℂ} (ht : t ∈ puncturedUnitDisc)
    {n : ℕ} (hn : 0 < n) : t^n ∈ puncturedUnitDisc := by
  refine ⟨?_, pow_ne_zero _ ht.2⟩
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp ht.1) hn.ne'

theorem reciprocal_power_order (c : ℂ) (hc : c ≠ 0) (n : ℕ) :
    meromorphicOrderAt (fun t : ℂ => c / t^n) 0 = ((-(n : ℤ)) : WithTop ℤ) := by
  classical
  have h : MeromorphicAt (fun t : ℂ => t^n) 0 := (analyticAt_id.pow n).meromorphicAt
  have hh : meromorphicOrderAt (fun t : ℂ => t^n) 0 = ((n : ℤ) : WithTop ℤ) := by
    have he := meromorphicOrderAt_pow_id_sub_const (𝕜 := ℂ) (n := n) (x := 0)
    simpa [Pi.pow_def] using he
  change meromorphicOrderAt ((fun _ : ℂ => c) / (fun t : ℂ => t^n)) 0 = _
  rw [meromorphicOrderAt_div (MeromorphicAt.const c 0) h, hh,
    meromorphicOrderAt_const 0 c, if_neg hc]
  simp

/-- Above a sufficiently large circle, the regular cover has a finite
partition into punctured charts with a pole in the base coordinate. -/
theorem exists_infinity_chart_partition (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hdeg : 0 < H.natDegree) (S T : Finset ℂ)
    (hcover : ∀ z ∉ S, IsEvenlyCovered (fun p : rootSpace H S => p.val.2) z (Fin H.natDegree))
    (hreg : ∀ z ∉ T, (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
      (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
      fiber z H ∣ P.map (evalRingHom z)) :
    ∃ (R : ℝ) (ι : Type), 0 < R ∧ (∀ z ∈ S ∪ T, ‖z‖ < R) ∧
      Finite ι ∧ Nonempty ι ∧
      ∃ (N : ι → ℕ) (G : ι → C(puncturedUnitDisc, rootSpace H S))
        (x : ι → ℂ → ℂ),
        (∀ i, 0 < N i ∧ IsOpenEmbedding (G i) ∧ MeromorphicAt (x i) 0 ∧
          meromorphicOrderAt (fun s : ℂ => (R : ℂ) / s^(N i)) 0 =
            ((-(N i : ℤ)) : WithTop ℤ) ∧
          ∀ s : puncturedUnitDisc,
            (G i s).val = (x i s, (R : ℂ) / (s : ℂ)^(N i)) ∧
            AnalyticAt ℂ (x i) s ∧
            P.eval₂ (evalRingHom ((R : ℂ) / (s : ℂ)^(N i))) (x i s) = 0) ∧
        Pairwise (fun i j => Disjoint (range (G i)) (range (G j))) ∧
        (⋃ i : ι, range (G i)) = {e : rootSpace H S | R < ‖e.val.2‖} := by
  classical
  obtain ⟨M, hM⟩ := (S ∪ T).finite_toSet.isBounded.exists_norm_le
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hMR : M < R := (le_max_left M 0).trans_lt (lt_add_one _)
  let c : ℂ := (R : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hlarge {z : ℂ} (hz : R < ‖z‖) : z ∉ S ∪ T :=
    fun hm => (hM z hm).not_gt (hMR.trans hz)
  let base : Set ℂ := {0}ᶜ
  let f : rootSpace H S → ℂ := fun p => p.val.2
  let E := f ⁻¹' base
  have hE : IsOpen E := isClosed_singleton.isOpen_compl.preimage
    (continuous_snd.comp continuous_subtype_val)
  let F : E → base := base.restrictPreimage f
  let inv : base ≃ₜ base := Homeomorph.inv₀ ℂ
  let π : E → ℂ := fun e => c * (f e.val)⁻¹
  have hp (t : ℂ) (ht : t ∈ puncturedUnitDisc) : IsEvenlyCovered π t (Fin H.natDegree) := by
    let a : ℂ := c / t
    have ha : a ≠ 0 := div_ne_zero hc ht.2
    have ha' : ‖a‖ = R / ‖t‖ := by
      simp [a, c, abs_of_pos hR]
    have halt : R < ‖a‖ := by
      rw [ha', lt_div_iff₀ (norm_pos_iff.mpr ht.2)]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp ht.1)
    have hS : a ∉ S := fun h => hlarge halt (Finset.mem_union_left _ h)
    have h1 : IsEvenlyCovered (inv ∘ F) (inv ⟨a,ha⟩) (Fin H.natDegree) :=
      ((hcover a hS).restrictPreimage base ha).homeomorph_comp inv
    have h2 := (h1.subtypeVal_comp base isClosed_singleton.isOpen_compl).homeomorph_comp
      (Homeomorph.mulLeft₀ c hc)
    have he : c * a⁻¹ = t := by dsimp [a]; field_simp
    change IsEvenlyCovered π (c * a⁻¹) (Fin H.natDegree) at h2
    rwa [he] at h2
  have hcov : IsCoveringMapOn π puncturedUnitDisc :=
    fun t ht => (hp t ht).to_isEvenlyCovered_preimage
  have hbase : Complex.exp (-1) ∈ puncturedUnitDisc := by
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
    simp
  let : Finite {e : E // π e = Complex.exp (-1)} :=
    Finite.of_injective _ (hp _ hbase).fiberHomeomorph.symm.injective
  obtain ⟨ι, hι, N, U, hN, hU, hπ, hdisj, hunion⟩ :=
    exists_finite_primitive_punctured_disk_charts hcov
  let J : E → rootSpace H S := Subtype.val
  have hJ : IsOpenEmbedding J := hE.isOpenEmbedding_subtypeVal
  let G (i : ι) : C(puncturedUnitDisc, rootSpace H S) :=
    ⟨J ∘ U i, continuous_subtype_val.comp (U i).continuous⟩
  have hG (i : ι) : IsOpenEmbedding (G i) := hJ.comp (hU i)
  have hcoords (i : ι) (s : puncturedUnitDisc) :
      (G i s).val.2 = c / (s : ℂ)^(N i) := by
    have he := hπ i s
    change c * ((G i s).val.2)⁻¹ = _ at he
    have hne : (G i s).val.2 ≠ 0 := (U i s).property
    apply (eq_div_iff (pow_ne_zero _ (show (s : ℂ) ≠ 0 from s.2.2))).2
    rw [← he]
    field_simp
  have hlarge' (t : ℂ) (ht : t ∈ puncturedUnitDisc) : R < ‖c / t‖ := by
    rw [norm_div, show ‖c‖ = R by simp [c, abs_of_pos hR],
      lt_div_iff₀ (norm_pos_iff.mpr ht.2)]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp ht.1)
  have hx (i : ι) := meromorphic_root_coordinates P H hdeg S (G i) (hG i)
    (fun s => c / s^N i) (hcoords i)
    (fun s hs => analyticAt_const.div (analyticAt_id.pow _) (pow_ne_zero _ hs.2))
    ((MeromorphicAt.const c 0).div (analyticAt_id.pow _).meromorphicAt)
    (fun s hs => hreg _ fun ht => hlarge (hlarge' _ (power_mem_puncturedUnitDisc hs (hN i)))
      (Finset.mem_union_right _ ht))
  choose x hxM hxf hxA hxP hxI using hx
  have hpre (e : E) : π e ∈ puncturedUnitDisc ↔ R < ‖(J e).val.2‖ := by
    have he : (J e).val.2 ≠ 0 := e.property
    have hπne : π e ≠ 0 := mul_ne_zero hc (inv_ne_zero he)
    have hnorm : ‖π e‖ = R / ‖(J e).val.2‖ := by
      simp [π, f, J, c, norm_inv, div_eq_mul_inv, abs_of_pos hR]
    simp only [puncturedUnitDisc, Set.mem_sdiff, Set.mem_singleton_iff, hπne,
      not_false_eq_true, and_true, mem_ball_zero_iff, hnorm, div_lt_iff₀ (norm_pos_iff.mpr he),
      one_mul]
  have hnonempty : Nonempty ι := by
    let y := (hp _ hbase).fiberHomeomorph (⟨0, hdeg⟩ : Fin H.natDegree)
    have hy : y.val ∈ ⋃ i, range (U i) := by
      rw [hunion]
      show π y.val ∈ puncturedUnitDisc
      rw [y.property]
      exact hbase
    obtain ⟨i, _⟩ := mem_iUnion.mp hy
    exact ⟨i⟩
  refine ⟨R, ι, hR, fun z hz => (hM z hz).trans_lt hMR, hι, hnonempty, N, G, x, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hN i, hG i, hxM i, reciprocal_power_order c hc _, fun s =>
      ⟨Prod.ext (hxf i s) (hcoords i s), hxA i s s.2, hxP i s s.2⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact (Set.disjoint_left.mp (hdisj hij)) ⟨s, rfl⟩ ⟨t, hJ.injective ht⟩
  · ext e
    constructor
    · intro he
      obtain ⟨i, s, rfl⟩ := mem_iUnion.mp he
      apply (hpre (U i s)).1
      rw [hπ]
      exact power_mem_puncturedUnitDisc s.2 (hN i)
    · intro he
      have hnz : e.val.2 ≠ 0 := by
        intro h
        change R < ‖e.val.2‖ at he
        simp only [h, norm_zero] at he
        exact hR.not_gt he
      let d : E := ⟨e,hnz⟩
      have hd : d ∈ ⋃ i, range (U i) := by
        rw [hunion]
        exact (hpre d).2 he
      obtain ⟨i, s, hs⟩ := mem_iUnion.mp hd
      exact mem_iUnion.mpr ⟨i, s, congrArg J hs⟩

end HITW.RegularAlgebraicCover
