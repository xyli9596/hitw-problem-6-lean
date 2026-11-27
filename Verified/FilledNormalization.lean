import Verified.CompactNormalization
import Verified.AlgebraicEndSeparation
import Verified.AlgebraicFilledCompact
import Verified.FilledChartFilters
import Verified.NormalizedRegularCharts

/-! Compact normalization of the algebraic factor in Section 3. -/

open Filter Polynomial Set Topology Metric TauCeti
open HITW.Section3 HITW.ReciprocalDifferential HITW.FilledChartFilters

namespace HITW.RegularAlgebraicCover

/-- Fill the finite and infinite ends of the regular algebraic root space.
The analytic chart data refer to that same filling and share one regular
reciprocal differential. -/
theorem compactNormalizedCharts_of_algebraic_ends
    {P : Polynomial (Polynomial ℂ)} {H : Polynomial (RatFunc ℂ)} {S : Finset ℂ}
    {Q : Polynomial ℂ} (d : AlgebraicEnds P H S) (reg : RegularRatioCharts P H S Q)
    (hcover : ∀ z ∉ S,
      IsEvenlyCovered (fun p : rootSpace H S => p.val.2) z (Fin H.natDegree)) :
    Nonempty (CompactNormalizedCharts P Q) := by
  classical
  let φ := d.punctureChart
  let X := PunctureFilling φ
  let j : rootSpace H S → X := PunctureFilling.incl φ
  let c : d.Index → X := PunctureFilling.center φ
  have hj : IsOpenEmbedding j :=
    PunctureFilling.isOpenEmbedding_incl (fun i => (d.embedding i).continuous)
  have hlocal : LocallyConnectedSpace X := by
    let := reg.locallyConnected
    exact locallyConnectedSpace_of_filling (fun i => d.embedding i)
  let param : X → ℂ → X := PunctureFilling.extend
    (fun p => j ∘ reg.param p) (centerParam φ)
  let z : X → ℂ → ℂ := PunctureFilling.extend reg.z d.z
  let x : X → ℂ → ℂ := PunctureFilling.extend reg.x d.x
  let r : X → ℂ := PunctureFilling.extend reg.r (fun _ => 0)
  have hjmap (u : rootSpace H S) : map j (𝓝[≠] u) = 𝓝[≠] j u := by
    have hs : j ⁻¹' {j u}ᶜ = {u}ᶜ := by
      ext v
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, hj.injective.eq_iff]
    rw [← hs]
    exact hj.map_nhdsWithin_preimage_eq _ _
  have hdisc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedUnitDisc :=
    inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin
  have hroot (i : d.Index) :=
    punctured_root_chart_properties (d.G i) (d.embedding i) (d.z i) (d.x i)
      (d.x_meromorphic i) (d.coordinates i) (d.x_ne_zero i)
  refine ⟨{
    Surface := X
    topology := inferInstance
    compact := d.compactSpace_filling hcover
    hausdorff := d.t2Space_filling
    locallyConnected := hlocal
    param := param
    param_zero := ?_
    map_nhds := ?_
    map_punctured_nhds := ?_
    z := z
    x := x
    z_meromorphic := ?_
    x_meromorphic := ?_
    x_not_zero_germ := ?_
    over_infinity := ?_
    equation := ?_
    injective := ?_
    regular := range j
    dense_regular := dense_regular_locus
    regular_ratio := r
    continuous_ratio := ?_
    identifies_ratio := ?_ }⟩
  · intro p
    induction p using PunctureFilling.induction with
    | incl u =>
      change j (reg.param u 0) = j u
      rw [reg.param_zero]
    | center i => exact centerParam_zero i
  · intro p
    induction p using PunctureFilling.induction with
    | incl u =>
      change map (j ∘ reg.param u) (𝓝 (0 : ℂ)) = 𝓝 (j u)
      rw [← map_map, reg.map_nhds, hj.map_nhds_eq]
    | center i => exact centerParam_map_nhds (fun k => d.embedding k) i
  · intro p
    induction p using PunctureFilling.induction with
    | incl u =>
      change map (j ∘ reg.param u) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] j u
      rw [← map_map, reg.map_punctured, hjmap]
    | center i => exact centerParam_map_punctured_nhds (fun k => d.embedding k) i
  · intro p
    induction p using PunctureFilling.induction with
    | incl u => exact (reg.analytic_z u).meromorphicAt
    | center i => exact (d.base_germ i).1
  · intro p
    induction p using PunctureFilling.induction with
    | incl u => exact (reg.analytic_x u).meromorphicAt
    | center i => exact d.x_meromorphic i
  · intro p
    induction p using PunctureFilling.induction with
    | incl u =>
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (reg.analytic_x u).meromorphicAt).2
        (((reg.analytic_x u).continuousAt.eventually_ne (reg.x_nonzero u)).filter_mono
          nhdsWithin_le_nhds)
    | center i => exact (hroot i).1
  · obtain ⟨i, hi⟩ := d.over_infinity
    have hn : (0 : ℤ) < d.N i := by exact_mod_cast d.positive i
    exact ⟨c i, -(d.N i : ℤ), neg_neg_of_pos hn, (d.base_germ i).2.2 hi⟩
  · intro p
    induction p using PunctureFilling.induction with
    | incl u => exact (reg.equation u).filter_mono nhdsWithin_le_nhds
    | center i => exact hdisc.mono fun s hs => d.equation i ⟨s,hs⟩
  · intro p
    induction p using PunctureFilling.induction with
    | incl u => exact ⟨univ, univ_mem, (reg.injective u).injOn⟩
    | center i => exact ⟨ball 0 1, ball_mem_nhds _ zero_lt_one, (hroot i).2⟩
  · intro hnone
    have hc := reg.continuous_of_no_finite_zero (fun u => hnone (j u))
    rw [continuousOn_iff_continuous_domRestrict]
    have hd := hc.comp hj.isEmbedding.toHomeomorph.symm.continuous
    apply hd.congr
    rintro ⟨p, ⟨u, rfl⟩⟩
    change reg.r (hj.isEmbedding.toHomeomorph.symm (hj.isEmbedding.toHomeomorph u)) = reg.r u
    rw [Homeomorph.symm_apply_apply]
  · intro p
    induction p using PunctureFilling.induction with
    | incl u =>
      filter_upwards [(reg.identifies_ratio u).filter_mono nhdsWithin_le_nhds] with s hs
      exact ⟨mem_range_self (reg.param u s), hs⟩
    | center i =>
      filter_upwards [hdisc] with s hs
      have hparam : param (c i) s = j (d.G i ⟨s,hs⟩) :=
        centerParam_apply_incl i ⟨s,hs⟩
      refine ⟨hparam ▸ mem_range_self (d.G i ⟨s,hs⟩), ?_⟩
      rw [hparam]
      exact ratio_on_punctured_root_chart Q reg.r reg.ratio_of_local_coordinates
        (d.G i) (d.z i) (d.x i) (d.coordinates i) (d.base_germ i).2.1
        (d.x_analytic i) ⟨s,hs⟩

/-- The compact normalization needed for the branching lemma, constructed
from the selected irreducible factor. -/
theorem exists_compact_normalized_charts
    (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ) (H : Polynomial (RatFunc ℂ))
    (hH : H.Monic) (hi : Irreducible H) (hP : H ∣ overRationalFunction P)
    (hH₀ : H.coeff 0 ≠ 0) : Nonempty (CompactNormalizedCharts P Q) := by
  obtain ⟨S, ⟨d⟩, hcover, hreg⟩ := exists_algebraic_ends P H hH hi hH₀ hP
  obtain ⟨reg⟩ := exists_regular_ratio_charts P H S Q
    (fun w hw => ⟨(hreg w hw).1, (hreg w hw).2.2.2⟩)
  exact compactNormalizedCharts_of_algebraic_ends d reg hcover

end HITW.RegularAlgebraicCover

namespace HITW.Section3

/-- The exponent-difference clause of Theorem 1.1. -/
theorem exponent_difference_bound
    (f A B : ℂ → ℂ) {m : ℕ} (Pf Qf : Fin m → Polynomial ℂ)
    (hA : ExponentialPolynomial A) (hB : ExponentialPolynomial B)
    (hnf : normalized Pf Qf) (hf : f = expSum Pf Qf) (hne : f ≠ 0)
    (heq : SolvesSecondOrder f A B) : ∀ i j, (Qf i - Qf j).natDegree ≤ 1 :=
  exponent_difference_bound_of_compact_normalization
    (fun P Q H hm hi hd h0 _ =>
      RegularAlgebraicCover.exists_compact_normalized_charts P Q H hm hi hd h0)
    f A B Pf Qf hA hB hnf hf hne heq

end HITW.Section3
