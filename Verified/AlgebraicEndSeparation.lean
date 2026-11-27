import Verified.AlgebraicEnds
import Verified.NormalizedEndCharts
import Verified.TauCeti.PunctureFilling

/-! The end filters of the regular algebraic root cover are separated. -/

open Filter Polynomial Set Topology Metric
open HITW.Section3

namespace HITW.RegularAlgebraicCover

theorem AlgebraicEnds.base_germ {P : Polynomial (Polynomial ℂ)}
    {H : Polynomial (RatFunc ℂ)} {S : Finset ℂ} (d : AlgebraicEnds P H S) (i : d.Index) :
    MeromorphicAt (d.z i) 0 ∧
      (∀ s : puncturedUnitDisc, AnalyticAt ℂ (d.z i) s ∧ deriv (d.z i) s ≠ 0) ∧
      (d.center i = none →
        meromorphicOrderAt (d.z i) 0 = ((-(d.N i : ℤ)) : WithTop ℤ)) := by
  cases hi : d.center i with
  | none =>
    have he : d.z i = fun s : ℂ => (d.outerRadius : ℂ) / s^(d.N i) := by
      funext s
      simp only [d.formula i s, hi]
    rw [he]
    obtain ⟨hm, ho, ha⟩ := reciprocal_power_chart _ (Complex.ofReal_ne_zero.mpr
      d.outerRadius_pos.ne') (d.positive i)
    exact ⟨hm, ha, fun _ => ho⟩
  | some a =>
    have he : d.z i = fun s : ℂ => (a : ℂ) + (d.radius a : ℂ) * s^(d.N i) := by
      funext s
      simp only [d.formula i s, hi]
    rw [he]
    obtain ⟨hm, ha⟩ := finite_power_chart (a : ℂ) _ (Complex.ofReal_ne_zero.mpr
      (d.radius_pos a).ne') (d.positive i)
    exact ⟨hm, ha, by simp⟩

/-- Filling the ends of the actual root cover gives a Hausdorff space. Each
end projects to its missing finite value or escapes to infinity. Different
ends have disjoint punctured chart images. -/
theorem AlgebraicEnds.t2Space_filling {P : Polynomial (Polynomial ℂ)}
    {H : Polynomial (RatFunc ℂ)} {S : Finset ℂ} (d : AlgebraicEnds P H S) :
    T2Space (TauCeti.PunctureFilling d.punctureChart) := by
  let L : Filter puncturedUnitDisc :=
    comap (Subtype.val : puncturedUnitDisc → ℂ) (𝓝 (0 : ℂ))
  let π : rootSpace H S → ℂ := fun p => p.val.2
  have hπ : Continuous π := continuous_snd.comp continuous_subtype_val
  have hval : Tendsto (Subtype.val : puncturedUnitDisc → ℂ) L (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun s => s.property.2⟩
    exact tendsto_iff_comap.mpr le_rfl
  have hcoords (i : d.Index) : π ∘ d.G i = d.z i ∘ Subtype.val := by
    funext s
    exact congrArg Prod.snd (d.coordinates i s)
  apply TauCeti.PunctureFilling.t2Space (fun i => (d.embedding i).continuous)
    (fun i => (d.embedding i).isOpenMap)
  · intro i p
    cases hi : d.center i with
    | none =>
      have hm := (d.base_germ i).2.2 hi
      have hneg : meromorphicOrderAt (d.z i) 0 < 0 := by
        rw [hm]
        have hn : (0 : ℤ) < d.N i := by exact_mod_cast d.positive i
        exact_mod_cast neg_neg_of_pos hn
      have hz := (tendsto_cobounded_of_meromorphicOrderAt_neg hneg).comp hval
      have ht : Tendsto π (map (d.G i) L) (Bornology.cobounded ℂ) := by
        rw [tendsto_map'_iff, hcoords]
        exact hz
      exact hπ.continuousAt.tendsto.disjoint (disjoint_nhds_cobounded _) ht
    | some a =>
      have hf : d.z i = fun s : ℂ => (a : ℂ) + (d.radius a : ℂ) * s^(d.N i) := by
        funext s
        simp only [d.formula i s, hi]
      have hcont : ContinuousAt (d.z i) 0 := by rw [hf]; fun_prop
      have hcenter : d.z i 0 = (a : ℂ) := by simp [hf, zero_pow (d.positive i).ne']
      have ht : Tendsto π (map (d.G i) L) (𝓝 (a : ℂ)) := by
        rw [tendsto_map'_iff, hcoords, ← hcenter]
        exact hcont.tendsto.comp (hval.mono_right nhdsWithin_le_nhds)
      have hne : π p ≠ (a : ℂ) := by
        intro h
        have hp : π p ∉ S := p.property.1
        rw [h] at hp
        exact hp a.property
      exact hπ.continuousAt.tendsto.disjoint (disjoint_nhds_nhds.mpr hne) ht
  · intro i j hij
    exact disjoint_of_disjoint_of_mem (d.disjoint hij) range_mem_map range_mem_map

end HITW.RegularAlgebraicCover
