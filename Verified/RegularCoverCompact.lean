import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-! Compact subsets of the regular base have compact inverse images under
a finite-sheet covering. -/

open Set Filter Topology

namespace HITW.RegularCoverCompact

private theorem compact_preimage_of_trivialized {E X I : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace I] [Finite I]
    {f : E → X} {V L : Set X} (H : f ⁻¹' V ≃ₜ V × I)
    (hH : ∀ x, (H x).1.1 = f x) (hLV : L ⊆ V) (hL : IsCompact L) :
    IsCompact (f ⁻¹' L) := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let k : L × I → E := fun y => (H.symm (⟨y.1, hLV y.1.2⟩, y.2)).val
  have hK : Continuous k := by
    dsimp [k]
    fun_prop
  have hEq : Set.range k = f ⁻¹' L := by
    ext e
    constructor
    · rintro ⟨y, rfl⟩
      have h := hH (H.symm (⟨y.1, hLV y.1.2⟩, y.2))
      rw [H.apply_symm_apply] at h
      change f (k y) ∈ L
      rw [← h]
      exact y.1.2
    · intro he
      let eV : f ⁻¹' V := ⟨e, hLV he⟩
      refine ⟨(⟨f e, he⟩, (H eV).2), ?_⟩
      have hfirst : (⟨f e, hLV he⟩ : V) = (H eV).1 :=
        Subtype.ext (hH eV).symm
      change (H.symm ((⟨f e, hLV he⟩ : V), (H eV).2)).val = e
      rw [hfirst, Prod.eta, H.symm_apply_apply]
  rw [← hEq]
  exact isCompact_range hK

/-- The inverse image of a compact set consisting of evenly covered points
is compact when the common fiber is finite. The ambient base can be any
locally compact Hausdorff space. -/
theorem isCompact_preimage {E X I : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace I] [Finite I] [LocallyCompactSpace X] [T2Space X]
    {f : E → X} {K : Set X} (hK : IsCompact K)
    (hcover : ∀ z ∈ K, IsEvenlyCovered f z I) : IsCompact (f ⁻¹' K) := by
  classical
  have H (z : K) : ∃ L : Set X, IsCompact L ∧ (z : X) ∈ interior L ∧
      IsCompact (f ⁻¹' (K ∩ L)) := by
    obtain ⟨_, V, hz, hVo, _, HV, hHV⟩ := hcover z z.2
    obtain ⟨L, hL, hzL, hLV⟩ := exists_compact_subset hVo hz
    exact ⟨L, hL, hzL,
      compact_preimage_of_trivialized HV hHV
        (fun _ hx => hLV hx.2) (hK.inter_right hL.isClosed)⟩
  choose L hL hzi hc using H
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : K => interior (L z))
    (fun _ => isOpen_interior) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hzi _⟩)
  have hEq : f ⁻¹' K = ⋃ z ∈ s, f ⁻¹' (K ∩ L z) := by
    ext e
    constructor
    · intro he
      obtain ⟨z,hzs,hze⟩ := mem_iUnion₂.mp (hs he)
      exact mem_iUnion₂.mpr ⟨z,hzs,he,interior_subset hze⟩
    · rintro he
      obtain ⟨z,hzs,hze⟩ := mem_iUnion₂.mp he
      exact hze.1
  rw [hEq]
  exact s.isCompact_biUnion fun z _ => hc z

end HITW.RegularCoverCompact
