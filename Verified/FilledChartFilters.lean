import Verified.TauCeti.PunctureFilling
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected

/-! Total representatives of local charts on a puncture filling. -/

open Set Filter Topology
open scoped Topology

namespace HITW.FilledChartFilters

variable {X : Type*} {U : Set ℂ}

/-- An open embedded chart, translated so that its distinguished point has
coordinate zero. The value outside the translated chart is immaterial. -/
noncomputable def param (e : U → X) (p : U) (s : ℂ) : X := by
  classical
  exact if h : s + (p : ℂ) ∈ U then e ⟨s + (p : ℂ), h⟩ else e p

@[simp] theorem param_apply_of_mem (e : U → X) (p : U) {s : ℂ}
    (h : s + (p : ℂ) ∈ U) :
    param e p s = e ⟨s + (p : ℂ), h⟩ := by simp [param, h]

@[simp] theorem param_zero (e : U → X) (p : U) : param e p 0 = e p := by
  have hp : 0 + (p : ℂ) ∈ U := by simp
  rw [param_apply_of_mem e p hp]
  congr 1
  exact Subtype.ext (zero_add _)

variable [TopologicalSpace X]

private theorem map_nhds_punctured_of_openEmbedding
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf : IsOpenEmbedding f) (a : A) :
    map f (𝓝[≠] a) = 𝓝[≠] f a := by
  have h : f ⁻¹' {f a}ᶜ = {a}ᶜ := by ext x; simp [hf.injective.eq_iff]
  rw [← h]
  exact hf.map_nhdsWithin_preimage_eq _ _

private noncomputable def recenter (p : U) : U → ℂ := fun q => (q : ℂ) - (p : ℂ)

private theorem recenter_isOpenEmbedding (hU : IsOpen U) (p : U) :
    IsOpenEmbedding (recenter p) :=
  (Homeomorph.addRight (-(p : ℂ))).isOpenEmbedding.comp hU.isOpenEmbedding_subtypeVal

omit [TopologicalSpace X] in
private theorem param_comp_recenter (e : U → X) (p : U) :
    param e p ∘ recenter p = e := by
  funext q
  have h : recenter p q + (p : ℂ) = (q : ℂ) := sub_add_cancel _ _
  have hq : recenter p q + (p : ℂ) ∈ U := h ▸ q.property
  rw [Function.comp_apply, param_apply_of_mem e p hq]
  exact congrArg e (Subtype.ext h)

/-- A total local representative maps the ordinary neighborhood filter to
the corresponding neighborhood filter of the chart center. -/
theorem param_map_nhds (hU : IsOpen U) {e : U → X} (he : IsOpenEmbedding e) (p : U) :
    map (param e p) (𝓝 (0 : ℂ)) = 𝓝 (e p) := by
  have hr : recenter p p = 0 := sub_self _
  rw [← hr, ← (recenter_isOpenEmbedding hU p).map_nhds_eq p, map_map, param_comp_recenter]
  exact he.map_nhds_eq p

/-- A total local representative also maps punctured neighborhood filters
exactly. -/
theorem param_map_punctured_nhds (hU : IsOpen U) {e : U → X}
    (he : IsOpenEmbedding e) (p : U) :
    map (param e p) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] e p := by
  have hr : recenter p p = 0 := sub_self _
  rw [← hr, ← map_nhds_punctured_of_openEmbedding (recenter_isOpenEmbedding hU p) p,
    map_map, param_comp_recenter]
  exact map_nhds_punctured_of_openEmbedding he p

private theorem locallyConnected_at_openEmbedding
    {A : Type*} [TopologicalSpace A] [LocallyConnectedSpace A]
    {e : A → X} (he : IsOpenEmbedding e) (a : A) (U : Set X) (hU : U ∈ 𝓝 (e a)) :
    ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ e a ∈ V ∧ IsConnected V := by
  have hp : e ⁻¹' U ∈ 𝓝 a := he.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hv, hVo, ha, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp (inferInstance : LocallyConnectedSpace A)
      a (e ⁻¹' U) hp
  exact ⟨e '' V, image_subset_iff.mpr hv, he.isOpenMap _ hVo, mem_image_of_mem _ ha,
    hVc.image _ he.continuous.continuousOn⟩

private theorem complex_locallyConnectedSpace : LocallyConnectedSpace ℂ := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  obtain ⟨r, hr, hsubset⟩ := Metric.mem_nhds_iff.mp hU
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  exact ⟨_, hsubset, Metric.isOpen_ball, hx, ⟨⟨x,hx⟩, (convex_ball _ _).isPreconnected⟩⟩

section Filling

open TauCeti
local notation "𝔻" => Set.Elem (Metric.ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

variable {E ι : Type*} [TopologicalSpace E] {φ : ι → 𝔻* → E}

/-- The normalized chart at a center of a filled disc, extended by the center
outside the open unit disc. -/
noncomputable def centerParam (φ : ι → 𝔻* → E) (i : ι) : ℂ → PunctureFilling φ :=
  param (PunctureFilling.disc φ i) (0 : 𝔻)

omit [TopologicalSpace E] in
@[simp] theorem centerParam_zero (i : ι) : centerParam φ i 0 = PunctureFilling.center φ i := by
  rw [centerParam, param_zero, PunctureFilling.disc_zero]

omit [TopologicalSpace E] in
theorem centerParam_apply_incl (i : ι) (s : 𝔻*) :
    centerParam φ i s.val = PunctureFilling.incl φ (φ i s) := by
  have hs : s.val + ((0 : 𝔻) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simpa using s.2.1
  rw [centerParam, param_apply_of_mem _ _ hs, ← PunctureFilling.disc_inclusion]
  congr 1
  exact Subtype.ext (add_zero _)

theorem centerParam_map_nhds
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (i : ι) :
    map (centerParam φ i) (𝓝 (0 : ℂ)) = 𝓝 (PunctureFilling.center φ i) := by
  simpa [centerParam] using
    param_map_nhds Metric.isOpen_ball
      (PunctureFilling.isOpenEmbedding_disc (fun i => (hφ i).continuous) (hφ i)) (0 : 𝔻)

theorem centerParam_map_punctured_nhds
    (hφ : ∀ i, IsOpenEmbedding (φ i)) (i : ι) :
    map (centerParam φ i) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] PunctureFilling.center φ i := by
  simpa [centerParam] using
    param_map_punctured_nhds Metric.isOpen_ball
      (PunctureFilling.isOpenEmbedding_disc (fun i => (hφ i).continuous) (hφ i)) (0 : 𝔻)

/-- A filling along open embeddings is locally connected if the regular
locus is locally connected. -/
theorem locallyConnectedSpace_of_filling [LocallyConnectedSpace E]
    (hφ : ∀ i, IsOpenEmbedding (φ i)) : LocallyConnectedSpace (PunctureFilling φ) := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x
  induction x using PunctureFilling.induction with
  | incl e =>
    exact locallyConnected_at_openEmbedding
      (PunctureFilling.isOpenEmbedding_incl (fun i => (hφ i).continuous)) e
  | center i =>
    let := complex_locallyConnectedSpace
    let : LocallyConnectedSpace 𝔻 := Metric.isOpen_ball.locallyConnectedSpace
    simpa only [PunctureFilling.disc_zero] using locallyConnected_at_openEmbedding
      (PunctureFilling.isOpenEmbedding_disc (fun i => (hφ i).continuous) (hφ i)) (0 : 𝔻)

/-- The open, unfilled part is dense in the filled surface. -/
theorem dense_regular_locus : Dense (range (PunctureFilling.incl φ)) :=
  PunctureFilling.denseRange_incl

end Filling
end HITW.FilledChartFilters
