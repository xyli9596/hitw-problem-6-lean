import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Local holomorphic graphs and the covering of a parameter disk by simple zeros. -/

namespace HITW.SimpleCover

open Set Filter Topology

private theorem first_partial_ne_zero {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : AnalyticAt ℂ F p) (hn : deriv (fun z => F (z, p.2)) p.1 ≠ 0) :
    fderiv ℂ F p (1, 0) ≠ 0 := by
  have hs : HasDerivAt (fun z : ℂ => (z, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1 hs
  change HasDerivAt (fun z => F (z, p.2)) (fderiv ℂ F p (1, 0)) p.1 at hd
  rwa [hd.deriv] at hn

/-- A simple zero in the first variable has a holomorphic local graph over the
second variable. The two eventual statements give its exact local zero locus. -/
theorem implicit_graph {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hF : AnalyticAt ℂ F p) (hzero : F p = 0)
    (hn : deriv (fun z => F (z, p.2)) p.1 ≠ 0) :
    ∃ g : ℂ → ℂ, g p.2 = p.1 ∧ AnalyticAt ℂ g p.2 ∧
      (∀ᶠ q in 𝓝 p, F q = 0 ↔ q.1 = g q.2) ∧
      (∀ᶠ w in 𝓝 p.2, F (g w, w) = 0) := by
  let L := fderiv ℂ F p
  have hA : L (1, 0) ≠ 0 := first_partial_ne_zero hF hn
  have hL (z : ℂ) : L (z, 0) = z * L (1, 0) := by
    change L (z, 0) = z • L (1, 0)
    rw [← map_smul]
    simp
  let D : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := L.prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hD : Function.Bijective D := by
    constructor
    · intro x y e
      have h₂ : x.2 = y.2 := by
        change (D x).2 = (D y).2
        rw [e]
      have h₁ : L x = L y := by
        change (D x).1 = (D y).1
        rw [e]
      have he : x - y = (x.1 - y.1, 0) := by ext <;> simp [h₂]
      have hh : L (x.1 - y.1, 0) = 0 := by rw [← he, map_sub, h₁, sub_self]
      rw [hL, mul_eq_zero] at hh
      exact Prod.ext (sub_eq_zero.mp (hh.resolve_right hA)) h₂
    · intro y
      let x₀ : ℂ × ℂ := (0, y.2)
      let z := (y.1 - L x₀) / L (1, 0)
      refine ⟨(z, 0) + x₀, Prod.ext ?_ ?_⟩
      · change L ((z, 0) + x₀) = y.1
        rw [map_add, hL, div_mul_cancel₀ _ hA, sub_add_cancel]
      · change (0 : ℂ) + y.2 = y.2
        simp
  let e := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hD.1) (LinearMap.range_eq_top.mpr hD.2)
  let H : ℂ × ℂ → ℂ × ℂ := fun q => (F q, q.2)
  have hH : AnalyticAt ℂ H p := hF.prod analyticAt_snd
  have heD : (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = D := ContinuousLinearEquiv.coe_ofBijective ..
  have hderiv : HasStrictFDerivAt H (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
    rw [heD]
    exact hF.hasStrictFDerivAt.prodMk (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
  let inv := hderiv.toOpenPartialHomeomorph H
  let g : ℂ → ℂ := fun w => (inv.symm (0, w)).1
  have hp : p ∈ inv.source := hderiv.mem_toOpenPartialHomeomorph_source
  have hHp : H p = (0, p.2) := Prod.ext hzero rfl
  have hinv : inv.symm (0, p.2) = p := by rw [← hHp]; exact inv.left_inv hp
  have hInv : AnalyticAt ℂ inv.symm (0, p.2) := by
    rw [← hHp]
    exact inv.analyticAt_symm' hp hH hderiv.hasFDerivAt.fderiv
  have hPair : AnalyticAt ℂ (fun w : ℂ => ((0 : ℂ), w)) p.2 :=
    analyticAt_const.prod analyticAt_id
  have hgan : AnalyticAt ℂ g p.2 := analyticAt_fst.comp
    (AnalyticAt.comp (f := fun w : ℂ => ((0 : ℂ), w)) hInv hPair)
  have htarg : (0, p.2) ∈ inv.target := by rw [← hHp]; exact inv.map_source hp
  have htarget : ∀ᶠ w in 𝓝 p.2, (0, w) ∈ inv.target :=
    hPair.continuousAt.preimage_mem_nhds (inv.open_target.mem_nhds htarg)
  have hright : ∀ᶠ w in 𝓝 p.2, F (g w, w) = 0 := by
    filter_upwards [htarget] with w hw
    have h := inv.right_inv hw
    have h₂ : (inv.symm (0, w)).2 = w := congrArg Prod.snd h
    have hq : (g w, w) = inv.symm (0, w) := Prod.ext rfl h₂.symm
    rw [hq]
    exact congrArg Prod.fst h
  refine ⟨g, congrArg Prod.fst hinv, hgan, ?_, hright⟩
  filter_upwards [inv.open_source.mem_nhds hp, continuous_snd.continuousAt.preimage_mem_nhds hright]
    with q hq hr
  constructor
  · intro h
    have hq' : H q = (0, q.2) := Prod.ext h rfl
    have hh := inv.left_inv hq
    change inv.symm (H q) = q at hh
    rw [hq'] at hh
    exact (congrArg Prod.fst hh).symm
  · intro h
    have h' : (g q.2, q.2) = q := Prod.ext h.symm rfl
    exact h' ▸ hr


/-- Zero locus in the chosen closed rectangle. -/
def rootSet (F : ℂ × ℂ → ℂ) (U V : Set ℂ) : Set (ℂ × ℂ) :=
  (U ×ˢ V) ∩ {q | F q = 0}

private theorem compact_rootSet {F : ℂ × ℂ → ℂ} {U V : Set ℂ}
    (hU : IsCompact U) (hV : IsCompact V) (hF : ContinuousOn F (U ×ˢ V)) :
    IsCompact (rootSet F U V) := by
  let : CompactSpace (U ×ˢ V : Set (ℂ × ℂ)) := isCompact_iff_compactSpace.mp (hU.prod hV)
  have hc : Continuous (fun q : (U ×ˢ V : Set (ℂ × ℂ)) => F q) :=
    continuousOn_iff_continuous_domRestrict.mp hF
  have hC : IsClosed {q : (U ×ˢ V : Set (ℂ × ℂ)) | F q = 0} := isClosed_eq hc continuous_const
  have hs := hC.isCompact.image continuous_subtype_val
  convert hs using 1
  ext q
  simp [rootSet, and_comm]

private theorem root_projection_locally_homeomorphic {F : ℂ × ℂ → ℂ}
    {U V Vₒ : Set ℂ} (hVₒ : IsOpen Vₒ) (hVle : Vₒ ⊆ V)
    (hInterior : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → q.1 ∈ interior U)
    (hAnalytic : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → AnalyticAt ℂ F q)
    (hSimple : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → deriv (fun z => F (z, q.2)) q.1 ≠ 0) :
    IsLocalHomeomorphOn (fun q : rootSet F U V => q.val.2)
      ((fun q : rootSet F U V => q.val.2) ⁻¹' Vₒ) := by
  classical
  intro p hp
  obtain ⟨g, hg₀, hgan, hge, hgr⟩ :=
    implicit_graph (hAnalytic p p.2 hp) p.2.2 (hSimple p p.2 hp)
  obtain ⟨W, hWe, hWo, hpW⟩ := eventually_nhds_iff.mp hge
  let G : ℂ → ℂ × ℂ := fun w => (g w, w)
  have hGp : G p.val.2 = p.val := Prod.ext hg₀ rfl
  have hGcont : ContinuousAt G p.val.2 := hgan.continuousAt.prodMk continuousAt_id
  have hNear : ∀ᶠ w in 𝓝 p.val.2, G w ∈ W ∩ (interior U ×ˢ Vₒ) := by
    apply hGcont.preimage_mem_nhds
    rw [hGp]
    exact (hWo.inter (isOpen_interior.prod hVₒ)).mem_nhds ⟨hpW, hInterior p p.2 hp, hp⟩
  obtain ⟨N, hNe, hNo, hpN⟩ := eventually_nhds_iff.mp <|
    hNear.and (hgr.and hgan.eventually_analyticAt)
  let M : Set (rootSet F U V) := {q | q.val ∈ W ∧ q.val.2 ∈ N}
  have hMo : IsOpen M := (hWo.preimage continuous_subtype_val).inter
    (hNo.preimage (continuous_snd.comp continuous_subtype_val))
  have hGm (w : ℂ) (hw : w ∈ N) : G w ∈ rootSet F U V :=
    ⟨⟨interior_subset (hNe w hw).1.2.1, hVle (hNe w hw).1.2.2⟩, (hNe w hw).2.1⟩
  let inv (w : ℂ) : rootSet F U V := if hw : w ∈ N then ⟨G w, hGm w hw⟩ else p
  have hinv (w : ℂ) (hw : w ∈ N) : (inv w).val = G w := by simp [inv, hw]
  have hleft (q : rootSet F U V) (hq : q ∈ M) : inv q.val.2 = q := by
    apply Subtype.ext
    rw [hinv q.val.2 hq.2]
    exact Prod.ext ((hWe q.val hq.1).1 q.2.2).symm rfl
  have hcontG : ContinuousOn G N := by
    exact (fun w hw => ((hNe w hw).2.2).continuousAt.continuousWithinAt.prodMk
      continuousAt_id.continuousWithinAt)
  refine ⟨{
    toFun := fun q => q.val.2
    invFun := inv
    source := M
    target := N
    map_source' := fun q hq => hq.2
    map_target' := ?_
    left_inv' := hleft
    right_inv' := ?_
    continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
    continuousOn_invFun := ?_
    open_source := hMo
    open_target := hNo }, ⟨hpW, hpN⟩, rfl⟩
  · intro w hw
    change (inv w).val ∈ W ∧ (inv w).val.2 ∈ N
    rw [hinv w hw]
    exact ⟨(hNe w hw).1.1, hw⟩
  · intro w hw
    rw [hinv w hw]
  · rw [continuousOn_iff_continuous_domRestrict]
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    have he : (fun w : N => (inv w).val) = (fun w : N => G w) := funext fun w => hinv w w.2
    change Continuous (fun w : N => (inv w).val)
    rw [he]
    exact continuousOn_iff_continuous_domRestrict.mp hcontG

/-- If there are no boundary zeros and all interior zeros are simple, the
zero locus in the closed rectangle covers the open parameter set. -/
theorem root_projection_covering {F : ℂ × ℂ → ℂ}
    {U V Vₒ : Set ℂ} (hU : IsCompact U) (hV : IsCompact V)
    (hVₒ : IsOpen Vₒ) (hVle : Vₒ ⊆ V) (hF : ContinuousOn F (U ×ˢ V))
    (hInterior : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → q.1 ∈ interior U)
    (hAnalytic : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → AnalyticAt ℂ F q)
    (hSimple : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → deriv (fun z => F (z, q.2)) q.1 ≠ 0) :
    IsCoveringMapOn (fun q : rootSet F U V => q.val.2) Vₒ := by
  let : CompactSpace (rootSet F U V) :=
    isCompact_iff_compactSpace.mp (compact_rootSet hU hV hF)
  exact IsCoveringMapOn.of_isLocalHomeomorphOn (continuous_snd.comp continuous_subtype_val)
    (root_projection_locally_homeomorphic hVₒ hVle hInterior hAnalytic hSimple)


/-- A zero of multiplicity one has nonzero first derivative. -/
theorem deriv_ne_zero_of_order_one {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z = 0) (ho : analyticOrderAt f z = 1) :
    deriv f z ≠ 0 := by
  intro hd
  have htwo : (↑(2 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with (rfl | rfl)
    · simpa using hz
    · simpa using hd
  rw [ho] at htwo
  norm_num at htwo

/-- Over an open convex parameter set, the simple roots in a closed rectangle
are given by a finite family of disjoint analytic graphs. -/
theorem simple_zeros_global_graphs {F : ℂ × ℂ → ℂ}
    {U V Vₒ : Set ℂ} {w₀ : ℂ} (hw₀ : w₀ ∈ Vₒ)
    (hU : IsCompact U) (hV : IsCompact V) (hVo : IsOpen Vₒ)
    (hConv : Convex ℝ Vₒ) (hVle : Vₒ ⊆ V) (hF : ContinuousOn F (U ×ˢ V))
    (hInterior : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → q.1 ∈ interior U)
    (hAnalytic : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → AnalyticAt ℂ F q)
    (hSimple : ∀ q ∈ rootSet F U V, q.2 ∈ Vₒ → deriv (fun z => F (z, q.2)) q.1 ≠ 0) :
    ∃ (M : ℕ) (g : Fin M → ℂ → ℂ), (∀ j, AnalyticOnNhd ℂ (g j) Vₒ) ∧
      (∀ w ∈ Vₒ, ∀ z, (z, w) ∈ rootSet F U V ↔ ∃ j, g j w = z) ∧
      (∀ w ∈ Vₒ, Function.Injective (fun j => g j w)) := by
  classical
  let Z := rootSet F U V
  let π : Z → ℂ := fun q => q.val.2
  let v₀ : Vₒ := ⟨w₀, hw₀⟩
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (compact_rootSet hU hV hF)
  let : ContractibleSpace Vₒ := hConv.contractibleSpace ⟨w₀, hw₀⟩
  let : LocallyPathConnectedSpace Vₒ := hConv.locallyPathConnectedSpace
  have hcov : IsCoveringMapOn π Vₒ :=
    root_projection_covering hU hV hVo hVle hF hInterior hAnalytic hSimple
  have hpcont : Continuous π := continuous_snd.comp continuous_subtype_val
  let incl : C(Vₒ, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let fib : Set Z := π ⁻¹' {w₀}
  have hfibsub : fib ⊆ π ⁻¹' Vₒ := by
    intro y hy
    change π y = w₀ at hy
    change π y ∈ Vₒ
    exact hy.symm ▸ hw₀
  have hfibloc : IsLocalHomeomorphOn π fib := hcov.isLocalHomeomorphOn.mono hfibsub
  have hfibdisc : IsDiscrete fib := by
    apply hfibloc.isDiscrete_of_image
    apply Set.Subsingleton.isDiscrete
    rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
    change π u = w₀ at hu
    change π v = w₀ at hv
    exact hu.trans hv.symm
  have hfin : fib.Finite := (isClosed_singleton.preimage hpcont).isCompact.finite hfibdisc
  let fty : Fintype fib := hfin.fintype
  let eqFin := Fintype.equivFin fib
  have hlift (w : Vₒ) (e : Z) (he : π e = w.val) :
      ∃! s : C(Vₒ, Z), s w = e ∧ π ∘ s = incl :=
    hcov.existsUnique_continuousMap_lifts incl he Subtype.property
  choose S hS hSunq using (fun j : fib => hlift v₀ j.val (show π j.val = w₀ from j.2))
  let g : fib → ℂ → ℂ := fun j w => if hw : w ∈ Vₒ then ((S j) ⟨w, hw⟩).val.1 else 0
  have hg (j : fib) (w : Vₒ) : g j w.val = ((S j) w).val.1 := by simp [g, w.2]
  have hπ (j : fib) (w : Vₒ) : π ((S j) w) = w.val := congrFun (hS j).2 w
  have hroot (j : fib) (w : Vₒ) : (g j w.val, w.val) ∈ Z := by
    rw [hg]
    have hh : (((S j) w).val.1, w.val) = ((S j) w).val :=
      Prod.ext rfl (hπ j w).symm
    rw [hh]
    exact ((S j) w).2
  refine ⟨Fintype.card fib, fun j => g (eqFin.symm j), ?_, ?_, ?_⟩
  · intro j w hw
    let k := eqFin.symm j
    change AnalyticAt ℂ (g k) w
    have hcOn : ContinuousOn (g k) Vₒ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : Vₒ.domRestrict (g k) = fun v : Vₒ => ((S k) v).val.1 := funext (hg k)
      rw [he]
      exact continuous_fst.comp (continuous_subtype_val.comp (S k).continuous)
    have hgc : ContinuousAt (g k) w := (hcOn w hw).continuousAt (hVo.mem_nhds hw)
    let p := (g k w, w)
    have hp : p ∈ rootSet F U V := hroot k ⟨w, hw⟩
    obtain ⟨l, _, hla, hle, _⟩ := implicit_graph
      (hAnalytic p hp hw) hp.2 (hSimple p hp hw)
    apply hla.congr
    have hnear : ∀ᶠ x in 𝓝 w, F (g k x, x) = 0 ↔ g k x = l x :=
      (hgc.prodMk continuousAt_id).preimage_mem_nhds hle
    filter_upwards [hnear, hVo.mem_nhds hw] with x hx hxVo
    exact (hx.mp (hroot k ⟨x, hxVo⟩).2).symm
  · intro w hw z
    constructor
    · intro hz
      let e : Z := ⟨(z, w), hz⟩
      let v : Vₒ := ⟨w, hw⟩
      obtain ⟨s, ⟨hs, hsπ⟩, _⟩ := hlift v e rfl
      let j : fib := ⟨s v₀, congrFun hsπ v₀⟩
      have hEq : s = S j := hSunq j s ⟨rfl, hsπ⟩
      refine ⟨eqFin j, ?_⟩
      change g (eqFin.symm (eqFin j)) w = z
      rw [Equiv.symm_apply_apply, hg j v, ← hEq, hs]
    · rintro ⟨j, rfl⟩
      exact hroot _ ⟨w, hw⟩
  · intro w hw j k he
    let v : Vₒ := ⟨w, hw⟩
    let j' := eqFin.symm j
    let k' := eqFin.symm k
    change g j' w = g k' w at he
    have hEq : S j' v = S k' v := by
      apply Subtype.ext
      refine Prod.ext ?_ ((hπ j' v).trans (hπ k' v).symm)
      simpa only [← hg j' v, ← hg k' v] using he
    obtain ⟨s, _, hsuniq⟩ := hlift v (S j' v) (hπ j' v)
    -- Replace the base point by an arbitrary point of the same parameter disk.
    have hsections : S j' = S k' := by
      have hs₁ := hsuniq (S j') ⟨rfl, (hS j').2⟩
      have hs₂ := hsuniq (S k') ⟨hEq.symm, (hS k').2⟩
      exact hs₁.trans hs₂.symm
    apply eqFin.symm.injective
    apply Subtype.ext
    exact ((hS j').1.symm.trans (congrArg (fun s : C(Vₒ, Z) => s v₀) hsections)).trans (hS k').1

end HITW.SimpleCover
