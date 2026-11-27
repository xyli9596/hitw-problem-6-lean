import Verified.Ramification
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.DenseEmbedding

/-! The reciprocal differential proof of the branching lemma. The ratio
`dz / (dx/x - d(Q(z)))` replaces the canonical divisor formula. -/

open Filter Set
open scoped Topology

namespace HITW.ReciprocalDifferential

noncomputable def eta (Q : Polynomial ℂ) (z x : ℂ → ℂ) : ℂ → ℂ :=
  logDeriv x - deriv (fun s => Q.eval (z s))

noncomputable def ratio (Q : Polynomial ℂ) (z x : ℂ → ℂ) : ℂ → ℂ :=
  deriv z / eta Q z x

theorem meromorphic_eta (Q : Polynomial ℂ) {z x : ℂ → ℂ}
    (hz : MeromorphicAt z 0) (hx : MeromorphicAt x 0) :
    MeromorphicAt (eta Q z x) 0 := by
  have hQz : MeromorphicAt (fun s => Q.eval (z s)) 0 := by
    have hpoly : (fun s => Q.eval (z s)) =
        ∑ i ∈ Q.support, (fun _ : ℂ => Q.coeff i) * z ^ i := by
      funext s
      rw [Finset.sum_apply]
      simp [Polynomial.eval_eq_sum, Polynomial.sum]
    rw [hpoly]
    exact MeromorphicAt.sum fun i _ => (MeromorphicAt.const _ _).mul (hz.pow i)
  exact hx.logDeriv.sub hQz.deriv

theorem meromorphic_ratio (Q : Polynomial ℂ) {z x : ℂ → ℂ}
    (hz : MeromorphicAt z 0) (hx : MeromorphicAt x 0) :
    MeromorphicAt (ratio Q z x) 0 :=
  hz.deriv.div (meromorphic_eta Q hz hx)

/-- At a pole of order `k < 0` for the base coordinate, the quotient
`dz / η` vanishes with order `(1 - deg Q) * k > 0`. -/
theorem order_ratio_of_pole (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree) {z x : ℂ → ℂ} (hz : MeromorphicAt z 0)
    (hx : MeromorphicAt x 0) (hxtop : meromorphicOrderAt x 0 ≠ ⊤)
    {k : ℤ} (hk : k < 0) (hzo : meromorphicOrderAt z 0 = (k : WithTop ℤ)) :
    meromorphicOrderAt (ratio Q z x) 0 =
      (((1 - (Q.natDegree : ℤ)) * k : ℤ) : WithTop ℤ) := by
  have hderiv := meromorphicOrderAt_deriv_eq_sub_one
    (f := z) (by exact_mod_cast hk.ne) hzo
  have hη := Ramification.meromorphicOrderAt_differential_of_pole Q hQ hz hx hxtop hk hzo
  change meromorphicOrderAt (eta Q z x) 0 = _ at hη
  rw [ratio, meromorphicOrderAt_div hz.deriv (meromorphic_eta Q hz hx), hderiv, hη]
  rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
  exact congrArg ((↑) : ℤ → WithTop ℤ) (by ring)

/-- If `η` has no zero, the quotient `dz / η` has no pole, both over
finite base points and over infinity. -/
theorem order_ratio_nonnegative (Q : Polynomial ℂ) (hQ : 2 ≤ Q.natDegree)
    {z x : ℂ → ℂ} (hz : MeromorphicAt z 0) (hx : MeromorphicAt x 0)
    (hxtop : meromorphicOrderAt x 0 ≠ ⊤)
    (hη : meromorphicOrderAt (eta Q z x) 0 ≤ 0) :
    0 ≤ meromorphicOrderAt (ratio Q z x) 0 := by
  by_cases hz₀ : 0 ≤ meromorphicOrderAt z 0
  · obtain ⟨Z, hZa, heZ⟩ := hz.meromorphicOrderAt_nonneg_iff.mp hz₀
    have hdo : 0 ≤ meromorphicOrderAt (deriv z) 0 := by
      rw [meromorphicOrderAt_congr heZ.nhdsNE_deriv]
      exact hZa.deriv.meromorphicOrderAt_nonneg
    rw [ratio, meromorphicOrderAt_div hz.deriv (meromorphic_eta Q hz hx)]
    generalize he : meromorphicOrderAt (eta Q z x) 0 = e at hη ⊢
    cases e with
    | top => simp at hη
    | coe e =>
      generalize hd : meromorphicOrderAt (deriv z) 0 = d at hdo ⊢
      cases d with
      | top => simp
      | coe d =>
        rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
        exact WithTop.coe_nonneg.mpr (sub_nonneg.mpr
          ((WithTop.coe_le_coe.mp (show (↑e : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) from hη)).trans
            (WithTop.coe_nonneg.mp hdo)))
  · generalize he : meromorphicOrderAt z 0 = k at hz₀
    cases k with
    | top => simp at hz₀
    | coe k =>
      have hk : k < 0 := by exact_mod_cast lt_of_not_ge hz₀
      rw [order_ratio_of_pole Q hQ hz hx hxtop hk he]
      have hm : (1 - (Q.natDegree : ℤ)) ≤ 0 := by exact_mod_cast
        (show (1 : ℤ) - Q.natDegree ≤ 0 by exact sub_nonpos.mpr (by exact_mod_cast (show 1 ≤ Q.natDegree by omega)))
      exact WithTop.coe_le_coe.mpr (mul_nonneg_of_nonpos_of_nonpos hm hk.le)

/-- A chart on which the differential vanishes as a germ contributes an
identically zero quotient. The absence of a positive finite zero order
is therefore enough for removability of the quotient. -/
theorem order_ratio_nonnegative_of_no_finite_zero (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree) {z x : ℂ → ℂ} (hz : MeromorphicAt z 0)
    (hx : MeromorphicAt x 0) (hxtop : meromorphicOrderAt x 0 ≠ ⊤)
    (h : ¬ (0 < meromorphicOrderAt (eta Q z x) 0 ∧
      meromorphicOrderAt (eta Q z x) 0 ≠ ⊤)) :
    0 ≤ meromorphicOrderAt (ratio Q z x) 0 := by
  by_cases ht : meromorphicOrderAt (eta Q z x) 0 = ⊤
  · have hr : meromorphicOrderAt (ratio Q z x) 0 = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht] with s hs
      simp [ratio, hs]
    simp [hr]
  · exact order_ratio_nonnegative Q hQ hz hx hxtop (le_of_not_gt fun hp => h ⟨hp,ht⟩)

/-- On a regular sheet `x = g(z)`, the reciprocal differential is the
reciprocal of the logarithmic derivative minus `Q'` in the base variable.
This verifies its independence of the local chart parameter. -/
theorem ratio_eq_of_analytic_graph (Q : Polynomial ℂ) {z x g : ℂ → ℂ} {s : ℂ}
    (hz : DifferentiableAt ℂ z s) (hg : DifferentiableAt ℂ g (z s))
    (hx : x =ᶠ[𝓝 s] g ∘ z) (hdz : deriv z s ≠ 0) :
    ratio Q z x s = (logDeriv g (z s) - Q.derivative.eval (z s))⁻¹ := by
  have hxd := (hg.hasDerivAt.comp s hz.hasDerivAt).congr_of_eventuallyEq hx
  have hqd : HasDerivAt (fun t => Q.eval (z t))
      (Q.derivative.eval (z s) * deriv z s) s :=
    (Q.hasDerivAt (z s)).comp s hz.hasDerivAt
  have hxs : x s = g (z s) := hx.self_of_nhds
  have hη : eta Q z x s =
      deriv z s * (logDeriv g (z s) - Q.derivative.eval (z s)) := by
    change deriv x s / x s - deriv (fun t => Q.eval (z t)) s = _
    rw [hxd.deriv, hqd.deriv, hxs]
    simp only [logDeriv_apply, div_eq_mul_inv]
    ring
  change deriv z s / eta Q z x s = _
  rw [hη, div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hdz, mul_one]

/-- A function analytic in local complex coordinates on a compact connected
space is constant. The chart parametrizations carry neighborhood filters. -/
theorem eq_const_of_compact_charts {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [PreconnectedSpace S] (p₀ : S)
    (param : S → ℂ → S) (param_zero : ∀ p, param p 0 = p)
    (hmap : ∀ p, map (param p) (𝓝 (0 : ℂ)) = 𝓝 p)
    (F : S → ℂ) (hc : Continuous F) (ha : ∀ p, AnalyticAt ℂ (F ∘ param p) 0) :
    F = fun _ => F p₀ := by
  obtain ⟨p, hp, hm⟩ := isCompact_univ.exists_isMaxOn
    (⟨p₀, Set.mem_univ p₀⟩ : (univ : Set S).Nonempty) hc.norm.continuousOn
  have hmax (q : S) : ‖F q‖ ≤ ‖F p‖ := hm (Set.mem_univ q)
  let A := {q | F q = F p}
  have hcA : IsClosed A := isClosed_eq hc continuous_const
  have hoA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    have he : IsLocalMax (norm ∘ (F ∘ param q)) 0 := by
      apply Eventually.of_forall
      intro s
      change ‖F (param q s)‖ ≤ ‖F (param q 0)‖
      rw [param_zero, show F q = F p from hq]
      exact hmax _
    have hdiff := (ha q).eventually_analyticAt.mono (fun _ h => h.differentiableAt)
    have hh := Complex.eventually_eq_of_isLocalMax_norm hdiff he
    rw [← hmap q]
    change ∀ᶠ x in 𝓝 0, F (param q x) = F p
    exact hh.mono (fun s hs => by simpa [Function.comp_def, param_zero, (show F q = F p from hq)] using hs)
  have hu : A = univ := IsClopen.eq_univ ⟨hcA, hoA⟩ ⟨p, rfl⟩
  have hall : ∀ q, F q = F p := fun q => (show q ∈ A by rw [hu]; exact Set.mem_univ _)
  exact funext fun q => (hall q).trans (hall p₀).symm

/-- Apply the compact maximum principle to the connected component of the
chosen point. Only the component containing the pole is needed. -/
theorem eventually_eq_const_on_compact_component {S : Type*} [TopologicalSpace S]
    [CompactSpace S] [LocallyConnectedSpace S] (p₀ : S)
    (param : S → ℂ → S) (param_zero : ∀ p, param p 0 = p)
    (hmap : ∀ p, map (param p) (𝓝 (0 : ℂ)) = 𝓝 p)
    (F : S → ℂ) (hc : Continuous F) (ha : ∀ p, AnalyticAt ℂ (F ∘ param p) 0) :
    (F ∘ param p₀) =ᶠ[𝓝 (0 : ℂ)] fun _ => F p₀ := by
  classical
  let C := connectedComponent p₀
  have hC : IsOpen C := isOpen_connectedComponent
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp
    isConnected_connectedComponent.isPreconnected
  let p : C := ⟨p₀, mem_connectedComponent⟩
  let φ (q : C) (s : ℂ) : C := if h : param q s ∈ C then ⟨param q s, h⟩ else q
  have hφ₀ (q : C) : φ q 0 = q := by
    simp [φ, param_zero, q.property]
  have hm (q : C) : ∀ᶠ s in 𝓝 (0 : ℂ), param q s ∈ C := by
    change C ∈ map (param q) (𝓝 0)
    rw [hmap]
    exact hC.mem_nhds q.property
  have he (q : C) : (Subtype.val ∘ φ q) =ᶠ[𝓝 (0 : ℂ)] param (q : S) :=
    (hm q).mono fun s hs => by simp [φ, hs]
  have hφ (q : C) : map (φ q) (𝓝 (0 : ℂ)) = 𝓝 q := by
    apply Filter.map_injective Subtype.val_injective
    rw [map_map, hC.isOpenEmbedding_subtypeVal.map_nhds_eq, Filter.map_congr (he q), hmap]
  have hconst := eq_const_of_compact_charts p φ hφ₀ hφ (F ∘ Subtype.val)
    (hc.comp continuous_subtype_val) (fun q => (ha q).congr ((he q).symm.fun_comp F))
  filter_upwards [he p] with s hs
  change F (param p₀ s) = F p₀
  exact (congrArg F hs).symm.trans (congrFun hconst (φ p s))

/-- Extend a common expression on the dense regular locus across the
exceptional set, provided its local quotients have nonnegative order. -/
theorem glue_of_dense_regular_locus {S : Type*} [TopologicalSpace S]
    (param : S → ℂ → S)
    (hmap : ∀ p, map (param p) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] p)
    (r : S → ℂ → ℂ) (hm : ∀ p, MeromorphicAt (r p) 0)
    (hn : ∀ p, 0 ≤ meromorphicOrderAt (r p) 0)
    (regular : Set S) (hd : Dense regular)
    (f₀ : S → ℂ) (hc : ContinuousOn f₀ regular)
    (hreg : ∀ p, ∀ᶠ s in 𝓝[≠] (0 : ℂ), param p s ∈ regular ∧ f₀ (param p s) = r p s) :
    ∃ F : S → ℂ, Continuous F ∧ ∀ p,
      (F ∘ param p) =ᶠ[𝓝[≠] (0 : ℂ)] r p := by
  let fr : regular → ℂ := fun q => f₀ q
  let F := hd.extend fr
  have hcoe (p : S) : Tendsto (Subtype.val : regular → S)
      (comap (Subtype.val : regular → S) (𝓝 p)) (𝓝[regular] p) := by
    show map (Subtype.val : regular → S) _ ≤ _
    rw [map_comap_setCoe_val, nhdsWithin]
  have hlim (p : S) : ∃ c, Tendsto f₀ (𝓝[regular] p) (𝓝 c) := by
    by_cases hp : p ∈ regular
    · exact ⟨f₀ p, hc p hp⟩
    obtain ⟨G, hGa, hGe⟩ := (hm p).meromorphicOrderAt_nonneg_iff.mp (hn p)
    have hfg : Tendsto (f₀ ∘ param p) (𝓝[≠] (0 : ℂ)) (𝓝 (G 0)) :=
      hGa.continuousAt.continuousWithinAt.tendsto.congr'
        (hGe.symm.trans ((hreg p).mono fun _ hs => hs.2.symm))
    have hpunc : Tendsto f₀ (𝓝[≠] p) (𝓝 (G 0)) := by
      rw [← hmap p]
      change map f₀ (map (param p) (𝓝[≠] (0 : ℂ))) ≤ 𝓝 (G 0)
      rw [map_map]
      exact hfg
    exact ⟨G 0, hpunc.mono_left (nhdsWithin_mono _ (fun q hq hqp => hp (hqp ▸ hq)))⟩
  have hFc : Continuous F := hd.continuous_extend fun p => by
    obtain ⟨c, hc⟩ := hlim p
    exact ⟨c, hc.comp (hcoe p)⟩
  refine ⟨F, hFc, fun p => ?_⟩
  filter_upwards [hreg p] with s hs
  have he : F (param p s) = f₀ (param p s) :=
    hd.extend_eq_of_tendsto ((hc _ hs.1).tendsto.comp (hcoe _))
  exact he.trans hs.2

/-- A compact family of coherent meromorphic charts supplies ramification
without a genus or a canonical-divisor degree formula. The gluing hypothesis
expresses that the removable quotient is a single function on the surface. -/
theorem exists_branch_of_compact_ratio (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree)
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [LocallyConnectedSpace S]
    (param : S → ℂ → S) (param_zero : ∀ p, param p 0 = p)
    (hmap : ∀ p, map (param p) (𝓝 (0 : ℂ)) = 𝓝 p)
    (z x : S → ℂ → ℂ) (hz : ∀ p, MeromorphicAt (z p) 0)
    (hx : ∀ p, MeromorphicAt (x p) 0)
    (hxtop : ∀ p, meromorphicOrderAt (x p) 0 ≠ ⊤)
    (hinfty : ∃ p, ∃ k : ℤ, k < 0 ∧ meromorphicOrderAt (z p) 0 = (k : WithTop ℤ))
    (hP : ∀ p, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      P.eval₂ (Polynomial.evalRingHom (z p s)) (x p s) = 0)
    (hinj : ∀ p, ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (z p s, x p s)) (U \ {0}))
    (hglue : (∀ p, ¬ (0 < meromorphicOrderAt (eta Q (z p) (x p)) 0 ∧
        meromorphicOrderAt (eta Q (z p) (x p)) 0 ≠ ⊤)) →
      ∃ F : S → ℂ, Continuous F ∧ ∀ p,
        (F ∘ param p) =ᶠ[𝓝[≠] (0 : ℂ)] ratio Q (z p) (x p)) :
    Nonempty (Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (Polynomial.evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  obtain ⟨pInf, k, hk, hkorder⟩ := hinfty
  have hηzero : ∃ p, 0 < meromorphicOrderAt (eta Q (z p) (x p)) 0 ∧
      meromorphicOrderAt (eta Q (z p) (x p)) 0 ≠ ⊤ := by
    by_contra h
    have hnone (p : S) : ¬ (0 < meromorphicOrderAt (eta Q (z p) (x p)) 0 ∧
        meromorphicOrderAt (eta Q (z p) (x p)) 0 ≠ ⊤) := fun hp => h ⟨p,hp⟩
    obtain ⟨F, hFc, hF⟩ := hglue hnone
    have ha (p : S) : AnalyticAt ℂ (F ∘ param p) 0 := by
      obtain ⟨G, hGa, hG⟩ := (meromorphic_ratio Q (hz p) (hx p)).meromorphicOrderAt_nonneg_iff.mp
        (order_ratio_nonnegative_of_no_finite_zero Q hQ (hz p) (hx p) (hxtop p) (hnone p))
      have hEq := (hF p).trans hG
      have hcp : ContinuousAt (param p) 0 := by
        show map (param p) (𝓝 0) ≤ 𝓝 (param p 0)
        rw [hmap, param_zero]
      have hFcp := hFc.continuousAt.comp hcp
      have hcenter := tendsto_nhds_unique_of_eventuallyEq
        hFcp.continuousWithinAt.tendsto hGa.continuousAt.continuousWithinAt.tendsto hEq
      have hfull : (F ∘ param p) =ᶠ[𝓝 (0 : ℂ)] G := by
        filter_upwards [eventually_nhdsWithin_iff.mp hEq] with s hs
        by_cases h : s = 0
        · simpa [h] using hcenter
        · exact hs h
      exact hGa.congr hfull.symm
    have hc := eventually_eq_const_on_compact_component pInf param param_zero hmap F hFc ha
    have he := (hF pInf).symm.trans (hc.filter_mono nhdsWithin_le_nhds)
    have h := order_ratio_of_pole Q hQ (hz pInf) (hx pInf) (hxtop pInf) hk hkorder
    rw [meromorphicOrderAt_congr he] at h
    change meromorphicOrderAt (fun _ : ℂ => F pInf) 0 = _ at h
    rw [meromorphicOrderAt_const] at h
    have hd : (2 : ℤ) ≤ Q.natDegree := by exact_mod_cast hQ
    have hpos : 0 < (1 - (Q.natDegree : ℤ)) * k :=
      mul_pos_of_neg_of_neg (by omega) hk
    split at h
    · exact WithTop.coe_ne_top h.symm
    · exact hpos.ne' (WithTop.coe_injective (show (((1 - (Q.natDegree : ℤ)) * k : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) from h.symm))
  obtain ⟨p, hp, hηtop⟩ := hηzero
  have hzo : 0 ≤ meromorphicOrderAt (z p) 0 := by
    by_contra! hn
    generalize hk : meromorphicOrderAt (z p) 0 = k at hn
    cases k with
    | top => simp at hn
    | coe k =>
      have hkn : k < 0 := WithTop.coe_lt_coe.mp hn
      rw [eta, Ramification.meromorphicOrderAt_differential_of_pole Q hQ
        (hz p) (hx p) (hxtop p) hkn hk] at hp
      have hp' : (0 : ℤ) < (Q.natDegree : ℤ) * k - 1 := by exact_mod_cast hp
      have hn' := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg Q.natDegree) hkn.le
      omega
  have hxo : meromorphicOrderAt (x p) 0 = 0 := by
    by_contra hn
    obtain ⟨Z, hZ, heZ⟩ := (hz p).meromorphicOrderAt_nonneg_iff.mp hzo
    have hQZ : AnalyticAt ℂ (fun s => Q.eval (Z s)) 0 := by
      simpa [Polynomial.aeval_def] using hZ.aeval_polynomial Q
    have he : eta Q (z p) (x p) =ᶠ[𝓝[≠] (0 : ℂ)]
        (logDeriv (x p) - deriv (fun s => Q.eval (Z s))) := by
      filter_upwards [(heZ.fun_comp Q.eval).nhdsNE_deriv] with s hs
      exact congrArg (fun v => logDeriv (x p) s - v) hs
    have hh := Ramification.meromorphicOrderAt_differential_of_x_zero_or_pole
      (hx p) hn (hxtop p) hQZ
    rw [meromorphicOrderAt_congr he, hh] at hp
    exact (not_lt_of_ge (WithTop.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)))
      (show ((0 : ℤ) : WithTop ℤ) < ((-1 : ℤ) : WithTop ℤ) from hp)
  obtain ⟨U, hU, hUi⟩ := hinj p
  exact Ramification.branch_of_meromorphic_chart P Q (hz p) (hx p) hzo hxo hp hηtop
    (hP p) hU hUi

/-- The ratio criterion using a common expression on the regular locus.
The removable global quotient is constructed using `Dense.extend`. -/
theorem exists_branch_of_compact_regular_locus (P : Polynomial (Polynomial ℂ))
    (Q : Polynomial ℂ) (hQ : 2 ≤ Q.natDegree)
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [LocallyConnectedSpace S]
    (param : S → ℂ → S) (param_zero : ∀ p, param p 0 = p)
    (hmap : ∀ p, map (param p) (𝓝 (0 : ℂ)) = 𝓝 p)
    (hmapne : ∀ p, map (param p) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] p)
    (z x : S → ℂ → ℂ) (hz : ∀ p, MeromorphicAt (z p) 0)
    (hx : ∀ p, MeromorphicAt (x p) 0)
    (hxtop : ∀ p, meromorphicOrderAt (x p) 0 ≠ ⊤)
    (hinfty : ∃ p, ∃ k : ℤ, k < 0 ∧ meromorphicOrderAt (z p) 0 = (k : WithTop ℤ))
    (hP : ∀ p, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      P.eval₂ (Polynomial.evalRingHom (z p s)) (x p s) = 0)
    (hinj : ∀ p, ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (z p s, x p s)) (U \ {0}))
    (regular : Set S) (hd : Dense regular)
    (f₀ : S → ℂ)
    (hc : (∀ p, ¬ (0 < meromorphicOrderAt (eta Q (z p) (x p)) 0 ∧
      meromorphicOrderAt (eta Q (z p) (x p)) 0 ≠ ⊤)) → ContinuousOn f₀ regular)
    (hreg : ∀ p, ∀ᶠ s in 𝓝[≠] (0 : ℂ), param p s ∈ regular ∧
      f₀ (param p s) = ratio Q (z p) (x p) s) :
    Nonempty (Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (Polynomial.evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) :=
  exists_branch_of_compact_ratio P Q hQ param param_zero hmap z x hz hx hxtop
    hinfty hP hinj (fun hnone => glue_of_dense_regular_locus param hmapne
      (fun p => ratio Q (z p) (x p)) (fun p => meromorphic_ratio Q (hz p) (hx p))
      (fun p => order_ratio_nonnegative_of_no_finite_zero Q hQ (hz p) (hx p) (hxtop p) (hnone p)) regular hd f₀ (hc hnone) hreg)

end HITW.ReciprocalDifferential
