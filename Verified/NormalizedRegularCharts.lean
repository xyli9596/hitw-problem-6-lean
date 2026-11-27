import Verified.RegularRootRatio
import Mathlib.Analysis.Meromorphic.NormalForm

/-! The regular charts of the algebraic curve, expressed by their neighborhood
filters and the common reciprocal differential. -/

open Filter Polynomial Set Topology
open HITW.ReciprocalDifferential

namespace HITW.RegularAlgebraicCover

private theorem map_eq_of_local_inverse {A B : Type*}
    {f : A → B} {g : B → A} {L : Filter A} {M : Filter B}
    (hf : Tendsto f L M) (hg : Tendsto g M L)
    (hi : f ∘ g =ᶠ[M] id) : map f L = M := by
  apply le_antisymm hf
  calc
    M = map (f ∘ g) M := by rw [map_congr hi, map_id]
    _ = map f (map g M) := map_map.symm
    _ ≤ map f L := map_mono hg

private theorem map_nhds_and_punctured_of_local_inverse {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {g : B → A} {a : A} {b : B}
    (hfa : f a = b) (hgb : g b = a)
    (hf : Tendsto f (𝓝 a) (𝓝 b)) (hg : Tendsto g (𝓝 b) (𝓝 a))
    (hgf : g ∘ f =ᶠ[𝓝 a] id) (hfg : f ∘ g =ᶠ[𝓝 b] id) :
    map f (𝓝 a) = 𝓝 b ∧ map f (𝓝[≠] a) = 𝓝[≠] b := by
  refine ⟨map_eq_of_local_inverse hf hg hfg, map_eq_of_local_inverse (g := g) ?_ ?_ ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨hf.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hgf.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with t ht hta
    intro htb
    apply hta
    exact ht.symm.trans (show g (f t) = a by rw [htb, hgb])
  · refine tendsto_nhdsWithin_iff.mpr ⟨hg.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with t ht htb
    intro hta
    apply htb
    exact ht.symm.trans (show f (g t) = b by rw [hta, hfa])
  · exact hfg.filter_mono nhdsWithin_le_nhds

private theorem analytic_eta (Q : Polynomial ℂ) {z x : ℂ → ℂ}
    (hz : AnalyticAt ℂ z 0) (hx : AnalyticAt ℂ x 0) (hx₀ : x 0 ≠ 0) :
    AnalyticAt ℂ (eta Q z x) 0 := by
  have hQz : AnalyticAt ℂ (fun s => Q.eval (z s)) 0 := by
    simpa [aeval_def] using hz.aeval_polynomial Q
  exact (hx.deriv.div hx hx₀).sub hQz.deriv

private theorem analytic_ratio_of_no_finite_zero (Q : Polynomial ℂ) {z x : ℂ → ℂ}
    (hz : AnalyticAt ℂ z 0) (hx : AnalyticAt ℂ x 0) (hx₀ : x 0 ≠ 0)
    (hn : ¬ (0 < meromorphicOrderAt (eta Q z x) 0 ∧
      meromorphicOrderAt (eta Q z x) 0 ≠ ⊤)) :
    AnalyticAt ℂ (ratio Q z x) 0 := by
  have ha := analytic_eta Q hz hx hx₀
  by_cases ht : meromorphicOrderAt (eta Q z x) 0 = ⊤
  · have he := meromorphicOrderAt_eq_top_iff.mp ht
    have hc₀ : eta Q z x 0 = 0 :=
      tendsto_nhds_unique_of_eventuallyEq ha.continuousAt.continuousWithinAt.tendsto
        tendsto_const_nhds he
    have hfull := eventuallyEq_nhds_of_eventuallyEq_nhdsNE he hc₀
    refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [hfull] with t ht
    simp [ratio, ht]
  · have hzero : meromorphicOrderAt (eta Q z x) 0 = 0 :=
      le_antisymm (le_of_not_gt fun hp => hn ⟨hp, ht⟩) ha.meromorphicOrderAt_nonneg
    exact hz.deriv.div ha (ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hzero)

/-- The local graph description of the regular root space, with one
reciprocal differential function shared by all charts. -/
structure RegularRatioCharts (P : Polynomial (Polynomial ℂ)) (H : Polynomial (RatFunc ℂ))
    (S : Finset ℂ) (Q : Polynomial ℂ) where
  r : rootSpace H S → ℂ
  param : rootSpace H S → ℂ → rootSpace H S
  z : rootSpace H S → ℂ → ℂ
  x : rootSpace H S → ℂ → ℂ
  param_zero : ∀ p, param p 0 = p
  map_nhds : ∀ p, map (param p) (𝓝 (0 : ℂ)) = 𝓝 p
  map_punctured : ∀ p, map (param p) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] p
  coord : ∀ p, ∀ᶠ s in 𝓝 (0 : ℂ), (param p s).val = (x p s, z p s)
  z_eq : ∀ p s, z p s = p.val.2 + s
  locallyConnected : LocallyConnectedSpace (rootSpace H S)
  analytic_z : ∀ p, AnalyticAt ℂ (z p) 0
  analytic_x : ∀ p, AnalyticAt ℂ (x p) 0
  x_nonzero : ∀ p, x p 0 ≠ 0
  equation : ∀ p, ∀ᶠ s in 𝓝 (0 : ℂ),
    P.eval₂ (evalRingHom (z p s)) (x p s) = 0
  injective : ∀ p, Function.Injective (fun s => (z p s, x p s))
  identifies_ratio : ∀ p,
    (r ∘ param p) =ᶠ[𝓝 (0 : ℂ)] ratio Q (z p) (x p)
  ratio_of_local_coordinates : ∀ (p : rootSpace H S) {Z X : ℂ → ℂ} {s : ℂ},
    Z s = p.val.2 → X s = p.val.1 → DifferentiableAt ℂ Z s → ContinuousAt X s →
    deriv Z s ≠ 0 → (∀ᶠ t in 𝓝 s, (fiber (Z t) H).eval (X t) = 0) →
    r p = ratio Q Z X s
  continuous_of_no_finite_zero : (∀ p, ¬ (0 < meromorphicOrderAt (eta Q (z p) (x p)) 0 ∧
    meromorphicOrderAt (eta Q (z p) (x p)) 0 ≠ ⊤)) → Continuous r

theorem exists_regular_ratio_charts (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (S : Finset ℂ) (Q : Polynomial ℂ)
    (hreg : ∀ w ∉ S, (∀ i, (H.coeff i).denom.eval w ≠ 0) ∧
      (fiber w H).Separable ∧ (fiber w H).coeff 0 ≠ 0 ∧
      fiber w H ∣ P.map (evalRingHom w)) :
    Nonempty (RegularRatioCharts P H S Q) := by
  classical
  obtain ⟨r, hrs⟩ := exists_regular_ratio H S (fun w hw =>
    ⟨(hreg w hw).1, (hreg w hw).2.1⟩) Q
  choose g hg hgA hgU hrg hrcoords using hrs
  let z (p : rootSpace H S) (s : ℂ) := p.val.2 + s
  let x (p : rootSpace H S) (s : ℂ) := g p (z p s)
  have hz₀ (p : rootSpace H S) : z p 0 = p.val.2 := by simp [z]
  have hx₀ (p : rootSpace H S) : x p 0 = p.val.1 := by simp [x, hz₀, hg]
  have hz (p : rootSpace H S) : AnalyticAt ℂ (z p) 0 :=
    analyticAt_const.add analyticAt_id
  have hgAt (p : rootSpace H S) : AnalyticAt ℂ (g p) (z p 0) := by
    rw [hz₀]
    exact hgA p
  have hx (p : rootSpace H S) : AnalyticAt ℂ (x p) 0 :=
    (hgAt p).comp (hz p)
  have hpair (p : rootSpace H S) :
      Tendsto (fun s => (x p s, z p s)) (𝓝 (0 : ℂ)) (𝓝 p.val) := by
    simpa only [hx₀, hz₀, Prod.mk.eta] using
      ((hx p).continuousAt.prodMk (hz p).continuousAt).tendsto
  have hvalid (p : rootSpace H S) :
      ∀ᶠ s in 𝓝 (0 : ℂ), (x p s, z p s) ∈ rootSpace H S := by
    have hS : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
    have hv : ∀ᶠ s in 𝓝 (0 : ℂ), z p s ∉ S := by
      have he : ∀ᶠ w in 𝓝 (z p 0), w ∉ S := by
        rw [hz₀]
        exact hS.mem_nhds p.property.1
      exact (hz p).continuousAt.tendsto.eventually he
    filter_upwards [hv, (hpair p).eventually (hgU p)] with s hs h
    exact ⟨hs, h.mpr rfl⟩
  let param (p : rootSpace H S) (s : ℂ) : rootSpace H S :=
    if h : (x p s, z p s) ∈ rootSpace H S then ⟨(x p s, z p s), h⟩ else p
  have hparam₀ (p : rootSpace H S) : param p 0 = p := by
    simp [param, hx₀, hz₀, p.property]
  have hcoord (p : rootSpace H S) :
      ∀ᶠ s in 𝓝 (0 : ℂ), (param p s).val = (x p s, z p s) :=
    (hvalid p).mono fun s hs => by simp [param, hs]
  have hparam (p : rootSpace H S) : Tendsto (param p) (𝓝 (0 : ℂ)) (𝓝 p) :=
    tendsto_subtype_rng.mpr ((hpair p).congr'
      (show (Subtype.val ∘ param p) =ᶠ[𝓝 (0 : ℂ)] fun s => (x p s, z p s) from
        hcoord p).symm)
  have hmaps (p : rootSpace H S) :
      map (param p) (𝓝 (0 : ℂ)) = 𝓝 p ∧ map (param p) (𝓝[≠] (0 : ℂ)) = 𝓝[≠] p := by
    let inv (q : rootSpace H S) := q.val.2 - p.val.2
    have hinv₀ : inv p = 0 := sub_self _
    have hinv : Tendsto inv (𝓝 p) (𝓝 (0 : ℂ)) := by
      rw [← hinv₀]
      exact ((continuous_snd.comp continuous_subtype_val).sub continuous_const).continuousAt
    refine map_nhds_and_punctured_of_local_inverse (hparam₀ p) hinv₀ (hparam p) hinv ?_ ?_
    · filter_upwards [hcoord p] with s hs
      change (param p s).val.2 - p.val.2 = s
      rw [hs]
      exact add_sub_cancel_left _ _
    · filter_upwards [continuous_subtype_val.continuousAt.eventually (hgU p)] with q hq
      have hbase : z p (inv q) = q.val.2 := by simp [z, inv]
      have hroot : x p (inv q) = q.val.1 := by
        change g p (z p (inv q)) = _
        rw [hbase]
        exact (hq.mp q.property.2).symm
      simp [param, hbase, hroot, q.property]
  have hxn (p : rootSpace H S) : x p 0 ≠ 0 := by
    rw [hx₀]
    intro h
    have hr := p.property.2
    rw [h, ← coeff_zero_eq_eval_zero] at hr
    exact (hreg _ p.property.1).2.2.1 hr
  have hrid (p : rootSpace H S) : r ∘ param p =ᶠ[𝓝 (0 : ℂ)] ratio Q (z p) (x p) := by
    have hgAnalytic : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ (g p) (z p s) := by
      exact (hz p).continuousAt.tendsto.eventually (hgAt p).eventually_analyticAt
    filter_upwards [(hparam p).eventually (hrg p), hcoord p, hgAnalytic] with s he hs ha
    have hd : HasDerivAt (z p) 1 s := by
      simpa [z] using (hasDerivAt_id s).const_add p.val.2
    exact (he.trans (by rw [hs])).trans
      (ratio_eq_of_analytic_graph Q hd.differentiableAt ha.differentiableAt
        EventuallyEq.rfl (by rw [hd.deriv]; exact one_ne_zero)).symm
  refine ⟨{
    r := r
    param := param
    z := z
    x := x
    param_zero := hparam₀
    map_nhds := fun p => (hmaps p).1
    map_punctured := fun p => (hmaps p).2
    coord := hcoord
    z_eq := fun _ _ => rfl
    locallyConnected := ?_
    analytic_z := hz
    analytic_x := hx
    x_nonzero := hxn
    equation := ?_
    injective := ?_
    identifies_ratio := hrid
    ratio_of_local_coordinates := hrcoords
    continuous_of_no_finite_zero := ?_ }⟩
  · rw [locallyConnectedSpace_iff_connected_subsets]
    intro p V hV
    have he : ∀ᶠ s in 𝓝 (0 : ℂ), param p s ∈ V ∧
        (x p s, z p s) ∈ rootSpace H S ∧ AnalyticAt ℂ (g p) (z p s) := by
      exact ((hparam p).eventually hV).and ((hvalid p).and
        ((hz p).continuousAt.tendsto.eventually (hgAt p).eventually_analyticAt))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp he
    have hcont : ContinuousOn (param p) (Metric.ball 0 ε) := by
      intro s hs
      have hz' : ContinuousAt (z p) s :=
        (continuous_const.add continuous_id).continuousAt
      have hx' : ContinuousAt (x p) s :=
        (hsub hs).2.2.continuousAt.comp hz'
      rw [ContinuousWithinAt, tendsto_subtype_rng]
      have hEq : Set.EqOn (Subtype.val ∘ param p) (fun t => (x p t, z p t))
          (Metric.ball 0 ε) := fun t ht => by simp [param, (hsub ht).2.1]
      change Tendsto (Subtype.val ∘ param p) _ (𝓝 ((Subtype.val ∘ param p) s))
      rw [hEq hs]
      exact (hx'.prodMk hz').continuousWithinAt.tendsto.congr'
        (hEq.eventuallyEq_nhdsWithin.symm)
    refine ⟨param p '' Metric.ball 0 ε, ?_, (convex_ball 0 ε).isPreconnected.image _ hcont, ?_⟩
    · rw [← (hmaps p).1]
      exact mem_map.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hε)
        (fun s hs => ⟨s, hs, rfl⟩))
    · rintro _ ⟨s, hs, rfl⟩
      exact (hsub hs).1
  · intro p
    filter_upwards [hvalid p] with s hs
    obtain ⟨J, hJ⟩ := (hreg _ hs.1).2.2.2
    have he : (P.map (evalRingHom (z p s))).eval (x p s) = 0 := by
      rw [hJ, eval_mul, hs.2, zero_mul]
    simpa only [eval_map] using he
  · intro p s t h
    exact add_left_cancel (congrArg Prod.fst h)
  · intro hn
    rw [continuous_iff_continuousAt]
    intro p
    have ha := analytic_ratio_of_no_finite_zero Q (hz p) (hx p) (hxn p) (hn p)
    have he := (hrid p).self_of_nhds
    change r (param p 0) = ratio Q (z p) (x p) 0 at he
    rw [hparam₀] at he
    change map r (𝓝 p) ≤ 𝓝 (r p)
    rw [← (hmaps p).1, Filter.map_map, he]
    exact ha.continuousAt.tendsto.congr' (hrid p).symm

end HITW.RegularAlgebraicCover
