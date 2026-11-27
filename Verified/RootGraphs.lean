import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! The analytic limit of finitely many root branches. In the zero-persistence
step, Cauchy's estimate applied to the reciprocal suffices. -/

open Set Filter Metric Topology
namespace HITW.RootGraphs

/-- A zero at the center of a disk persists under uniform holomorphic
approximation when the limit has no zero on the boundary circle. -/
theorem eventually_exists_zero_closedBall {ι : Type*} {l : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hF : ∀ᶠ n in l, DifferentiableOn ℂ (F n) (closedBall c r))
    (hf : ContinuousOn f (closedBall c r)) (hc : f c = 0)
    (hbd : ∀ z ∈ sphere c r, f z ≠ 0)
    (hu : TendstoUniformlyOn F f l (closedBall c r)) :
    ∀ᶠ n in l, ∃ z ∈ closedBall c r, F n z = 0 := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hf.norm.mono sphere_subset_closedBall)
  have hp := norm_pos_iff.mpr (hbd w hw)
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hu (‖f w‖ / 2) (by positivity)]
    with n hn hclose
  by_contra! hnonzero
  have hcenter : ‖F n c‖ < ‖f w‖ / 2 := by
    simpa [dist_eq_norm, hc, norm_sub_rev] using hclose c (mem_closedBall_self hr.le)
  have hb (z : ℂ) (hz : z ∈ sphere c r) : ‖f w‖ / 2 ≤ ‖F n z‖ := by
    have hh := hclose z (sphere_subset_closedBall hz)
    have hm : ‖f w‖ ≤ ‖f z‖ := hmin hz
    have ht := norm_sub_norm_le (f z) (F n z)
    rw [dist_eq_norm] at hh
    have hh' : ‖f z - F n z‖ < ‖f w‖ / 2 := by
      simpa [norm_sub_rev] using hh
    linarith
  have hinv : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball c r) := by
    refine ⟨(hn.mono ball_subset_closedBall).inv (fun z hz => hnonzero z (ball_subset_closedBall hz)), ?_⟩
    rw [closure_ball c hr.ne']
    exact hn.continuousOn.inv₀ hnonzero
  have hbound (z : ℂ) (hz : z ∈ sphere c r) : ‖(F n z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (by positivity) (hb z hz)
  have hctr : ‖(F n c)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 hr hinv hbound
  rw [norm_inv] at hctr
  have hcp := norm_pos_iff.mpr (hnonzero c (mem_closedBall_self hr.le))
  exact (not_le_of_gt (inv_strictAnti₀ hcp hcenter)) hctr

section Montel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem equicontinuous_of_uniform_bound {V : Set ℂ} (hV : IsOpen V)
    {F : ℕ → ℂ → E} (hF : ∀ n, DifferentiableOn ℂ (F n) V) (C : ℝ)
    (hC : ∀ n x, x ∈ V → ‖F n x‖ ≤ C) :
    Equicontinuous (fun n (x : V) => F n x) := by
  intro x
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds x.2)
  have hinner : closedBall (x : ℂ) (r / 2) ⊆ V :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  have hderiv (n : ℕ) {y : ℂ} (hy : y ∈ closedBall (x : ℂ) (r / 2)) :
      ‖deriv (F n) y‖ ≤ max C 1 / (r / 2) := by
    have hs : closedBall y (r / 2) ⊆ V := by
      apply Subset.trans _ hball
      intro z hz
      apply mem_closedBall.mpr
      calc
        dist z (x : ℂ) ≤ dist z y + dist y (x : ℂ) := dist_triangle _ _ _
        _ ≤ r := by linarith [mem_closedBall.mp hz, mem_closedBall.mp hy]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      ((hF n).diffContOnCl_ball hs) (fun z hz => (hC n z (hs (sphere_subset_closedBall hz))).trans (le_max_left _ _))
  let M := max C 1 / (r / 2)
  have hM : 0 < M := div_pos (zero_lt_one.trans_le (le_max_right _ _)) (by positivity)
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  refine ⟨min (r / 2) (ε / M), lt_min (by positivity) (div_pos hε hM), ?_⟩
  intro y hy n
  have hδ := lt_min_iff.mp hy
  have hx' : (x : ℂ) ∈ closedBall (x : ℂ) (r / 2) := mem_closedBall_self (by positivity)
  have hy' : (y : ℂ) ∈ closedBall (x : ℂ) (r / 2) := mem_closedBall.mpr hδ.1.le
  have hdiff (z : ℂ) (hz : z ∈ closedBall (x : ℂ) (r / 2)) :=
    (hF n).differentiableAt (hV.mem_nhds (hinner hz))
  have hdist : dist (F n x) (F n y) ≤ M * dist y x := by
    change dist (F n (x : ℂ)) (F n (y : ℂ)) ≤ M * dist (y : ℂ) (x : ℂ)
    rw [dist_comm (F n (x : ℂ)) (F n (y : ℂ)), dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (x : ℂ) (r / 2)).norm_image_sub_le_of_norm_deriv_le
        hdiff (fun _ hz => hderiv n hz) hx' hy'
  refine hdist.trans_lt ?_
  have hm := (lt_div_iff₀ hM).mp hδ.2
  rwa [mul_comm]

/-- The bounded case of Montel's selection theorem. Cauchy's estimate yields
equicontinuity, then Mathlib's Arzelà–Ascoli supplies sequential compactness.
The compact-open argument follows the mathematical approach of the Tau Ceti
contributors in `Analysis.Complex.Conformal.Montel` (Apache 2.0). -/
theorem bounded_montel [ProperSpace E] {V : Set ℂ} (hV : IsOpen V)
    {F : ℕ → ℂ → E} (hF : ∀ n, DifferentiableOn ℂ (F n) V) (C : ℝ)
    (hC : ∀ n x, x ∈ V → ‖F n x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → E), StrictMono φ ∧ DifferentiableOn ℂ g V ∧
      TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop V := by
  classical
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let f : ℕ → C(V, E) := fun n =>
    ⟨fun z => F n z, (hF n).continuousOn.domRestrict⟩
  let e : C(V, E) → (V → E) := DFunLike.coe
  have hclosed : IsClosedEmbedding (UniformOnFun.ofFun {K : Set V | IsCompact K} ∘ e) := by
    change IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := V) (β := E))
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have heq : Equicontinuous (e ∘ (Subtype.val : range f → C(V, E))) := by
    have hbase := equicontinuous_of_uniform_bound hV hF C hC
    choose σ hσ using fun u : ↥(range f) => u.2
    have he : e ∘ (Subtype.val : range f → C(V, E)) =
        (fun n (x : V) => F n x) ∘ σ := by
      funext u
      change e u.1 = e (f (σ u))
      rw [hσ]
    rw [he]
    exact hbase.comp σ
  have hk : IsCompact (closure (range f)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK)
      hclosed (fun K _ => heq.equicontinuousOn K) ?_
    intro K _ x _
    refine ⟨closedBall 0 C, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨n, rfl⟩
    change F n (x : ℂ) ∈ closedBall 0 C
    rw [mem_closedBall, dist_zero_right]
    exact hC n x x.2
  obtain ⟨a, _, φ, hφ, hconv⟩ := hk.tendsto_subseq (x := f) fun n =>
    subset_closure (mem_range_self n)
  let g : ℂ → E := fun z => if hz : z ∈ V then a ⟨z, hz⟩ else 0
  have hg : g ∘ (Subtype.val : V → ℂ) = fun z : V => a z := by
    funext z
    simp [g, z.2]
  have hgu : TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop V := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hg]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hconv
  exact ⟨φ, g, hφ, hgu.differentiableOn (.of_forall fun n => hF (φ n)) hV, hgu⟩

end Montel

/-- A finite family of root graphs whose values converge pointwise cannot
miss a zero of the locally uniform holomorphic limit. -/
theorem covers_zeros_of_pointwise_limits {m : ℕ} {U V : Set ℂ}
    {F : ℕ → ℂ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hU : IsOpen U) (root : ℕ → Fin m → ℂ → ℂ) (g : Fin m → ℂ → ℂ)
    (hcover : ∀ n z, z ∈ U → ∀ w ∈ V, F n z w = 0 → ∃ j, z = root n j w)
    (hroot : ∀ j w, w ∈ V → Tendsto (fun n => root n j w) atTop (𝓝 (g j w)))
    (hF : ∀ n w, w ∈ V → DifferentiableOn ℂ (fun z => F n z w) U)
    (hf : ∀ w ∈ V, AnalyticOnNhd ℂ (fun z => f z w) univ)
    (hnz : ∀ w ∈ V, (fun z => f z w) ≠ 0)
    (hlim : ∀ w ∈ V, TendstoLocallyUniformlyOn (fun n z => F n z w) (fun z => f z w) atTop U) :
    ∀ z ∈ U, ∀ w ∈ V, f z w = 0 → ∃ j, z = g j w := by
  intro z hz w hw hzero
  by_contra! hmiss
  let Z : Set ℂ := range fun j => g j w
  have hz' : z ∈ U \ Z := ⟨hz, fun ⟨j, hj⟩ => hmiss j hj.symm⟩
  have hnhd : ∀ᶠ x in 𝓝 z, x ∈ U \ Z :=
    (hU.sdiff (finite_range (fun j => g j w)).isClosed).mem_nhds hz' 
  have hnot : ¬ ∀ᶠ x in 𝓝 z, f x w = 0 := by
    intro hv
    have he := (hf w hw).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) hv
    exact hnz w hw (funext fun x => he (mem_univ x))
  have hpunct := ((hf w hw) z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot
  have hev : ∀ᶠ x in 𝓝 z, x ≠ z → f x w ≠ 0 := by
    simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hpunct
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hnhd.and hev)
  have hsubU : closedBall z r ⊆ U := fun x hx => (hsub hx).1.1
  have hbd (x : ℂ) (hx : x ∈ sphere z r) : f x w ≠ 0 := by
    apply (hsub (sphere_subset_closedBall hx)).2
    intro he
    subst x
    have h := mem_sphere.mp hx
    rw [dist_self] at h
    exact hr.ne h
  have hroots : ∀ᶠ n in atTop, ∃ x ∈ closedBall z r, F n x w = 0 :=
    eventually_exists_zero_closedBall hr (.of_forall fun n => (hF n w hw).mono hsubU)
      ((hf w hw).continuousOn.mono (subset_univ _)) hzero hbd
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hlim w hw)
        (closedBall z r) hsubU (isCompact_closedBall _ _))
  have havoid : ∀ᶠ n in atTop, ∀ j, root n j w ∉ closedBall z r := by
    apply Filter.eventually_all.mpr
    intro j
    have hg : g j w ∉ closedBall z r := fun h =>
      (hsub h).1.2 (mem_range_self j)
    exact (hroot j w hw) (isClosed_closedBall.isOpen_compl.mem_nhds hg)
  obtain ⟨n, ⟨x, hx, hxn⟩, hn⟩ := (hroots.and havoid).exists
  obtain ⟨j, hj⟩ := hcover n x (hsubU hx) w hw hxn
  exact hn j (hj ▸ hx)

/-- Montel selection applied simultaneously to the finite family of
holomorphic root branches, followed by persistence of every limit zero. -/
theorem exists_limit_graphs {m : ℕ} {U V : Set ℂ}
    {F : ℕ → ℂ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (root : ℕ → Fin m → ℂ → ℂ)
    (hroot : ∀ n j, AnalyticOnNhd ℂ (root n j) V)
    (hbound : ∃ C : ℝ, ∀ n j w, w ∈ V → ‖root n j w‖ ≤ C)
    (hcover : ∀ n z, z ∈ U → ∀ w ∈ V, F n z w = 0 → ∃ j, z = root n j w)
    (hF : ∀ n w, w ∈ V → DifferentiableOn ℂ (fun z => F n z w) U)
    (hf : ∀ w ∈ V, AnalyticOnNhd ℂ (fun z => f z w) univ)
    (hnz : ∀ w ∈ V, (fun z => f z w) ≠ 0)
    (hlim : ∀ w ∈ V, TendstoLocallyUniformlyOn (fun n z => F n z w) (fun z => f z w) atTop U) :
    ∃ g : Fin m → ℂ → ℂ, (∀ j, AnalyticOnNhd ℂ (g j) V) ∧
      (∀ z ∈ U, ∀ w ∈ V, f z w = 0 → ∃ j, z = g j w) := by
  let R : ℕ → ℂ → Fin m → ℂ := fun n w j => root n j w
  have hR (n : ℕ) : DifferentiableOn ℂ (R n) V :=
    differentiableOn_pi.mpr (fun j => (hroot n j).differentiableOn)
  obtain ⟨C, hC⟩ := hbound
  have hRC (n : ℕ) (w : ℂ) (hw : w ∈ V) : ‖R n w‖ ≤ max C 0 :=
    pi_norm_le_iff_of_nonneg (le_max_right C 0) |>.mpr (fun j => (hC n j w hw).trans (le_max_left _ _))
  obtain ⟨φ, G, hφ, hG, hGu⟩ := bounded_montel hV hR (max C 0) hRC
  let g : Fin m → ℂ → ℂ := fun j w => G w j
  refine ⟨g, fun j => (differentiableOn_pi.mp hG j).analyticOnNhd hV, ?_⟩
  refine covers_zeros_of_pointwise_limits (F := fun n => F (φ n)) (f := f)
    hU (fun n => root (φ n)) g (fun n => hcover (φ n)) ?_ (fun n => hF (φ n)) hf hnz ?_
  · intro j w hw
    have hEval : Continuous (fun v : Fin m → ℂ => v j) := continuous_apply j
    exact hEval.continuousAt.tendsto.comp (hGu.tendsto_at (a := w) hw)
  · intro w hw
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
    intro K hKU hK
    have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hlim w hw) K hKU hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hh ε hε)

end HITW.RootGraphs
