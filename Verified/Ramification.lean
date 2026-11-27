import Verified.BranchContradiction
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Local analytic ramification in the last step of Section 3. -/

open Filter Set
open scoped Topology BigOperators

namespace HITW.Ramification

/-- A finite-order zero can be written as a power of a local coordinate. -/
theorem exists_local_power_coordinate {w : ℂ → ℂ} {n : ℕ}
    (hw : AnalyticAt ℂ w 0) (hn : 0 < n)
    (hord : analyticOrderAt (fun s => w s - w 0) 0 = (n : ℕ∞)) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧ deriv φ 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, w s - w 0 = φ s ^ n := by
  have hwsub : AnalyticAt ℂ (fun s => w s - w 0) 0 :=
    hw.sub analyticAt_const
  obtain ⟨u, hu, hu₀, hwu⟩ := hwsub.analyticOrderAt_eq_natCast.mp hord
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) hn
  have hane : a ≠ 0 := by
    intro h
    apply hu₀
    rw [← ha, h, zero_pow hn.ne']
  let p : ℂ → ℂ := fun s => s ^ n
  have hp : AnalyticAt ℂ p a := analyticAt_id.pow _
  have hpder : deriv p a ≠ 0 := by
    rw [(hasDerivAt_pow n a).deriv]
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hane)
  let r := hp.hasStrictDerivAt.localInverse _ _ _ hpder
  have hr : AnalyticAt ℂ r (u 0) := by
    change p a = u 0 at ha
    rw [← ha]
    exact hp.analyticAt_localInverse hpder
  have hr₀ : r (u 0) = a := by
    change p a = u 0 at ha
    rw [← ha]
    exact (hp.hasStrictDerivAt.eventually_left_inverse hpder).self_of_nhds
  have hroot : ∀ᶠ y in 𝓝 (u 0), r y ^ n = y := by
    change p a = u 0 at ha
    rw [← ha]
    exact hp.hasStrictDerivAt.eventually_right_inverse hpder
  let v := r ∘ u
  have hv : AnalyticAt ℂ v 0 := hr.comp hu
  let φ : ℂ → ℂ := fun s => s * v s
  refine ⟨φ, analyticAt_id.mul hv, by simp [φ], ?_, ?_⟩
  · have hφ : HasDerivAt φ (v 0) 0 := by
      change HasDerivAt (id * v) (v 0) 0
      simpa using (hasDerivAt_id (0 : ℂ)).mul hv.differentiableAt.hasDerivAt
    rw [hφ.deriv]
    change r (u 0) ≠ 0
    exact fun h => hane (hr₀.symm.trans h)
  · filter_upwards [hwu, hu.continuousAt.tendsto.eventually hroot] with s hs ht
    simpa [φ, v, mul_pow, ht, smul_eq_mul] using hs

/-- Arbitrarily close to a ramification point, two distinct noncenter
parameters have equal images away from the critical value. -/
theorem exists_distinct_preimages_of_order {w : ℂ → ℂ} {n : ℕ}
    (hw : AnalyticAt ℂ w 0) (hn : 2 ≤ n)
    (hord : analyticOrderAt (fun s => w s - w 0) 0 = (n : ℕ∞))
    {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) :
    ∃ s₁ ∈ U, ∃ s₂ ∈ U,
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁ ≠ s₂ ∧ w s₁ = w s₂ ∧ w s₁ ≠ w 0 := by
  have hnpos : 0 < n := by omega
  obtain ⟨φ, hφ, hφ₀, hφder, hpow⟩ := exists_local_power_coordinate hw hnpos hord
  let ψ := hφ.hasStrictDerivAt.localInverse _ _ _ hφder
  have hψ₀ : ψ 0 = 0 := by
    have hleft : ψ (φ 0) = 0 :=
      (hφ.hasStrictDerivAt.eventually_left_inverse hφder).self_of_nhds
    simpa only [hφ₀] using hleft
  have hψ : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have hc : Tendsto ψ (𝓝 (φ 0)) (𝓝 (ψ (φ 0))) :=
      (hφ.analyticAt_localInverse hφder).continuousAt.tendsto
    simpa only [hφ₀, hψ₀] using hc
  have hinv : ∀ᶠ y in 𝓝 0, φ (ψ y) = y := by
    rw [← hφ₀]
    exact hφ.hasStrictDerivAt.eventually_right_inverse hφder
  have hvalid : ∀ᶠ y in 𝓝 0, ψ y ∈ U ∧ φ (ψ y) = y ∧ w (ψ y) - w 0 = y ^ n := by
    filter_upwards [hψ hU, hinv, hψ.eventually hpow] with y hy hi hp
    exact ⟨hy, hi, hp.trans (congrArg (· ^ n) hi)⟩
  let _ : NeZero (n : ℂ) := ⟨by exact_mod_cast hnpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  have hζ₁ : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζ₀ : ζ ≠ 0 := by
    intro h
    have hz := hζ.pow_eq_one
    rw [h, zero_pow hnpos.ne'] at hz
    exact zero_ne_one hz
  have hrot : Tendsto (fun y : ℂ => ζ * y) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℂ => ζ * y) 0 :=
      continuousAt_const.mul continuousAt_id
    simpa only [mul_zero] using hc.tendsto
  have hboth := (hvalid.and (hrot.eventually hvalid)).filter_mono
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  obtain ⟨y, ⟨⟨hyU, hyφ, hyp⟩, ⟨hy'U, hy'φ, hy'p⟩⟩, hyn⟩ :=
    (hboth.and eventually_mem_nhdsWithin).exists
  have hyn' : y ≠ 0 := hyn
  have hy₂n : ζ * y ≠ 0 := mul_ne_zero hζ₀ hyn'
  have hy_ne : y ≠ ζ * y := by
    intro h
    apply hζ₁
    apply mul_right_cancel₀ hyn'
    simpa only [one_mul] using h.symm
  have hψn {t : ℂ} (ht : t ≠ 0) (h : φ (ψ t) = t) : ψ t ≠ 0 := by
    intro ht₀
    apply ht
    rw [ht₀, hφ₀] at h
    exact h.symm
  refine ⟨ψ y, hyU, ψ (ζ * y), hy'U, hψn hyn' hyφ, hψn hy₂n hy'φ, ?_, ?_, ?_⟩
  · intro he
    apply hy_ne
    calc
      y = φ (ψ y) := hyφ.symm
      _ = φ (ψ (ζ * y)) := congrArg φ he
      _ = ζ * y := hy'φ
  · have he : w (ψ y) - w 0 = w (ψ (ζ * y)) - w 0 := by
      rw [hyp, hy'p, mul_pow, hζ.pow_eq_one, one_mul]
    exact sub_left_injective he
  · intro he
    rw [he, sub_self] at hyp
    exact (pow_ne_zero n hyn') hyp.symm

/-- In a chart where `x` is holomorphic and nonzero, the local differential
`dx/x - dq` determines the ramification order of `x exp(-q)`. -/
theorem analyticOrderAt_sub_eq_logDeriv_add_one {x q : ℂ → ℂ}
    (hx : AnalyticAt ℂ x 0) (hq : AnalyticAt ℂ q 0) (hx₀ : x 0 ≠ 0) :
    let w := fun s => x s * Complex.exp (-q s)
    analyticOrderAt (fun s => w s - w 0) 0 =
      analyticOrderAt (logDeriv x - deriv q) 0 + 1 := by
  let w := fun s => x s * Complex.exp (-q s)
  have hw : AnalyticAt ℂ w 0 := hx.mul hq.neg.cexp'
  have hw₀ : w 0 ≠ 0 := mul_ne_zero hx₀ (Complex.exp_ne_zero _)
  have hη : AnalyticAt ℂ (logDeriv x - deriv q) 0 :=
    (hx.deriv.div hx hx₀).sub hq.deriv
  have hd : deriv w =ᶠ[𝓝 0] w * (logDeriv x - deriv q) := by
    filter_upwards [hx.eventually_analyticAt, hq.eventually_analyticAt,
      hx.continuousAt.eventually_ne hx₀] with s hxs hqs hne
    change deriv w s = w s * (deriv x s / x s - deriv q s)
    have h := hxs.differentiableAt.hasDerivAt.fun_mul
      hqs.differentiableAt.hasDerivAt.neg.cexp
    change HasDerivAt w _ s at h
    rw [h.deriv]
    dsimp [w]
    field_simp
    ring
  change analyticOrderAt (fun s => w s - w 0) 0 = _
  rw [← hw.analyticOrderAt_deriv_add_one, analyticOrderAt_congr hd,
    analyticOrderAt_mul hw hη, hw.analyticOrderAt_eq_zero.mpr hw₀, zero_add]

/-- The local chart step in the branching lemma, after finding a zero of
`dx/x - d(Q ∘ z)` with `x(0) ≠ 0` and with nonzero differential germ.

`hP` is the local equation of the algebraic curve, and `hi` says that the
chart parametrizes it injectively off the center. -/
theorem exists_ramified_edge_germ_of_chart
    (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ) {z x : ℂ → ℂ}
    (hz : AnalyticAt ℂ z 0) (hx : AnalyticAt ℂ x 0) (hx₀ : x 0 ≠ 0)
    (hP : ∀ᶠ s in 𝓝 0, P.eval₂ (Polynomial.evalRingHom (z s)) (x s) = 0)
    (hη₀ : (logDeriv x - deriv (fun s => Q.eval (z s))) 0 = 0)
    (hηne : ¬ ∀ᶠ s in 𝓝 0, (logDeriv x - deriv (fun s => Q.eval (z s))) s = 0)
    {U : Set ℂ} (hi : Set.InjOn (fun s => (z s, x s)) (U \ {0})) :
    ∃ (w : ℂ → ℂ) (n : ℕ), AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ 2 ≤ n ∧
      analyticOrderAt (fun s => w s - w 0) 0 = (n : ℕ∞) ∧
      (∀ᶠ s in 𝓝 0, P.eval₂ (Polynomial.evalRingHom (z s))
        (w s * Complex.exp (Q.eval (z s))) = 0) ∧
      Set.InjOn (fun s => (z s, w s)) (U \ {0}) := by
  let q := fun s => Q.eval (z s)
  let w := fun s => x s * Complex.exp (-q s)
  have hq : AnalyticAt ℂ q 0 := by
    simpa [q, Polynomial.aeval_def] using hz.aeval_polynomial Q
  have hw : AnalyticAt ℂ w 0 := hx.mul hq.neg.cexp'
  have hw₀ : w 0 ≠ 0 := mul_ne_zero hx₀ (Complex.exp_ne_zero _)
  let η := logDeriv x - deriv q
  have hη : AnalyticAt ℂ η 0 := (hx.deriv.div hx hx₀).sub hq.deriv
  have hηnt : analyticOrderAt η 0 ≠ ⊤ := mt analyticOrderAt_eq_top.mp hηne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hηnt
  have hk₀ : k ≠ 0 := by
    intro h
    have hne := hη.analyticOrderAt_eq_zero.mp (hk.symm.trans (by simp [h]))
    exact hne hη₀
  have hword : analyticOrderAt (fun s => w s - w 0) 0 = ((k + 1 : ℕ) : ℕ∞) := by
    have ho := analyticOrderAt_sub_eq_logDeriv_add_one hx hq hx₀
    change analyticOrderAt (fun s => w s - w 0) 0 = analyticOrderAt η 0 + 1 at ho
    rw [ho, ← hk]
    norm_cast
  have hxw (s : ℂ) : w s * Complex.exp (Q.eval (z s)) = x s := by
    change (x s * Complex.exp (-q s)) * Complex.exp (q s) = x s
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  refine ⟨w, k + 1, hw, hw₀, by omega, hword, ?_, ?_⟩
  · simpa only [hxw] using hP
  · intro s hs t ht he
    have hzst : z s = z t := congrArg Prod.fst he
    have hwst : w s = w t := congrArg Prod.snd he
    apply hi hs ht
    apply Prod.ext hzst
    change x s = x t
    rw [← hxw s, ← hxw t, hzst, hwst]

/-- Bundle the chart calculation in precisely the branch interface used by
the analytic-graph contradiction. -/
theorem branch_of_chart (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
    {z x : ℂ → ℂ}
    (hz : AnalyticAt ℂ z 0) (hx : AnalyticAt ℂ x 0) (hx₀ : x 0 ≠ 0)
    (hP : ∀ᶠ s in 𝓝 0, P.eval₂ (Polynomial.evalRingHom (z s)) (x s) = 0)
    (hη₀ : (logDeriv x - deriv (fun s => Q.eval (z s))) 0 = 0)
    (hηne : ¬ ∀ᶠ s in 𝓝 0, (logDeriv x - deriv (fun s => Q.eval (z s))) s = 0)
    {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) (hi : Set.InjOn (fun s => (z s, x s)) (U \ {0})) :
    Nonempty (Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (Polynomial.evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  obtain ⟨w, n, hw, hw₀, hn, ho, hzero, hinj⟩ :=
    exists_ramified_edge_germ_of_chart P Q hz hx hx₀ hP hη₀ hηne hi
  exact ⟨⟨z, w, hz, hw, hw₀, hzero, ⟨U, hU, hinj⟩, n, hn, ho⟩⟩

/-- Local finite analytic graphs cannot contain a branch from the ramification lemma. -/
theorem not_localGraphs_of_branch {F : ℂ × ℂ → ℂ} (b : Section3.Branch F) :
    ¬ Section3.LocalGraphs F (b.z 0) (b.w 0) := by
  apply Section3.not_localGraphs_of_repeated_projection b
  intro U hU
  obtain ⟨s₁, hs₁, s₂, hs₂, hn₁, hn₂, hne, he, _⟩ :=
    exists_distinct_preimages_of_order b.analytic_w b.degree_ge b.order_eq hU
  exact ⟨s₁, hs₁, s₂, hs₂, hn₁, hn₂, hne, he⟩

private theorem meromorphicOrderAt_finset_sum_gt {ι : Type*}
    (S : Finset ι) (g : ι → ℂ → ℂ) (k : ℤ)
    (hm : ∀ i ∈ S, MeromorphicAt (g i) 0)
    (ho : ∀ i ∈ S, (k : WithTop ℤ) < meromorphicOrderAt (g i) 0) :
    (k : WithTop ℤ) < meromorphicOrderAt (∑ i ∈ S, g i) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert i S hi ih =>
    have hms := fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have hmi := hm i (Finset.mem_insert_self _ _)
    have hos := fun j hj => ho j (Finset.mem_insert_of_mem hj)
    have hoi := ho i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi]
    exact (lt_min_iff.mpr ⟨hoi, ih hms hos⟩).trans_le
      (meromorphicOrderAt_add hmi (MeromorphicAt.sum hms))

/-- At a pole of the base coordinate, the highest-degree term uniquely
minimizes the meromorphic order of the evaluation. -/
theorem meromorphicOrderAt_polynomial_of_pole (Q : Polynomial ℂ) (hQ : Q ≠ 0)
    {z : ℂ → ℂ} (hz : MeromorphicAt z 0) {k : ℤ} (hk : k < 0)
    (ho : meromorphicOrderAt z 0 = (k : WithTop ℤ)) :
    meromorphicOrderAt (fun s => Q.eval (z s)) 0 =
      ((Q.natDegree * k : ℤ) : WithTop ℤ) := by
  classical
  let S := Q.support.erase Q.natDegree
  let g (i : ℕ) : ℂ → ℂ := (fun _ => Q.coeff i) * z ^ i
  have hm (i : ℕ) : MeromorphicAt (g i) 0 :=
    (MeromorphicAt.const (Q.coeff i) 0).mul (hz.pow i)
  have horder (i : ℕ) (hi : i ∈ Q.support) :
      meromorphicOrderAt (g i) 0 = ((i * k : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt ((fun _ => Q.coeff i) * z ^ i) 0 = _
    rw [meromorphicOrderAt_mul (MeromorphicAt.const (Q.coeff i) 0) (hz.pow i),
      meromorphicOrderAt_const, if_neg (Polynomial.mem_support_iff.mp hi), zero_add,
      meromorphicOrderAt_pow hz, ho]
    norm_cast
  have hlead := Polynomial.natDegree_mem_support_of_nonzero hQ
  have hlt (i : ℕ) (hi : i ∈ S) : i < Q.natDegree :=
    lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ (Finset.mem_of_mem_erase hi))
      (Finset.ne_of_mem_erase hi)
  have hrest := meromorphicOrderAt_finset_sum_gt S g (Q.natDegree * k)
    (fun i _ => hm i) (fun i hi => by
      rw [horder i (Finset.mem_of_mem_erase hi)]
      norm_cast
      exact mul_lt_mul_of_neg_right (by exact_mod_cast hlt i hi) hk)
  have heval : (fun s => Q.eval (z s)) = g Q.natDegree + ∑ i ∈ S, g i := by
    funext s
    rw [Pi.add_apply, Finset.sum_apply]
    change _ = g Q.natDegree s + ∑ i ∈ Q.support.erase Q.natDegree, g i s
    rw [Finset.add_sum_erase Q.support (fun i => g i s) hlead]
    simp [g, Polynomial.eval_eq_sum, Polynomial.sum]
  rw [heval, meromorphicOrderAt_add_eq_left_of_lt
    (MeromorphicAt.sum (fun i _ => hm i)) (by rwa [horder _ hlead]), horder _ hlead]

/-- Over a pole of the base coordinate the differential has order
`k * deg Q - 1`, where `k < 0` is the order of the base coordinate. -/
theorem meromorphicOrderAt_differential_of_pole (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree) {z x : ℂ → ℂ} (hz : MeromorphicAt z 0)
    (hx : MeromorphicAt x 0) (hxtop : meromorphicOrderAt x 0 ≠ ⊤)
    {k : ℤ} (hk : k < 0) (hzo : meromorphicOrderAt z 0 = (k : WithTop ℤ)) :
    meromorphicOrderAt (logDeriv x - deriv (fun s => Q.eval (z s))) 0 =
      ((Q.natDegree * k - 1 : ℤ) : WithTop ℤ) := by
  let q := fun s => Q.eval (z s)
  have hqne : Q ≠ 0 := by
    intro h
    simp [h] at hQ
  have hdeg : (0 : ℤ) < Q.natDegree := by exact_mod_cast (by omega : 0 < Q.natDegree)
  have hqk : (Q.natDegree : ℤ) * k < 0 := mul_neg_of_pos_of_neg hdeg hk
  have hqo : meromorphicOrderAt q 0 = ((Q.natDegree * k : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_polynomial_of_pole Q hqne hz hk hzo
  have hqder := meromorphicOrderAt_deriv_eq_sub_one
    (f := q) (by exact_mod_cast hqk.ne) hqo
  have hlog : (-1 : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv x) 0 := by
    by_cases hzero : meromorphicOrderAt x 0 = 0
    · refine (show (-1 : WithTop ℤ) ≤ 0 by exact WithTop.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)).trans
        (meromorphicOrderAt_logDeriv_nonneg hx hzero)
    · simp [meromorphicOrderAt_logDeriv_eq_neg_one hx hzero hxtop]
  have hlt : meromorphicOrderAt (- deriv q) 0 < meromorphicOrderAt (logDeriv x) 0 := by
    rw [← meromorphicOrderAt_neg (f := deriv q), hqder]
    exact (show ((Q.natDegree * k - 1 : ℤ) : WithTop ℤ) < -1 by
      exact WithTop.coe_lt_coe.mpr (show (Q.natDegree : ℤ) * k - 1 < -1 by omega)).trans_le hlog
  change meromorphicOrderAt (logDeriv x - deriv q) 0 = _
  rw [sub_eq_add_neg, meromorphicOrderAt_add_eq_right_of_lt hx.logDeriv hlt,
    ← meromorphicOrderAt_neg (f := deriv q), hqder]

/-- At a zero or pole of the fiber coordinate over finite base, the simple
pole of the logarithmic derivative survives the analytic correction. -/
theorem meromorphicOrderAt_differential_of_x_zero_or_pole {x q : ℂ → ℂ}
    (hx : MeromorphicAt x 0) (hxo : meromorphicOrderAt x 0 ≠ 0)
    (hxtop : meromorphicOrderAt x 0 ≠ ⊤) (hq : AnalyticAt ℂ q 0) :
    meromorphicOrderAt (logDeriv x - deriv q) 0 = -1 := by
  have hlog := meromorphicOrderAt_logDeriv_eq_neg_one hx hxo hxtop
  have hlt : meromorphicOrderAt (logDeriv x) 0 < meromorphicOrderAt (- deriv q) 0 := by
    rw [hlog, ← meromorphicOrderAt_neg (f := deriv q)]
    exact (show (-1 : WithTop ℤ) < 0 by exact WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)).trans_le
      hq.deriv.meromorphicOrderAt_nonneg
  rw [sub_eq_add_neg, meromorphicOrderAt_add_eq_left_of_lt hq.deriv.meromorphicAt.neg hlt, hlog]

/-- A chart with a positive finite differential order, with finite base and
nonzero fiber there, gives a ramified branch. Point values in the meromorphic
charts may be replaced by their analytic extensions at the center. -/
theorem branch_of_meromorphic_chart (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
    {z x : ℂ → ℂ} (hz : MeromorphicAt z 0) (hx : MeromorphicAt x 0)
    (hzo : 0 ≤ meromorphicOrderAt z 0) (hxo : meromorphicOrderAt x 0 = 0)
    (hηo : 0 < meromorphicOrderAt (logDeriv x - deriv (fun s => Q.eval (z s))) 0)
    (hηtop : meromorphicOrderAt (logDeriv x - deriv (fun s => Q.eval (z s))) 0 ≠ ⊤)
    (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P.eval₂ (Polynomial.evalRingHom (z s)) (x s) = 0)
    {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) (hi : Set.InjOn (fun s => (z s, x s)) (U \ {0})) :
    Nonempty (Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (Polynomial.evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  obtain ⟨Z, hZ, heZ⟩ := hz.meromorphicOrderAt_nonneg_iff.mp hzo
  obtain ⟨X, hX, heX⟩ := hx.meromorphicOrderAt_nonneg_iff.mp hxo.ge
  obtain ⟨c, hcne, hct⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hx hxo
  have hcX := tendsto_nhds_unique_of_eventuallyEq hct hX.continuousAt.continuousWithinAt.tendsto heX
  have hX₀ : X 0 ≠ 0 := hcX ▸ hcne
  let η := logDeriv X - deriv (fun s => Q.eval (Z s))
  have hQZ : AnalyticAt ℂ (fun s => Q.eval (Z s)) 0 := by
    simpa [Polynomial.aeval_def] using hZ.aeval_polynomial Q
  have hη : AnalyticAt ℂ η 0 := (hX.deriv.div hX hX₀).sub hQZ.deriv
  have heη : (logDeriv x - deriv (fun s => Q.eval (z s))) =ᶠ[𝓝[≠] (0 : ℂ)] η :=
    (logDeriv_congr_nhdsNE heX).sub ((heZ.fun_comp Q.eval).nhdsNE_deriv)
  have hη₀ : η 0 = 0 := (tendsto_nhds_unique_of_eventuallyEq
    (tendsto_zero_of_meromorphicOrderAt_pos hηo)
    hη.continuousAt.continuousWithinAt.tendsto heη).symm
  have hηne : ¬ ∀ᶠ s in 𝓝 (0 : ℂ), η s = 0 := by
    intro h
    apply hηtop
    rw [meromorphicOrderAt_congr heη, meromorphicOrderAt_eq_top_iff]
    exact h.filter_mono nhdsWithin_le_nhds
  let f := fun s => P.eval₂ (Polynomial.evalRingHom (Z s)) (X s)
  have hf₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s = 0 := by
    filter_upwards [hP, heZ, heX] with s hs hzs hxs
    simpa [f, hzs, hxs] using hs
  have hfa : AnalyticAt ℂ f 0 := by
    simp only [f, Polynomial.eval₂_eq_sum, Polynomial.sum]
    apply Finset.analyticAt_fun_sum
    intro i _
    have hi : AnalyticAt ℂ (fun s => (P.coeff i).eval (Z s)) 0 := by
      simpa [Polynomial.aeval_def] using hZ.aeval_polynomial (P.coeff i)
    exact hi.mul (hX.pow i)
  have hf₀ : f 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    hfa.continuousAt.continuousWithinAt.tendsto tendsto_const_nhds hf₁
  have hPf : ∀ᶠ s in 𝓝 (0 : ℂ), f s = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hf₁] with s hs
    by_cases h : s = 0
    · simpa [h] using hf₀
    · exact hs h
  let V : Set ℂ := {s | s ∈ ({0} : Set ℂ)ᶜ → z s = Z s ∧ x s = X s}
  have hV : V ∈ 𝓝 (0 : ℂ) := eventually_nhdsWithin_iff.mp (heZ.and heX)
  refine branch_of_chart P Q hZ hX hX₀ hPf hη₀ hηne (inter_mem hU hV) ?_
  intro s hs t ht h
  apply hi ⟨hs.1.1, hs.2⟩ ⟨ht.1.1, ht.2⟩
  obtain ⟨hzs, hxs⟩ := hs.1.2 hs.2
  obtain ⟨hzt, hxt⟩ := ht.1.2 ht.2
  simpa [hzs, hxs, hzt, hxt] using h

/-- The finite divisor bookkeeping in the branching lemma.

The input comprises chart germs at the support of the differential divisor,
their orders, a chart over infinity, and the degree lower bound for the
divisor. The compact algebraic-function surface and its canonical divisor
formula would supply these inputs. -/
theorem exists_branch_of_divisor_data
    (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ) (hQ : 2 ≤ Q.natDegree)
    {ι : Type*} (S : Finset ι) (z x : ι → ℂ → ℂ) (o : ι → ℤ)
    (hzm : ∀ i ∈ S, MeromorphicAt (z i) 0) (hxm : ∀ i ∈ S, MeromorphicAt (x i) 0)
    (hxtop : ∀ i ∈ S, meromorphicOrderAt (x i) 0 ≠ ⊤)
    (hinfty : ∃ i ∈ S, ∃ k : ℤ, k < 0 ∧ meromorphicOrderAt (z i) 0 = (k : WithTop ℤ))
    (ho : ∀ i ∈ S,
      meromorphicOrderAt (logDeriv (x i) - deriv (fun s => Q.eval (z i s))) 0 =
        (o i : WithTop ℤ))
    (hsum : -2 ≤ ∑ i ∈ S, o i)
    (hP : ∀ i ∈ S, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      P.eval₂ (Polynomial.evalRingHom (z i s)) (x i s) = 0)
    (hinj : ∀ i ∈ S, ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (z i s, x i s)) (U \ {0})) :
    Nonempty (Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (Polynomial.evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  have hpole (i : ι) (hi : i ∈ S) (k : ℤ) (hk : k < 0)
      (hki : meromorphicOrderAt (z i) 0 = (k : WithTop ℤ)) :
      o i ≤ -3 := by
    have h := meromorphicOrderAt_differential_of_pole Q hQ (hzm i hi) (hxm i hi)
      (hxtop i hi) hk hki
    rw [ho i hi] at h
    have hh : o i = (Q.natDegree : ℤ) * k - 1 := WithTop.coe_injective h
    have hd : (2 : ℤ) ≤ Q.natDegree := by exact_mod_cast hQ
    rw [hh]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ -k by omega)]
  obtain ⟨j, hj, k, hk, hkj⟩ := hinfty
  obtain ⟨i, hi, hipos⟩ := Analytic.large_pole_forces_zero S o j hj (hpole j hj k hk hkj) hsum
  have hzo : 0 ≤ meromorphicOrderAt (z i) 0 := by
    by_contra! hn
    generalize hk : meromorphicOrderAt (z i) 0 = k at hn
    cases k with
    | top => simp at hn
    | coe k =>
      have hkn : k < 0 := WithTop.coe_lt_coe.mp hn
      have h := hpole i hi k hkn hk
      omega
  have hxo : meromorphicOrderAt (x i) 0 = 0 := by
    by_contra hn
    obtain ⟨Z, hZ, heZ⟩ := (hzm i hi).meromorphicOrderAt_nonneg_iff.mp hzo
    have hQZ : AnalyticAt ℂ (fun s => Q.eval (Z s)) 0 := by
      simpa [Polynomial.aeval_def] using hZ.aeval_polynomial Q
    have he : (logDeriv (x i) - deriv (fun s => Q.eval (z i s)))
        =ᶠ[𝓝[≠] (0 : ℂ)] (logDeriv (x i) - deriv (fun s => Q.eval (Z s))) := by
      filter_upwards [(heZ.fun_comp Q.eval).nhdsNE_deriv] with s hs
      exact congrArg (fun v => logDeriv (x i) s - v) hs
    have hh := meromorphicOrderAt_differential_of_x_zero_or_pole (hxm i hi) hn (hxtop i hi) hQZ
    rw [← meromorphicOrderAt_congr he, ho i hi] at hh
    have hbad : o i = -1 := WithTop.coe_injective hh
    omega
  have hηpos : 0 < meromorphicOrderAt (logDeriv (x i) - deriv (fun s => Q.eval (z i s))) 0 := by
    rw [ho i hi]
    exact WithTop.coe_lt_coe.mpr hipos
  have hηtop : meromorphicOrderAt (logDeriv (x i) - deriv (fun s => Q.eval (z i s))) 0 ≠ ⊤ := by
    rw [ho i hi]
    exact WithTop.coe_ne_top
  obtain ⟨U, hU, hiU⟩ := hinj i hi
  exact branch_of_meromorphic_chart P Q (hzm i hi) (hxm i hi) hzo hxo hηpos hηtop
    (hP i hi) hU hiU

end HITW.Ramification
