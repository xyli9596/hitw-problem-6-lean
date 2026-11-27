import Verified.Ramification
import Verified.AlgebraicFactor
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A compact-surface-free proof of ramification for the rational-root case. -/

open Filter Set Polynomial
open scoped Topology BigOperators

namespace HITW.RationalBranch

variable (A B Q : Polynomial ℂ)

/-- Numerator of `(A/B)'/(A/B) − Q'`, over the unreduced denominator `A*B`. -/
private noncomputable def rawNumerator : Polynomial ℂ :=
  A.derivative * B - A * B.derivative - Q.derivative * (A * B)

private theorem degree_rawNumerator (hA : A ≠ 0) (hB : B ≠ 0) (hQ : 2 ≤ Q.natDegree) :
    (A * B).natDegree < (rawNumerator A B Q).natDegree := by
  have hQ' : 0 < Q.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hd : (A * B).natDegree < (Q.derivative * (A * B)).natDegree := by
    rw [natDegree_mul (fun h => by simp [h] at hQ') (mul_ne_zero hA hB)]
    omega
  have h₁ : (A.derivative * B).natDegree ≤ (A * B).natDegree := by
    rw [natDegree_mul hA hB]
    exact natDegree_mul_le.trans
      (Nat.add_le_add_right (natDegree_derivative_le A |>.trans (Nat.sub_le ..)) _)
  have h₂ : (A * B.derivative).natDegree ≤ (A * B).natDegree := by
    rw [natDegree_mul hA hB]
    exact natDegree_mul_le.trans
      (Nat.add_le_add_left (natDegree_derivative_le B |>.trans (Nat.sub_le ..)) _)
  have h₃ : (A.derivative * B - A * B.derivative).natDegree ≤ (A * B).natDegree :=
    (natDegree_sub_le ..).trans (max_le h₁ h₂)
  simpa [rawNumerator, natDegree_sub_eq_right_of_natDegree_lt (h₃.trans_lt hd)] using hd

private theorem eventual_eval_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) (a : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), p.eval (a + s) ≠ 0 := by
  let f := fun s : ℂ => p.eval (a + s)
  have ha : AnalyticOnNhd ℂ f univ := by
    intro s _
    exact AnalyticAt.comp (f := fun t : ℂ => a + t)
      (AnalyticOnNhd.eval_polynomial p (a+s) (mem_univ _))
      (analyticAt_const.add analyticAt_id)
  apply ((ha 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
  intro h
  apply hp
  have he := ha.eq_of_eventuallyEq analyticOnNhd_const h
  apply zero_of_eval_zero
  intro y
  simpa [f] using congrFun he (y-a)

private theorem analytic_eval_shift (p : Polynomial ℂ) (a s : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => p.eval (a+t)) s :=
  AnalyticAt.comp (f := fun t : ℂ => a+t) (AnalyticOnNhd.eval_polynomial p (a+s) (mem_univ _))
    (analyticAt_const.add analyticAt_id)

private theorem deriv_eval_shift (p : Polynomial ℂ) (a s : ℂ) :
    deriv (fun t : ℂ => p.eval (a+t)) s = p.derivative.eval (a+s) := by
  have h : HasDerivAt (fun t : ℂ => a+t) 1 s := by
    simpa using (hasDerivAt_id s).const_add a
  simpa [Function.comp_def] using ((p.hasDerivAt (a+s)).comp s h).deriv

/-- A nonzero rational root, supplied as a quotient of nonzero polynomials,
gives a ramified edge branch without compact-surface data. -/
theorem branch_of_rational_root (P : Polynomial (Polynomial ℂ))
    (hA : A ≠ 0) (hB : B ≠ 0) (hQ : 2 ≤ Q.natDegree)
    (hP : ∀ z : ℂ, A.eval z ≠ 0 → B.eval z ≠ 0 →
      P.eval₂ (evalRingHom z) (A.eval z / B.eval z) = 0) :
    Nonempty (HITW.Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  let R := rawNumerator A B Q
  let D := A * B
  have hD : D ≠ 0 := mul_ne_zero hA hB
  have hd : D.natDegree < R.natDegree := degree_rawNumerator A B Q hA hB hQ
  have hR : R ≠ 0 := by intro h; simp [h] at hd
  let j := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let W : RatFunc ℂ := j R / j D
  have hid : 0 < W.intDegree := by
    change 0 < (j R / j D).intDegree
    rw [RatFunc.intDegree_div ((map_ne_zero_iff j (RatFunc.algebraMap_injective ℂ)).2 hR)
      ((map_ne_zero_iff j (RatFunc.algebraMap_injective ℂ)).2 hD),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    exact sub_pos.mpr (by exact_mod_cast hd)
  have hn : W.num ≠ 0 := by
    intro h
    simp [RatFunc.intDegree, h] at hid
    omega
  have hnd : 0 < W.num.natDegree := by
    have hp := sub_pos.mp hid
    omega
  obtain ⟨a, ha⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hnd)
  have ha' : W.num.eval a = 0 := ha
  have hda : W.denom.eval a ≠ 0 := by
    obtain ⟨u, v, huv⟩ := W.isCoprime_num_denom
    intro h
    have he := congrArg (Polynomial.eval a) huv
    simp [ha', h] at he
  let z := fun s : ℂ => a + s
  let x := fun s : ℂ => A.eval (z s) / B.eval (z s)
  let q := fun s : ℂ => Q.eval (z s)
  let η : ℂ → ℂ := logDeriv x - deriv q
  let g : ℂ → ℂ := fun s => W.num.eval (z s) / W.denom.eval (z s)
  have hza : AnalyticAt ℂ z 0 := analyticAt_const.add analyticAt_id
  have hxa : MeromorphicAt x 0 :=
    (analytic_eval_shift A a 0).meromorphicAt.div (analytic_eval_shift B a 0).meromorphicAt
  have hq : AnalyticAt ℂ q 0 := analytic_eval_shift Q a 0
  have hga : AnalyticAt ℂ g 0 := (analytic_eval_shift W.num a 0).div
    (analytic_eval_shift W.denom a 0) (by simpa [z] using hda)
  have hg₀ : g 0 = 0 := by simp [g, z, ha']
  have hxnear : ∀ᶠ s in 𝓝[≠] (0 : ℂ), x s ≠ 0 := by
    filter_upwards [eventual_eval_ne_zero A hA a, eventual_eval_ne_zero B hB a] with s ha hb
    exact div_ne_zero ha hb
  have hxtop : meromorphicOrderAt x 0 ≠ ⊤ :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hxa).mpr hxnear
  have hηg : η =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    have hmul : W.num * D = R * W.denom :=
      (RatFunc.num_mul_eq_mul_denom_iff hD).mpr rfl
    filter_upwards [eventual_eval_ne_zero A hA a, eventual_eval_ne_zero B hB a,
      eventual_eval_ne_zero W.denom W.denom_ne_zero a] with s ha hb hd
    have hAB : D.eval (z s) ≠ 0 := by simpa [D, z] using mul_ne_zero ha hb
    have he := congrArg (Polynomial.eval (z s)) hmul
    have hh : R.eval (z s) / D.eval (z s) = g s := by
      apply (div_eq_div_iff hAB hd).2
      simpa [g] using he.symm
    rw [← hh]
    change logDeriv (fun t : ℂ => A.eval (a+t) / B.eval (a+t)) s -
      deriv (fun t : ℂ => Q.eval (a+t)) s = R.eval (z s) / D.eval (z s)
    rw [logDeriv_div s ha hb (analytic_eval_shift A a s).differentiableAt
      (analytic_eval_shift B a s).differentiableAt]
    simp only [logDeriv_apply, deriv_eval_shift, R, rawNumerator, z, D, eval_sub, eval_mul]
    field_simp
  have hgpos : 0 < meromorphicOrderAt g 0 := by
    apply (tendsto_zero_iff_meromorphicOrderAt_pos hga.meromorphicAt).mp
    have hc : Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      hga.continuousAt.continuousWithinAt.tendsto
    simpa only [hg₀] using hc
  have hgtop : meromorphicOrderAt g 0 ≠ ⊤ := by
    apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hga.meromorphicAt).mpr
    filter_upwards [eventual_eval_ne_zero W.num hn a,
      eventual_eval_ne_zero W.denom W.denom_ne_zero a] with s hs hs'
    exact div_ne_zero hs hs'
  have hηpos : 0 < meromorphicOrderAt η 0 := by rwa [meromorphicOrderAt_congr hηg]
  have hηtop : meromorphicOrderAt η 0 ≠ ⊤ := by rwa [meromorphicOrderAt_congr hηg]
  have hxo : meromorphicOrderAt x 0 = 0 := by
    by_contra h
    have he := HITW.Ramification.meromorphicOrderAt_differential_of_x_zero_or_pole hxa h hxtop hq
    change meromorphicOrderAt η 0 = -1 at he
    rw [he] at hηpos
    have hnpos : (-1 : WithTop ℤ) ≤ 0 :=
      WithTop.coe_le_coe.mpr (by decide : (-1 : ℤ) ≤ 0)
    exact (not_lt_of_ge hnpos) hηpos
  refine HITW.Ramification.branch_of_meromorphic_chart P Q hza.meromorphicAt hxa
    hza.meromorphicOrderAt_nonneg hxo hηpos hηtop ?_ (U := univ) univ_mem ?_
  · filter_upwards [eventual_eval_ne_zero A hA a, eventual_eval_ne_zero B hB a]
      with s ha hb
    exact hP (z s) ha hb
  · intro s _ t _ he
    exact add_left_cancel (congrArg Prod.fst he)

private theorem eval_clear_denominators {K : Type*} [Field K]
    (f : Polynomial ℂ →+* K) (P : Polynomial (Polynomial ℂ))
    (A B : Polynomial ℂ) (hB : f B ≠ 0) :
    f (∑ i ∈ P.support, P.coeff i * A ^ i * B ^ (P.natDegree-i)) =
      P.eval₂ f (f A / f B) * f B ^ P.natDegree := by
  rw [map_sum, eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_mul, map_pow, div_pow]
  have he : f B ^ P.natDegree = f B ^ i * f B ^ (P.natDegree-i) := by
    rw [← pow_add, Nat.add_sub_of_le (le_natDegree_of_mem_supp i hi)]
  rw [he]
  field_simp

/-- An algebraic rational root of the edge polynomial gives a ramified branch. -/
theorem branch_of_ratFunc_root (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree) (x : RatFunc ℂ) (hx : x ≠ 0)
    (hP : P.eval₂ (algebraMap (Polynomial ℂ) (RatFunc ℂ)) x = 0) :
    Nonempty (HITW.Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  classical
  let j := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let A := x.num
  let B := x.denom
  let N : Polynomial ℂ := ∑ i ∈ P.support, P.coeff i * A ^ i * B ^ (P.natDegree-i)
  have hj : Function.Injective j := RatFunc.algebraMap_injective ℂ
  have hB : B ≠ 0 := x.denom_ne_zero
  have hN : N = 0 := by
    apply hj
    rw [map_zero, show j N = _ from
      eval_clear_denominators j P A B ((map_ne_zero_iff j hj).mpr hB)]
    rw [show j A / j B = x from RatFunc.num_div_denom x, show P.eval₂ j x = 0 from hP, zero_mul]
  refine branch_of_rational_root A B Q P (RatFunc.num_ne_zero hx) hB hQ ?_
  intro z _ h
  have he := eval_clear_denominators (evalRingHom z) P A B h
  change (evalRingHom z) N = _ at he
  rw [hN, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ h)

/-- A linear factor of the edge polynomial over `ℂ(z)` already forces
ramification, including when its root is nonconstant. -/
theorem branch_of_linear_factor (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree) (H : Polynomial (RatFunc ℂ))
    (hHd : H.degree = 1) (hH₀ : H.coeff 0 ≠ 0)
    (hdiv : H ∣ HITW.Section3.overRationalFunction P) :
    Nonempty (HITW.Section3.Branch (fun zw : ℂ × ℂ =>
      P.eval₂ (evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hHd
  have hx₀ : x ≠ 0 := by
    rintro rfl
    apply hH₀
    simpa [coeff_zero_eq_eval_zero, IsRoot] using hx
  apply branch_of_ratFunc_root P Q hQ x hx₀
  rw [eval₂_eq_eval_map]
  exact hx.dvd hdiv

end HITW.RationalBranch
