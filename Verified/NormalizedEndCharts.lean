import Verified.InfiniteAlgebraicPuncture
import Verified.RegularRootRatio

/-! Analytic data carried by a filled algebraic puncture. -/

open Filter Polynomial Set Topology Metric
open HITW.Section3 HITW.ReciprocalDifferential

namespace HITW.RegularAlgebraicCover

theorem finite_power_chart (a c : ℂ) (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    let z := fun s : ℂ => a + c * s^n
    MeromorphicAt z 0 ∧ ∀ s : puncturedUnitDisc, AnalyticAt ℂ z s ∧ deriv z s ≠ 0 := by
  dsimp only
  have ha (s : ℂ) : AnalyticAt ℂ (fun w : ℂ => a + c * w^n) s :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow _))
  refine ⟨(ha 0).meromorphicAt, fun s => ⟨ha s, ?_⟩⟩
  have h := (hasDerivAt_const (s : ℂ) a).add
    (((hasDerivAt_id (s : ℂ)).pow n).const_mul c)
  change HasDerivAt (fun w : ℂ => a + c * w^n) _ _ at h
  have hd : deriv (fun w : ℂ => a + c * w^n) s = c * ((n : ℂ) * (s : ℂ)^(n-1)) := by
    have hh := h.deriv
    simp only [id_eq, zero_add, mul_one] at hh
    exact hh
  rw [hd]
  exact mul_ne_zero hc (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ s.2.2))

theorem reciprocal_power_chart (c : ℂ) (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    let z := fun s : ℂ => c / s^n
    MeromorphicAt z 0 ∧
    meromorphicOrderAt z 0 = ((-(n : ℤ)) : WithTop ℤ) ∧
    ∀ s : puncturedUnitDisc, AnalyticAt ℂ z s ∧ deriv z s ≠ 0 := by
  dsimp only
  classical
  have hm : MeromorphicAt (fun s : ℂ => s^n) 0 := (analyticAt_id.pow n).meromorphicAt
  refine ⟨(MeromorphicAt.const c 0).div hm, reciprocal_power_order c hc n, fun s => ⟨?_, ?_⟩⟩
  · exact analyticAt_const.div (analyticAt_id.pow _) (pow_ne_zero _ s.2.2)
  · have h := (hasDerivAt_const (s : ℂ) c).div
      ((hasDerivAt_id (s : ℂ)).pow n) (pow_ne_zero _ s.2.2)
    change HasDerivAt (fun w : ℂ => c / w^n) _ _ at h
    have hd : deriv (fun w : ℂ => c / w^n) s =
        -(c * ((n : ℂ) * (s : ℂ)^(n-1))) / ((s : ℂ)^n)^2 := by
      simpa [Pi.pow_def] using h.deriv
    rw [hd]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ s.2.2)))) (pow_ne_zero _ (pow_ne_zero _ s.2.2))

/-- The two coordinates of an embedded end determine the parameter uniquely,
and the nonzero regular roots make the meromorphic root germ nonzero. -/
theorem punctured_root_chart_properties {H : Polynomial (RatFunc ℂ)} {S : Finset ℂ}
    (G : C(puncturedUnitDisc, rootSpace H S)) (hG : IsOpenEmbedding G)
    (z x : ℂ → ℂ) (hx : MeromorphicAt x 0)
    (coord : ∀ s : puncturedUnitDisc, (G s).val = (x s, z s))
    (hxnz : ∀ s : puncturedUnitDisc, x s ≠ 0) :
    meromorphicOrderAt x 0 ≠ ⊤ ∧
      Set.InjOn (fun s => (z s, x s)) puncturedUnitDisc := by
  constructor
  · apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hx).mpr
    have hnear : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedUnitDisc :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin
    exact hnear.mono fun s hs => hxnz ⟨s,hs⟩
  · intro s hs t ht h
    have he : (G ⟨s,hs⟩).val = (G ⟨t,ht⟩).val := by
      rw [coord ⟨s,hs⟩, coord ⟨t,ht⟩]
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    exact congrArg Subtype.val (hG.injective (Subtype.ext he))

/-- The common regular ratio on a covering graph agrees with the quotient
computed in a punctured coordinate whenever the base derivative is nonzero. -/
theorem ratio_on_punctured_root_chart {H : Polynomial (RatFunc ℂ)} {S : Finset ℂ}
    (Q : Polynomial ℂ) (r : rootSpace H S → ℂ)
    (hr : ∀ (p : rootSpace H S) {z x : ℂ → ℂ} {s : ℂ},
      z s = p.val.2 → x s = p.val.1 → DifferentiableAt ℂ z s →
      ContinuousAt x s → deriv z s ≠ 0 →
      (∀ᶠ t in 𝓝 s, (fiber (z t) H).eval (x t) = 0) → r p = ratio Q z x s)
    (G : C(puncturedUnitDisc, rootSpace H S)) (z x : ℂ → ℂ)
    (coord : ∀ s : puncturedUnitDisc, (G s).val = (x s, z s))
    (hz : ∀ s : puncturedUnitDisc, AnalyticAt ℂ z s ∧ deriv z s ≠ 0)
    (hx : ∀ s : puncturedUnitDisc, AnalyticAt ℂ x s) (s : puncturedUnitDisc) :
    r (G s) = ratio Q z x s := by
  have hO : IsOpen puncturedUnitDisc := isOpen_ball.sdiff isClosed_singleton
  refine hr (G s) (congrArg Prod.snd (coord s)).symm (congrArg Prod.fst (coord s)).symm
    (hz s).1.differentiableAt (hx s).continuousAt (hz s).2 ?_
  filter_upwards [hO.mem_nhds s.property] with t ht
  have h := (G ⟨t,ht⟩).property.2
  rw [coord ⟨t,ht⟩] at h
  exact h

end HITW.RegularAlgebraicCover
