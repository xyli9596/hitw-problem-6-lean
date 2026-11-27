import Verified.RegularAlgebraicCover
import Verified.ReciprocalDifferential

/-! The reciprocal differential on the actual regular algebraic root space. -/

open Filter Polynomial Set Topology
open HITW.ReciprocalDifferential

namespace HITW.RegularAlgebraicCover

/-- The reciprocal logarithmic derivative has one well-defined expression
on every regular sheet, independently of the implicit root graph chosen. -/
theorem exists_regular_ratio (H : Polynomial (RatFunc ℂ)) (S : Finset ℂ)
    (hreg : ∀ z ∉ S, (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Separable)
    (Q : Polynomial ℂ) :
    ∃ r : rootSpace H S → ℂ, ∀ p : rootSpace H S,
      ∃ g : ℂ → ℂ, g p.val.2 = p.val.1 ∧ AnalyticAt ℂ g p.val.2 ∧
        (∀ᶠ a in 𝓝 p.val, (fiber a.2 H).eval a.1 = 0 ↔ a.1 = g a.2) ∧
        (∀ᶠ q in 𝓝 p, r q =
          (logDeriv g q.val.2 - Q.derivative.eval q.val.2)⁻¹) ∧
        (∀ {z x : ℂ → ℂ} {s : ℂ}, z s = p.val.2 → x s = p.val.1 →
          DifferentiableAt ℂ z s → ContinuousAt x s → deriv z s ≠ 0 →
          (∀ᶠ t in 𝓝 s, (fiber (z t) H).eval (x t) = 0) →
          r p = ratio Q z x s) := by
  classical
  have hg0 (p : rootSpace H S) := regular_root_graph
    (hreg _ p.property.1).1 (hreg _ p.property.1).2 p.property.2
  choose g hg hgA hgU hgR using hg0
  let r (p : rootSpace H S) := (logDeriv (g p) p.val.2 - Q.derivative.eval p.val.2)⁻¹
  refine ⟨r, fun p => ⟨g p, hg p, hgA p, hgU p, ?_, ?_⟩⟩
  · obtain ⟨U, hU, ho, hp⟩ := eventually_nhds_iff.mp (hgU p)
    have hnear : ∀ᶠ q in 𝓝 p, q.val ∈ U :=
      continuous_subtype_val.continuousAt.eventually (ho.mem_nhds hp)
    filter_upwards [hnear] with q hq
    have hh : ContinuousAt (fun w : ℂ => (g q w, w)) q.val.2 :=
      (hgA q).continuousAt.prodMk continuousAt_id
    have hUq : ∀ᶠ w in 𝓝 q.val.2, (g q w, w) ∈ U := by
      apply hh.eventually
      simpa [hg q] using ho.mem_nhds hq
    have heq : g q =ᶠ[𝓝 q.val.2] g p := by
      filter_upwards [hUq, hgR q] with w hw hr
      exact (hU _ hw).mp hr
    have hd : deriv (g q) q.val.2 = deriv (g p) q.val.2 := heq.deriv_eq
    simp only [r, logDeriv_apply, hd, heq.self_of_nhds]
  · intro z x s hz hx hd hxc hdz hR
    have hnear : ∀ᶠ t in 𝓝 s, (fiber (z t) H).eval (x t) = 0 ↔ x t = g p (z t) := by
      have he : Tendsto (fun t => (x t, z t)) (𝓝 s) (𝓝 p.val) := by
        simpa only [hx, hz, Prod.mk.eta] using (hxc.prodMk hd.continuousAt).tendsto
      exact he.eventually (hgU p)
    have heq : x =ᶠ[𝓝 s] g p ∘ z := by
      filter_upwards [hnear,hR] with t ht hrt
      exact ht.mp hrt
    exact ((ratio_eq_of_analytic_graph Q hd
      (hz ▸ (hgA p).differentiableAt) heq hdz).trans (by simp [r, hz])).symm

end HITW.RegularAlgebraicCover
