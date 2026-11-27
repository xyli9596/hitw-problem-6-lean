import Verified.Analytic
import Mathlib.Analysis.Analytic.Order

/-! The final local contradiction of Section 3. -/

open Filter Topology Set
open scoped BigOperators

namespace HITW.Section3

/-- Every zero in a product neighborhood lies on one of finitely many analytic graphs. -/
def LocalGraphs (F : ℂ × ℂ → ℂ) (z₀ w₀ : ℂ) : Prop :=
  ∃ U ∈ 𝓝 z₀, ∃ V ∈ 𝓝 w₀, ∃ (m : ℕ) (g : Fin m → ℂ → ℂ),
    (∀ j, AnalyticOnNhd ℂ (g j) V) ∧
    ∀ z ∈ U, ∀ w ∈ V, F (z, w) = 0 → ∃ j, z = g j w

/-- The parametrization and finite local degree asserted by Lemma 3.1. -/
structure Branch (F : ℂ × ℂ → ℂ) where
  z : ℂ → ℂ
  w : ℂ → ℂ
  analytic_z : AnalyticAt ℂ z 0
  analytic_w : AnalyticAt ℂ w 0
  w_ne : w 0 ≠ 0
  zero : ∀ᶠ s in 𝓝 (0 : ℂ), F (z s, w s) = 0
  injective_pair : ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (z s, w s)) (U \ {0})
  degree : ℕ
  degree_ge : 2 ≤ degree
  order_eq : analyticOrderAt (fun s => w s - w 0) 0 = (degree : ℕ∞)

/-- The finite analytic graphs cannot contain an injective analytic branch
whose parameter projection has repeated values arbitrarily close to the center. -/
theorem not_localGraphs_of_repeated_projection {F : ℂ × ℂ → ℂ} (b : Branch F)
    (hcollision : ∀ S ∈ 𝓝 (0 : ℂ), ∃ s₁ ∈ S, ∃ s₂ ∈ S,
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁ ≠ s₂ ∧ b.w s₁ = b.w s₂) :
    ¬ LocalGraphs F (b.z 0) (b.w 0) := by
  classical
  rintro ⟨U, hU, V, hV, m, g, hg, hcover⟩
  obtain ⟨D, hD, hInj⟩ := b.injective_pair
  have hnear : ∀ᶠ s in 𝓝 (0 : ℂ),
      b.z s ∈ U ∧ b.w s ∈ V ∧ F (b.z s, b.w s) = 0 ∧
      AnalyticAt ℂ b.z s ∧ AnalyticAt ℂ b.w s ∧ s ∈ D := by
    filter_upwards [b.analytic_z.continuousAt.preimage_mem_nhds hU,
      b.analytic_w.continuousAt.preimage_mem_nhds hV, b.zero,
      b.analytic_z.eventually_analyticAt, b.analytic_w.eventually_analyticAt, hD]
      with s hz hw hf haz haw hs
    exact ⟨hz, hw, hf, haz, haw, hs⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let V₀ := Metric.ball (0 : ℂ) r
  let f (j : Fin m) (s : ℂ) := b.z s - g j (b.w s)
  have hfa (j : Fin m) (_ : j ∈ Finset.univ) : AnalyticOnNhd ℂ (f j) V₀ := by
    intro s hs
    obtain ⟨_, hw, _, hz, haw, _⟩ := hball hs
    exact hz.sub ((hg j (b.w s) hw).comp haw)
  have hfzero (s : ℂ) (hs : s ∈ V₀) : ∏ j : Fin m, f j s = 0 := by
    obtain ⟨hz, hw, hf, _, _, _⟩ := hball hs
    obtain ⟨j, he⟩ := hcover (b.z s) hz (b.w s) hw hf
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.mpr he)
  obtain ⟨j, _, hj⟩ := Analytic.analytic_product_has_fixed_zero Finset.univ V₀
    (convex_ball _ _).isPreconnected ⟨0, Metric.mem_ball_self hr⟩ f hfa hfzero
  obtain ⟨s₁, hs₁, s₂, hs₂, h₁, h₂, hne, he⟩ :=
    hcollision V₀ (Metric.ball_mem_nhds _ hr)
  have hz₁ := sub_eq_zero.mp (hj s₁ hs₁)
  have hz₂ := sub_eq_zero.mp (hj s₂ hs₂)
  have hD₁ : s₁ ∈ D \ {0} := ⟨(hball hs₁).2.2.2.2.2, h₁⟩
  have hD₂ : s₂ ∈ D \ {0} := ⟨(hball hs₂).2.2.2.2.2, h₂⟩
  apply hne (hInj hD₁ hD₂ _)
  exact Prod.ext (hz₁.trans ((congrArg (g j) he).trans hz₂.symm)) he

end HITW.Section3
