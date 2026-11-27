import Verified.Analytic
import Verified.Factor
import Verified.Twist

/-! The normalized two-parameter twists and their edge equation in Section 2.3. -/

open Filter Topology
open scoped BigOperators

namespace HITW.Degeneration

open Polynomial Evaluation
noncomputable section

variable {G : Type*} [AddCommGroup G]

/-- The character `γ ↦ t^(a γ) w^(b γ)`. -/
def weightCharacter (a b : G →+ ℤ) (t w : ℂˣ) : Multiplicative G →* ℂˣ where
  toFun γ := t ^ a γ.toAdd * w ^ b γ.toAdd
  map_one' := by simp
  map_mul' γ δ := by
    change t ^ a (γ.toAdd + δ.toAdd) * w ^ b (γ.toAdd + δ.toAdd) = _
    simp only [map_add, zpow_add]
    change _ = (t ^ a γ.toAdd * w ^ b γ.toAdd) * (t ^ a δ.toAdd * w ^ b δ.toAdd)
    ac_rfl

/-- The normalized family, extended to `t = 0` by natural powers of `t`. -/
def family (E : G →+ Polynomial ℂ) {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℂ) (Q : ι → G) (a b : G →+ ℤ) (q₀ : G)
    (t : ℂ) (zw : ℂ × ℂ) : ℂ :=
  ∑ i ∈ S, t ^ (a (Q i) - a q₀).toNat *
    (zw.2 ^ b (Q i) * ((P i).eval zw.1 * Complex.exp ((E (Q i)).eval zw.1)))

/-- Formula (2) at `t = 0`: only the exponents of minimum weight remain. -/
theorem family_at_zero (E : G →+ Polynomial ℂ) {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℂ) (Q : ι → G) (a b : G →+ ℤ) (q₀ : G)
    (hmin : ∀ i ∈ S, a q₀ ≤ a (Q i)) (zw : ℂ × ℂ) :
    family E S P Q a b q₀ 0 zw =
      ∑ i ∈ S.filter (fun i => a (Q i) = a q₀),
        zw.2 ^ b (Q i) * ((P i).eval zw.1 * Complex.exp ((E (Q i)).eval zw.1)) := by
  classical
  rw [family, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : a (Q i) = a q₀
  · simp [he]
  · have hpos : 0 < (a (Q i) - a q₀).toNat := by
      have := hmin i hi
      omega
    simp [he, hpos.ne']

/-- The normalized family tends uniformly to its value at zero on compact subsets
of the `(z,w)` space with `w ≠ 0`. -/
theorem family_uniform (E : G →+ Polynomial ℂ) {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℂ) (Q : ι → G) (a b : G →+ ℤ) (q₀ : G)
    (hmin : ∀ i ∈ S, a q₀ ≤ a (Q i))
    (K : Set (ℂ × ℂ)) (hK : IsCompact K) (hw : ∀ zw ∈ K, zw.2 ≠ 0) :
    TendstoUniformlyOn (family E S P Q a b q₀) (family E S P Q a b q₀ 0) (𝓝 0) K := by
  have hc (i : ι) (_ : i ∈ S) : ContinuousOn
      (fun zw : ℂ × ℂ => zw.2 ^ b (Q i) *
        ((P i).eval zw.1 * Complex.exp ((E (Q i)).eval zw.1))) K := by
    apply ContinuousOn.mul
    · exact (continuousOn_zpow₀ _).comp continuous_snd.continuousOn (fun zw h => hw zw h)
    · exact ((P i).continuous.comp continuous_fst).continuousOn.mul
        ((Complex.continuous_exp.comp ((E (Q i)).continuous.comp continuous_fst)).continuousOn)
  have h := Analytic.finite_weight_uniform S (fun i => (a (Q i) - a q₀).toNat) _ K hK hc
    (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
  rw [show (family E S P Q a b q₀ 0) = _ from funext (family_at_zero E S P Q a b q₀ hmin)]
  have hs : S.filter (fun i => (a (Q i) - a q₀).toNat = 0) =
      S.filter (fun i => a (Q i) = a q₀) :=
    Finset.filter_congr fun i hi => by
      have := hmin i hi
      omega
  rwa [hs] at h

/-- The family is jointly holomorphic at every point with `w ≠ 0`,
including where `t = 0`. -/
theorem analyticAt_family (E : G →+ Polynomial ℂ) {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℂ) (Q : ι → G) (a b : G →+ ℤ) (q₀ : G)
    (tzw : ℂ × (ℂ × ℂ)) (hw : tzw.2.2 ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => family E S P Q a b q₀ x.1 x.2) tzw := by
  unfold family
  apply Finset.analyticAt_fun_sum
  intro i _
  have hz : AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => x.2.1) tzw :=
    analyticAt_fst.comp analyticAt_snd
  have hw' : AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => x.2.2) tzw :=
    analyticAt_snd.comp analyticAt_snd
  have hp : AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => (P i).eval x.2.1) tzw :=
    AnalyticAt.comp (f := fun x : ℂ × (ℂ × ℂ) => x.2.1)
      (AnalyticOnNhd.eval_polynomial (P i) tzw.2.1 (Set.mem_univ _)) hz
  have hq : AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => (E (Q i)).eval x.2.1) tzw :=
    AnalyticAt.comp (f := fun x : ℂ × (ℂ × ℂ) => x.2.1)
      (AnalyticOnNhd.eval_polynomial (E (Q i)) tzw.2.1 (Set.mem_univ _)) hz
  exact (analyticAt_fst.pow _).mul ((hw'.zpow hw).mul (hp.mul hq.cexp'))

/-- For nonzero parameters the normalized family is a nonzero constant times the twist. -/
theorem family_eq_twist (E : G →+ Polynomial ℂ) {m : ℕ}
    (P : Fin m → Polynomial ℂ) (Q : Fin m → G) (a b : G →+ ℤ) (q₀ : G)
    (hmin : ∀ i, a q₀ ≤ a (Q i)) (t w : ℂˣ) (z : ℂ) :
    family E Finset.univ P Q a b q₀ (t : ℂ) (z, w) =
      (t : ℂ) ^ (-a q₀) *
        eval E (twist (weightCharacter a b t w) (Presentation.formalSum P Q)) z := by
  simp only [Presentation.formalSum, map_sum, Finset.sum_apply, Finset.mul_sum]
  unfold family
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_twist_single]
  have he : ((a (Q i) - a q₀).toNat : ℤ) = a (Q i) - a q₀ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i))
  rw [← zpow_natCast (t : ℂ), he, sub_eq_neg_add, zpow_add₀ t.ne_zero]
  change _ = (t : ℂ) ^ (-a q₀) *
    (((↑(t ^ a (Q i) * w ^ b (Q i)) : ℂ)) *
      ((P i).eval z * Complex.exp ((E (Q i)).eval z)))
  push_cast
  ring

/-- Every zero of a nonzero-parameter normalized twist is simple. -/
theorem family_simple_zeros (E : G →+ Polynomial ℂ) (hE : Function.Injective E)
    (hnorm : ∀ γ, (E γ).eval 0 = 0) {m : ℕ}
    (P : Fin m → Polynomial ℂ) (Q : Fin m → G) (A B : Formal G)
    (a b : G →+ ℤ) (q₀ : G) (hmin : ∀ i, a q₀ ≤ a (Q i))
    (hF : eval E (Presentation.formalSum P Q) ≠ 0)
    (heq : SolvesSecondOrder (eval E (Presentation.formalSum P Q)) (eval E A) (eval E B))
    (t w : ℂˣ) {z : ℂ}
    (hz : family E Finset.univ P Q a b q₀ (t : ℂ) (z, w) = 0) :
    analyticOrderAt (fun x => family E Finset.univ P Q a b q₀ (t : ℂ) (x, w)) z = 1 := by
  let c := (t : ℂ) ^ (-a q₀)
  let g := eval E (twist (weightCharacter a b t w) (Presentation.formalSum P Q))
  have hc : c ≠ 0 := zpow_ne_zero _ t.ne_zero
  have hfamily : (fun x => family E Finset.univ P Q a b q₀ (t : ℂ) (x, w)) =
      (fun _ => c) * g := funext (family_eq_twist E P Q a b q₀ hmin t w)
  have hgz : g z = 0 := by
    rw [family_eq_twist E P Q a b q₀ hmin t w] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc
  rw [hfamily, HITWVerified.nonvanishing_factor_order _ _ z analyticAt_const
    (analyticAt_eval E _ _) hc]
  exact simple_zeros_of_twist E hE hnorm (weightCharacter a b t w) _ A B hF heq hgz

/-- The edge polynomial, in `x` with polynomial coefficients in `z`. -/
def edgePolynomial {ι : Type*} (S : Finset ι) (P : ι → Polynomial ℂ) (j : ι → ℕ) :
    Polynomial (Polynomial ℂ) :=
  ∑ i ∈ S, monomial (j i) (P i)

/-- Distinct exponents at parameter `j i` give that exact polynomial coefficient. -/
theorem edgePolynomial_coeff {ι : Type*} (S : Finset ι) (P : ι → Polynomial ℂ)
    (j : ι → ℕ) (hj : Set.InjOn j (↑S : Set ι)) {i : ι} (hi : i ∈ S) :
    (edgePolynomial S P j).coeff (j i) = P i := by
  classical
  rw [edgePolynomial, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    have hne : j k ≠ j i := fun h => hki (hj hk hi h)
    simp [coeff_monomial, hne]
  · exact fun h => (h hi).elim

/-- Equation (edge): the minimum-weight terms factor into the nonvanishing
prefactor and a polynomial in `w exp(u(z))`. -/
theorem edge_factor (E : G →+ Polynomial ℂ) {ι : Type*} (S : Finset ι)
    (P : ι → Polynomial ℂ) (Q : ι → G) (b : G →+ ℤ) (q₀ u : G) (j : ι → ℕ)
    (hb : b u = 1) (hparam : ∀ i ∈ S, Q i = q₀ + j i • u)
    (z w : ℂ) (hw : w ≠ 0) :
    (∑ i ∈ S, w ^ b (Q i) * ((P i).eval z * Complex.exp ((E (Q i)).eval z))) =
      (w ^ b q₀ * Complex.exp ((E q₀).eval z)) *
        (edgePolynomial S P j).eval₂ (evalRingHom z) (w * Complex.exp ((E u).eval z)) := by
  rw [edgePolynomial, eval₂_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hparam i hi]
  simp only [map_add, map_nsmul, hb, nsmul_one, Polynomial.eval_add, Complex.exp_add,
    eval₂_monomial, Polynomial.coe_evalRingHom]
  have hz : (j i • E u).eval z = j i • (E u).eval z :=
    map_nsmul (evalRingHom z) (j i) (E u)
  rw [hz, Complex.exp_nsmul, zpow_add₀ hw, zpow_natCast, mul_pow]
  ring

end
end HITW.Degeneration
