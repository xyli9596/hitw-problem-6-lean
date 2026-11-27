import Verified.HigherConstruction
import Verified.HigherFrequencies
import Verified.PolynomialExponentialCharacteristic
import Verified.CharacteristicGrowthOrder

/-! The higher-order example in Section 5. -/

open Polynomial

namespace HITW.HigherConstruction

/-- Adding a polynomial to the exponential of a positive-degree
polynomial preserves its characteristic growth order. -/
theorem growthOrder_polynomial_add_exp (p Q : Polynomial ℂ) (hq : 0 < Q.natDegree) :
    growthOrder (fun z => p.eval z + Complex.exp (Q.eval z)) =
      (Q.natDegree : EReal) := by
  have hg : AnalyticOnNhd ℂ (fun z => Complex.exp (Q.eval z)) Set.univ :=
    fun z hz => (AnalyticOnNhd.eval_polynomial Q z hz).cexp'
  obtain ⟨c, C, hc, hC, h⟩ := exists_characteristic_exp_polynomial_bounds Q hq
  obtain ⟨c', C', hc', hC', h'⟩ := exists_characteristic_bounds_polynomial_add hg p hq hc hC h
  exact growthOrder_eq_of_characteristic_bounds hc' hC' h'

end HITW.HigherConstruction

namespace HITW

open HigherConstruction

/-- Proposition 1.3 of the A4 manuscript, with the explicit dual pair
from the construction in Section 5. -/
theorem proposition_1_3 : Proposition1_3 := by
  intro n q hn hq
  obtain ⟨U, V, hODE⟩ := exists_prescribed_coefficients hn hq
  let Q := prescribedExponent q
  let f (z : ℂ) := 1 + Complex.exp (Q.eval z)
  let A := prescribedCoefficients (n := n) q U V
  let j₁ : Fin n := ⟨1, by omega⟩
  let v := Q.coeff q
  have hq₀ : 0 < q := by omega
  have hQ₀ : Q.eval 0 = 0 := prescribedExponent_eval_zero hq₀
  have hQ : Q.natDegree = q := prescribedExponent_natDegree hq
  have hQneg : (-Q).natDegree = q := by simpa only [natDegree_neg] using hQ
  have hpos : 0 < Q.natDegree := hQ.symm ▸ hq₀
  have hposneg : 0 < (-Q).natDegree := hQneg.symm ▸ hq₀
  have hv : v ≠ 0 := by
    change Q.coeff q ≠ 0
    rw [prescribedExponent_coeff hq]
    exact inv_ne_zero (by exact_mod_cast hq₀.ne')
  have hA₁ : A j₁ = fun z => (1 - V).eval z + Complex.exp ((-Q).eval z) := by
    funext z
    simp [A, j₁, Q, prescribedCoefficients]
  have hfRay : FrequenciesOnRay f q v := by
    simpa only [eval_one] using Higher.polynomial_add_exp_frequencies 1 Q hq₀ hQ₀ hQ
  have hARay : FrequenciesOnRay (A j₁) q (-v) := by
    rw [hA₁]
    simpa only [coeff_neg] using
      Higher.polynomial_add_exp_frequencies (1 - V) (-Q) hq₀ (by simp [hQ₀]) hQneg
  have hpoly (j : Fin n) (hj : j.val ≠ 1) : PolynomialFunction (A j) := by
    rcases j with ⟨j, hjn⟩
    rcases j with _ | _ | _ | j
    · exact ⟨-Q.derivative, by funext z; simp [A, Q, prescribedCoefficients]⟩
    · exact (hj rfl).elim
    · exact ⟨-U, by funext z; simp [A, prescribedCoefficients]⟩
    · exact ⟨0, by funext z; simp [A, prescribedCoefficients]⟩
  have hAexp (j : Fin n) : ExponentialPolynomial (A j) := by
    by_cases hj : j.val = 1
    · rw [show j = j₁ from Fin.ext hj]
      exact hARay.exponentialPolynomial
    · exact Higher.exponentialPolynomial_of_polynomialFunction (hpoly j hj)
  have hfg : growthOrder f = (q : EReal) := by
    simpa only [eval_one, hQ] using growthOrder_polynomial_add_exp 1 Q hpos
  have hAg : growthOrder (A j₁) = (q : EReal) := by
    rw [hA₁]
    simpa only [hQneg] using growthOrder_polynomial_add_exp (1 - V) (-Q) hposneg
  exact ⟨f, A, v, hv, hfRay.exponentialPolynomial, hAexp, hODE, hfg, hAg,
    hfRay, hARay, hpoly⟩

end HITW
