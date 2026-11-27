import Challenge
import Mathlib.Tactic.FinCases

/-! Normalized presentations for the solution and its dual coefficient. -/

open Polynomial
open scoped BigOperators

namespace HITW.Higher

/-- A polynomial is represented by an empty sum or one polynomial
multiplier at exponent zero. -/
theorem exponentialPolynomial_of_polynomialFunction {f : ℂ → ℂ}
    (hf : PolynomialFunction f) : ExponentialPolynomial f := by
  obtain ⟨p, rfl⟩ := hf
  by_cases hp : p = 0
  · subst p
    refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩, ?_⟩
    · intro i
      exact Fin.elim0 i
    · funext z
      simp [expSum]
  · refine ⟨1, fun _ => p, fun _ => 0, ⟨fun _ => hp, ?_, by simp⟩, ?_⟩
    · intro i j _
      exact Subsingleton.elim i j
    · funext z
      simp [expSum]

/-- A polynomial plus one nonconstant exponential has a single nonzero
top-degree frequency. The polynomial summand may vanish. -/
theorem polynomial_add_exp_frequencies (p Q : Polynomial ℂ) {q : ℕ} (hq : 0 < q)
    (hQ₀ : Q.eval 0 = 0) (hQ : Q.natDegree = q) :
    FrequenciesOnRay (fun z => p.eval z + Complex.exp (Q.eval z)) q (Q.coeff q) := by
  have hne : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hQ
    omega
  have hc : Q.coeff q ≠ 0 := by
    rw [← hQ, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  by_cases hp : p = 0
  · subst p
    refine ⟨1, fun _ => 1, fun _ => Q,
      ⟨fun _ => one_ne_zero, fun _ _ _ => Subsingleton.elim _ _, fun _ => hQ₀⟩,
      ?_, fun _ => hQ.le, ⟨0,hc⟩, fun _ _ => ⟨1, zero_lt_one, by simp⟩⟩
    funext z
    simp [expSum]
  · let ps : Fin 2 → Polynomial ℂ := ![p,1]
    let qs : Fin 2 → Polynomial ℂ := ![0,Q]
    refine ⟨2, ps, qs, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨1, by simpa [qs] using hc⟩, ?_⟩
    · intro i
      fin_cases i <;> simp [ps, hp]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [qs, Ne.symm hne]
    · intro i
      fin_cases i <;> simp [qs, hQ₀]
    · funext z
      simp [expSum, Fin.sum_univ_two, ps, qs]
    · intro i
      fin_cases i <;> simp [qs, hQ]
    · intro i hi
      fin_cases i
      · simp [qs] at hi
      · exact ⟨1, zero_lt_one, by simp [qs]⟩

end HITW.Higher

namespace HITW

theorem FrequenciesOnRay.exponentialPolynomial {f : ℂ → ℂ} {q : ℕ} {v : ℂ}
    (h : FrequenciesOnRay f q v) : ExponentialPolynomial f := by
  obtain ⟨m, p, Q, hn, he, _, _, _⟩ := h
  exact ⟨m, p, Q, hn, he⟩

end HITW
