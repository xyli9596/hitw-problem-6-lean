import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial

namespace HITW.Independence

/-- For normalized exponents, polynomial differentiation distinguishes the exponents. -/
theorem derivative_ne_of_normalized_ne {p q : ℂ[X]} (hp : p.eval 0 = 0)
    (hq : q.eval 0 = 0) (h : p ≠ q) : p.derivative ≠ q.derivative := by
  intro hderiv
  have hd : (p - q).derivative = 0 := by simp [hderiv]
  have hc := eq_C_of_derivative_eq_zero hd
  have hc₀ : (p - q).coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero, hp, hq]
  apply h
  simpa [hc₀, sub_eq_zero] using hc

/-- The new multiplier after applying D − q' to a term with exponent r. -/
private noncomputable def reduce (q r p : ℂ[X]) : ℂ[X] :=
  p.derivative + (r.derivative - q.derivative) * p

private theorem reduce_ne_zero {q r p : ℂ[X]} (hrq : r.derivative ≠ q.derivative)
    (hp : p ≠ 0) : reduce q r p ≠ 0 := by
  intro hz
  have hmul : p.derivative = -(r.derivative - q.derivative) * p := by
    rw [neg_mul, eq_neg_iff_add_eq_zero]
    exact hz
  have hdvd : p ∣ p.derivative := ⟨-(r.derivative - q.derivative), by
    rw [hmul, mul_comm]⟩
  have hderiv := eq_zero_of_dvd_of_degree_lt hdvd (degree_derivative_lt hp)
  exact mul_ne_zero (sub_ne_zero.mpr hrq) hp (by simpa [reduce, hderiv] using hz)

private theorem reduce_zero_sum {ι : Type*} (S : Finset ι) (P Q : ι → ℂ[X])
    (q : ℂ[X])
    (hz : ∀ z : ℂ, ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z) = 0) :
    ∀ z : ℂ, ∑ i ∈ S, (reduce q (Q i) (P i)).eval z * Complex.exp ((Q i).eval z) = 0 := by
  have hfun : (fun z : ℂ => ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z)) = 0 :=
    funext hz
  intro z
  have hd : HasDerivAt
      (fun z : ℂ => ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z))
      (∑ i ∈ S, ((P i).derivative.eval z * Complex.exp ((Q i).eval z) +
        (P i).eval z * (Complex.exp ((Q i).eval z) * (Q i).derivative.eval z))) z := by
    exact HasDerivAt.fun_sum fun i _ => ((P i).hasDerivAt z).mul ((Q i).hasDerivAt z).cexp
  have hsum := hd.deriv
  rw [hfun, deriv_zero] at hsum
  change 0 = _ at hsum
  calc
    (∑ i ∈ S, (reduce q (Q i) (P i)).eval z * Complex.exp ((Q i).eval z)) =
      (∑ i ∈ S, ((P i).derivative.eval z * Complex.exp ((Q i).eval z) +
        (P i).eval z * (Complex.exp ((Q i).eval z) * (Q i).derivative.eval z))) -
      q.derivative.eval z * (∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [reduce, eval_add, eval_sub, eval_mul]
        ring
    _ = 0 := by rw [← hsum, hz z, mul_zero, sub_zero]

/-- Distinct normalized polynomial exponents are linearly independent over polynomial
multipliers. Applying D − Q(a)' repeatedly kills the a term and preserves all other
nonzero terms, reducing the size of the sum. -/
theorem exp_polynomial_independent {ι : Type*} (S : Finset ι) (P Q : ι → ℂ[X])
    (hQ : Set.InjOn Q (↑S : Set ι)) (hnorm : ∀ i ∈ S, (Q i).eval 0 = 0)
    (hzero : (fun z : ℂ => ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z)) = 0) :
    ∀ i ∈ S, P i = 0 := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a S ha ih =>
    let k := (P a).natDegree + 1
    let P' := fun i => ((reduce (Q a) (Q i)) ^[k]) (P i)
    have hiter : ∀ (n : ℕ) (z : ℂ),
        ∑ i ∈ insert a S,
          (((reduce (Q a) (Q i)) ^[n]) (P i)).eval z * Complex.exp ((Q i).eval z) = 0 := by
      intro n
      induction n with
      | zero => exact congrFun hzero
      | succ n hn =>
        simpa only [Function.iterate_succ_apply'] using
          reduce_zero_sum (insert a S) (fun i => ((reduce (Q a) (Q i)) ^[n]) (P i)) Q (Q a) hn
    have hpa' : P' a = 0 := by
      have hreduce : reduce (Q a) (Q a) = (derivative : ℂ[X] → ℂ[X]) := by
        funext p
        simp [reduce]
      simpa only [P', hreduce] using
        (iterate_derivative_eq_zero (p := P a) (show (P a).natDegree < k from Nat.lt_succ_self _))
    have hzero' : (fun z : ℂ => ∑ i ∈ S, (P' i).eval z * Complex.exp ((Q i).eval z)) = 0 := by
      funext z
      have hz := hiter k z
      change ∑ i ∈ insert a S, (P' i).eval z * Complex.exp ((Q i).eval z) = 0 at hz
      simpa [Finset.sum_insert, ha, hpa'] using hz
    have hS : S ⊆ insert a S := Finset.subset_insert a S
    have hvanish := ih P' (hQ.mono hS) (fun i hi => hnorm i (hS hi)) hzero'
    have hP₀ : ∀ i ∈ S, P i = 0 := by
      intro i hi
      by_contra hp
      have hqi : Q i ≠ Q a := fun hc =>
        ha ((hQ (hS hi) (Finset.mem_insert_self a S) hc) ▸ hi)
      have hd := derivative_ne_of_normalized_ne (hnorm i (hS hi))
        (hnorm a (Finset.mem_insert_self a S)) hqi
      have hne : ∀ n : ℕ, ((reduce (Q a) (Q i)) ^[n]) (P i) ≠ 0 := by
        intro n
        induction n with
        | zero => exact hp
        | succ n hn =>
          rw [Function.iterate_succ_apply']
          exact reduce_ne_zero hd hn
      exact hne k (hvanish i hi)
    have hPₐ : P a = 0 := by
      apply zero_of_eval_zero
      intro z
      have hz := congrFun hzero z
      change ∑ i ∈ insert a S, (P i).eval z * Complex.exp ((Q i).eval z) = 0 at hz
      rw [Finset.sum_insert ha] at hz
      have hsum : ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z) = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [hP₀ i hi])
      simpa [hsum, Complex.exp_ne_zero] using hz
    intro i hi
    rcases Finset.mem_insert.mp hi with (rfl | hi')
    · exact hPₐ
    · exact hP₀ i hi'

end HITW.Independence
