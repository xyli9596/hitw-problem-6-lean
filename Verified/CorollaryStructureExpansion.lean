import Challenge
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! The expansion of the grouped exponential-polynomial form used in
Section 4, retaining the zero exponent and an exponent of degree `q`. -/

open Polynomial
open scoped BigOperators

namespace HITW.Corollary

/-- Expanding every lower-degree group in the HITW structure formula
gives one normalized presentation. The coefficient at degree `q`
distinguishes the groups and is nonzero off the constant term. -/
theorem exists_normalized_of_structural_sum (q m : ℕ) (hq : 0 < q) (hm : 0 < m)
    (c : ℂ) (hc : c ≠ 0) (w : Fin m → ℂ) (hw₀ : ∀ j, w j ≠ 0)
    (hw : Function.Injective w) (F : Fin m → ℂ → ℂ) (hF₀ : ∀ j, F j ≠ 0)
    (hF : ∀ j, ∃ (n : ℕ) (P R : Fin n → Polynomial ℂ),
      normalized P R ∧ F j = expSum P R ∧ ∀ i, (R i).natDegree < q) :
    ∃ (n : ℕ) (P Q : Fin n → Polynomial ℂ), normalized P Q ∧
      (fun z => c + ∑ j, F j z * Complex.exp (w j * z ^ q)) = expSum P Q ∧
      ∃ i₀ i, Q i₀ = 0 ∧ (Q i).natDegree = q := by
  classical
  choose n P R hPR hEq hlow using hF
  let T (j : Fin m) (i : Fin (n j)) := monomial q (w j) + R j i
  have hcoeff (j : Fin m) (i : Fin (n j)) : (T j i).coeff q = w j := by
    simp [T, coeff_eq_zero_of_natDegree_lt (hlow j i)]
  have hdegree (j : Fin m) (i : Fin (n j)) : (T j i).natDegree = q := by
    apply le_antisymm
    · exact natDegree_add_le_of_degree_le (natDegree_monomial_le _) (hlow j i).le
    · exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact hw₀ j)
  have hnorm (j : Fin m) (i : Fin (n j)) : (T j i).eval 0 = 0 := by
    simp [T, hq.ne', (hPR j).2.2 i]
  let I := Unit ⊕ (Σ j : Fin m, Fin (n j))
  let p : I → Polynomial ℂ := Sum.elim (fun _ => C c) (fun a => P a.1 a.2)
  let e : I → Polynomial ℂ := Sum.elim (fun _ => 0) (fun a => T a.1 a.2)
  have hpin : ∀ a, p a ≠ 0 := by
    intro a
    cases a with
    | inl a => simpa [p] using hc
    | inr a => exact (hPR a.1).1 a.2
  have hein : Function.Injective e := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr b =>
        exfalso
        apply hw₀ b.1
        have h := congrArg (fun p : Polynomial ℂ => p.coeff q) hab
        simpa [e, hcoeff] using h.symm
    | inr a =>
      cases b with
      | inl b =>
        exfalso
        apply hw₀ a.1
        have h := congrArg (fun p : Polynomial ℂ => p.coeff q) hab
        simpa [e, hcoeff] using h
      | inr b =>
        obtain ⟨j, i⟩ := a
        obtain ⟨k, l⟩ := b
        change T j i = T k l at hab
        have hjk : j = k := hw (by
          simpa only [hcoeff] using congrArg (fun p : Polynomial ℂ => p.coeff q) hab)
        subst k
        have hil := (hPR j).2.1 (add_left_cancel hab)
        subst l
        rfl
  have he0 : ∀ a, (e a).eval 0 = 0 := by
    intro a
    cases a with
    | inl a => simp [e]
    | inr a => exact hnorm a.1 a.2
  have hsum (z : ℂ) : (∑ a : I, (p a).eval z * Complex.exp ((e a).eval z)) =
      c + ∑ j, F j z * Complex.exp (w j * z ^ q) := by
    rw [Fintype.sum_sum_type]
    simp only [p, e, Sum.elim_inl, Sum.elim_inr, eval_C, eval_zero, Complex.exp_zero,
      mul_one, Fintype.sum_unique, Fintype.sum_sigma, add_right_inj]
    apply Finset.sum_congr rfl
    intro j _
    rw [hEq j, expSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [T, eval_add, eval_monomial, Complex.exp_add]
    ring
  let t := Fintype.equivFin I
  let Pf := p ∘ t.symm
  let Qf := e ∘ t.symm
  refine ⟨Fintype.card I, Pf, Qf, ⟨fun i => hpin _, hein.comp t.symm.injective, fun i => he0 _⟩,
    ?_, ?_⟩
  · funext z
    change _ = ∑ a, (p (t.symm a)).eval z * Complex.exp ((e (t.symm a)).eval z)
    rw [← hsum z]
    exact Fintype.sum_equiv t _ _ (fun a => by rw [t.symm_apply_apply])
  · let j : Fin m := ⟨0, hm⟩
    have hnonempty : Nonempty (Fin (n j)) := by
      by_contra h
      let : IsEmpty (Fin (n j)) := ⟨fun i => h ⟨i⟩⟩
      apply hF₀ j
      funext z
      rw [hEq j]
      simp [expSum]
    obtain ⟨i⟩ := hnonempty
    refine ⟨t (Sum.inl ()), t (Sum.inr ⟨j, i⟩), ?_, ?_⟩
    · simp [Qf, e]
    · simpa [Qf, e] using hdegree j i

end HITW.Corollary
