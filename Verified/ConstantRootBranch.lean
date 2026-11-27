import Verified.BranchContradiction
import Verified.Independence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial

/-! The branch lemma for a constant nonzero algebraic root. -/

open Filter Topology Set Polynomial

namespace HITW.Section3

/-- If the edge polynomial has a constant nonzero root in `x`, the branch
comes from a critical point of `Q`. This includes the manuscript's vertical-edge example. -/
theorem branch_of_constant_root (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
    (hQ : 2 ≤ Q.natDegree) (c : ℂ) (hc : c ≠ 0)
    (hP : ∀ z : ℂ, P.eval₂ (evalRingHom z) c = 0) :
    Nonempty (Branch (fun zw => P.eval₂ (evalRingHom zw.1)
      (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  have hdegree : 0 < Q.derivative.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_derivative]
    omega
  obtain ⟨a, ha⟩ := Complex.exists_root hdegree
  let z : ℂ → ℂ := fun s => a + s
  let w : ℂ → ℂ := fun s => c * Complex.exp (-Q.eval (z s))
  have hz (s : ℂ) : AnalyticAt ℂ z s := analyticAt_const.add analyticAt_id
  have hza (s : ℂ) : HasDerivAt z 1 s := by
    simpa [z] using (hasDerivAt_id s).const_add a
  have hw (s : ℂ) : AnalyticAt ℂ w s := by
    have hp := AnalyticAt.comp (f := z)
      (AnalyticOnNhd.eval_polynomial Q (z s) (mem_univ _)) (hz s)
    exact analyticAt_const.mul hp.neg.cexp'
  have hwderiv (s : ℂ) :
      HasDerivAt w (c * (Complex.exp (-Q.eval (z s)) * (-Q.derivative.eval (z s)))) s := by
    have hp := (Q.hasDerivAt (z s)).comp s (hza s)
    have he := hp.neg.cexp.const_mul c
    simpa [w, Function.comp_def] using he
  have hw₀ : w 0 ≠ 0 := mul_ne_zero hc (Complex.exp_ne_zero _)
  have hd₀ : deriv w 0 = 0 := by
    have ha' : Q.derivative.eval a = 0 := ha
    rw [(hwderiv 0).deriv]
    simp [z, ha']
  let f := fun s => w s - w 0
  have hfa : AnalyticAt ℂ f 0 := (hw 0).sub analyticAt_const
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    have hwloc : w =ᶠ[𝓝 (0 : ℂ)] (fun _ => w 0) :=
      (analyticOrderAt_eq_top.mp h).mono (fun s hs => sub_eq_zero.mp hs)
    have hwall : w = (fun _ => w 0) :=
      (show AnalyticOnNhd ℂ w univ from fun s _ => hw s).eq_of_eventuallyEq analyticOnNhd_const hwloc
    have hpol : Q.derivative = 0 := by
      apply zero_of_eval_zero
      intro y
      have hdy := (hwderiv (y-a)).deriv
      have hd : deriv w (y-a) = 0 := by rw [hwall, deriv_const]
      rw [hd] at hdy
      have hmul := (mul_eq_zero.mp hdy.symm).resolve_left hc
      have hp := (mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero _)
      have hza' : z (y-a) = y := by simp [z]
      simpa [hza'] using hp
    rw [hpol, degree_zero] at hdegree
    simp at hdegree
  have htwo : (↑(2 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfa).mpr
    intro i hi
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · simp [f]
    · simpa [f, deriv_sub_const] using hd₀
  let n := analyticOrderNatAt f 0
  have hn : (n : ℕ∞) = analyticOrderAt f 0 := Nat.cast_analyticOrderNatAt htop
  refine ⟨{
    z := z
    w := w
    analytic_z := hz 0
    analytic_w := hw 0
    w_ne := hw₀
    zero := ?_
    injective_pair := ?_
    degree := n
    degree_ge := ENat.natCast_le_natCast.mp (htwo.trans_eq hn.symm)
    order_eq := hn.symm }⟩
  · apply Eventually.of_forall
    intro s
    have he : w s * Complex.exp (Q.eval (z s)) = c := by
      rw [show w s = c * Complex.exp (-Q.eval (z s)) from rfl, mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    simpa only [he] using hP (z s)
  · refine ⟨univ, univ_mem, ?_⟩
    intro s _ t _ he
    exact add_left_cancel (congrArg Prod.fst he)

end HITW.Section3
