import Verified.AlternativeDifferential

/-! Compact-surface-free ramification for a binomial edge equation. -/

open Filter Set Polynomial
open scoped Topology

namespace HITW.RationalBranch

/-- Pull a branch back through a power of its nonzero parameter. -/
private theorem branch_power_pullback {F : ℂ × ℂ → ℂ} (b : Section3.Branch F)
    {n : ℕ} (hn : 0 < n) :
    Nonempty (Section3.Branch (fun zw => F (zw.1, zw.2 ^ n))) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (b.w 0) hn
  have hane : a ≠ 0 := fun h => b.w_ne (by rw [← ha,h,zero_pow hn.ne'])
  let p : ℂ → ℂ := fun u => u ^ n
  have hp : AnalyticAt ℂ p a := analyticAt_id.pow _
  have hp' : deriv p a ≠ 0 := by
    rw [(hasDerivAt_pow n a).deriv]
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ hane)
  let r := hp.hasStrictDerivAt.localInverse _ _ _ hp'
  have hr : AnalyticAt ℂ r (b.w 0) := by
    rw [← show p a = b.w 0 from ha]
    exact hp.analyticAt_localInverse hp'
  have hra : r (b.w 0) = a := by
    rw [← show p a = b.w 0 from ha]
    exact (hp.hasStrictDerivAt.eventually_left_inverse hp').self_of_nhds
  have hrp : ∀ᶠ y in 𝓝 (b.w 0), p (r y) = y := by
    rw [← show p a = b.w 0 from ha]
    exact hp.hasStrictDerivAt.eventually_right_inverse hp'
  let w := r ∘ b.w
  have hw : AnalyticAt ℂ w 0 := hr.comp b.analytic_w
  have hw₀ : w 0 = a := hra
  have hpow : (fun s => w s ^ n) =ᶠ[𝓝 (0 : ℂ)] b.w :=
    b.analytic_w.continuousAt.tendsto.eventually hrp
  have hpA : AnalyticAt ℂ (fun y => p y - b.w 0) (w 0) := by
    rw [hw₀]
    exact hp.sub analyticAt_const
  have hpO : analyticOrderAt (fun y => p y - b.w 0) (w 0) = 1 := by
    rw [hw₀]
    apply (hp.sub analyticAt_const).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · exact sub_eq_zero.mpr ha
    · change deriv (fun y => p y - b.w 0) a ≠ 0
      rwa [deriv_sub_const]
  have hcomp := hpA.analyticOrderAt_comp hw
  rw [hpO, one_mul] at hcomp
  have heq : (fun y => p y - b.w 0) ∘ w =ᶠ[𝓝 (0 : ℂ)] (fun s => b.w s - b.w 0) :=
    hpow.mono fun s hs => by simpa [Function.comp_def, p] using congrArg (fun y => y-b.w 0) hs
  refine ⟨{
    z := b.z
    w := w
    analytic_z := b.analytic_z
    analytic_w := hw
    w_ne := fun h => hane (hw₀.symm.trans h)
    zero := ?_
    injective_pair := ?_
    degree := b.degree
    degree_ge := b.degree_ge
    order_eq := ?_ }⟩
  · filter_upwards [hpow, b.zero] with s hs hf
    simpa [hs] using hf
  · obtain ⟨U,hU,hInj⟩ := b.injective_pair
    refine ⟨U ∩ {s | w s ^ n = b.w s}, inter_mem hU hpow, ?_⟩
    intro s hs t ht hh
    apply hInj ⟨hs.1.1,hs.2⟩ ⟨ht.1.1,ht.2⟩
    have hz_eq : b.z s = b.z t := congrArg (fun v : ℂ × ℂ => v.1) hh
    exact Prod.ext hz_eq
      (hs.1.2.symm.trans ((congrArg (fun v : ℂ × ℂ => v.2 ^ n) hh).trans ht.1.2))
  · rw [← hcomp, analyticOrderAt_congr heq, b.order_eq]

/-- Every genuine binomial edge equation of degree at least two in its
exponential exponent admits a ramified branch, whatever the gap in lattice steps. -/
theorem branch_of_binomial (A B Q : Polynomial ℂ) {n : ℕ} (hn : 0 < n)
    (hA : A ≠ 0) (hB : B ≠ 0) (hQ : 2 ≤ Q.natDegree) :
    Nonempty (Section3.Branch (fun zw : ℂ × ℂ =>
      (C B * X^n - C A : Polynomial (Polynomial ℂ)).eval₂ (evalRingHom zw.1)
        (zw.2 * Complex.exp (Q.eval zw.1)))) := by
  let Q' := C (n : ℂ) * Q
  have hQ' : 2 ≤ Q'.natDegree := by
    change 2 ≤ (C (n : ℂ) * Q).natDegree
    rw [natDegree_C_mul (by exact_mod_cast hn.ne')]
    exact hQ
  obtain ⟨b⟩ := branch_of_rational_root A B Q' (C B * X - C A) hA hB hQ' (by
    intro z _ hb
    simp [mul_div_cancel₀ _ hb])
  have h := branch_power_pullback b hn
  have he : (fun zw : ℂ × ℂ =>
      (C B * X^n - C A : Polynomial (Polynomial ℂ)).eval₂ (evalRingHom zw.1)
        (zw.2 * Complex.exp (Q.eval zw.1))) =
      (fun zw : ℂ × ℂ =>
      (C B * X - C A : Polynomial (Polynomial ℂ)).eval₂ (evalRingHom zw.1)
        (zw.2 ^ n * Complex.exp (Q'.eval zw.1))) := by
    funext zw
    simp [Q', Complex.exp_nat_mul, mul_pow]
  rw [he]
  exact h

end HITW.RationalBranch
