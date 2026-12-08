import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H1_R1

/-!
# OeisA17666.conjecture.R1.H2.R3.H1.R1.H1

If `b` is odd and not a square, the involution `d ↦ b / d` on the divisors of `b` has no fixed
point, so `b` has an even number of divisors. They are all odd, hence `σ 1 b` is even.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1.H1 := by
  intro b hb hs
  by_contra hsq
  have hb0 : b ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hb).elim
  have key : (∑ d ∈ b.divisors, (1 : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun d _ => b / d) ?_ ?_ ?_ ?_
    · intro d _; decide
    · intro d hd _ heq
      apply hsq
      refine ⟨d, ?_⟩
      have hdv := Nat.dvd_of_mem_divisors hd
      calc b = d * (b / d) := (Nat.mul_div_cancel' hdv).symm
        _ = d * d := by rw [heq]
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hb0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hb0
  have hσ : ((σ 1 b : ℕ) : ZMod 2) = ∑ d ∈ b.divisors, (1 : ZMod 2) := by
    rw [sigma_one_apply, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    exact (ZMod.natCast_eq_one_iff_odd).mpr (Odd.of_dvd_nat hb (Nat.dvd_of_mem_divisors hd))
  have h1 : ((σ 1 b : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).mpr hs
  rw [hσ, key] at h1
  exact absurd h1 (by decide)
