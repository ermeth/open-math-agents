import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H2 := by
  rintro p e - - hp ⟨k, rfl⟩
  have h4 : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    have : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp]
    rw [this, hp]; simp
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
