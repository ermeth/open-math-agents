import OMAReductions.R_oeis_a339676_R1

-- Step oeis-a339676.R1.H1: hypothesis H1 of reduction oeis-a339676.R1
-- Credit: @ermeth

theorem OMA.solution : OMA.R_oeis_a339676_R1.H1 := by
  have h : ∀ n < 26, ∀ k < 11, 2 ≤ n → 5 ≤ k → (Nat.digits 10 (n ^ k)).reverse ≠ Nat.digits 10 (n ^ k) := by
    decide +kernel
  intro n h1 h2 k h3 h4
  exact h n (by omega) k (by omega) h1 h3
