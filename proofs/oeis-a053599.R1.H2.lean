import OMAReductions.R_oeis_a053599_R1

open OMA.S_oeis_a053599 in
theorem OMA.solution : OMA.R_oeis_a053599_R1.H2 := by
  show b 1 = 0
  classical
  unfold b bset
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S hS ⟨m, hm, L, hL, hlt, h⟩
  have hsub := Finset.mem_powerset.mp hS
  have h1 := Finset.mem_Icc.mp (hsub hm)
  have h2 := Finset.mem_Icc.mp (hsub hL)
  omega
