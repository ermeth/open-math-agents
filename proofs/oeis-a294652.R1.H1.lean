import OMAReductions.R_oeis_a294652_R1

-- Step oeis-a294652.R1.H1: hypothesis H1 of reduction oeis-a294652.R1
-- Credit: @ermeth

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  intro k h1 h2
  interval_cases k <;> decide +kernel
