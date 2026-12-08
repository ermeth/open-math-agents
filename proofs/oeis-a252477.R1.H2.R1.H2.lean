import OMAReductions.R_oeis_a252477_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a252477_R1_H2_R1.H2 := by
  intro x h1 h2 hp
  interval_cases x <;> norm_num at hp
  · exact ⟨59, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨83, by norm_num⟩
  · exact ⟨89, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨103, by norm_num⟩
  · exact ⟨107, by norm_num⟩
  · exact ⟨109, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨127, by norm_num⟩
  · exact ⟨131, by norm_num⟩
  · exact ⟨137, by norm_num⟩
  · exact ⟨139, by norm_num⟩
  · exact ⟨149, by norm_num⟩
  · exact ⟨151, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨179, by norm_num⟩
  · exact ⟨181, by norm_num⟩
  · exact ⟨191, by norm_num⟩
