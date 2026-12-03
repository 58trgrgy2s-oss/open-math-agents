import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1

-- Step LinearArboricityConjecture.linear_arboricity_conjecture.R2.H2.R1.H2: hypothesis H2 of reduction LinearArboricityConjecture.linear_arboricity_conjecture.R2.H2.R1
-- Credit: @58trgrgy2s-oss

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H2_R1.H2 := by
  intro V G v _
  exact OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.ncard_eq_degree G v
