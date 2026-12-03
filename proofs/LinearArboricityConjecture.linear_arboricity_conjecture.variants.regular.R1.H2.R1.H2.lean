import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1

-- Step LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H2.R1.H2: hypothesis H2 of reduction LinearArboricityConjecture.linear_arboricity_conjecture.variants.regular.R1.H2.R1
-- Credit: @58trgrgy2s-oss

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1.H2 := by
  intro V G v _
  exact OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1.degree_eq_ncard G v
