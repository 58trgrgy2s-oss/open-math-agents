import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3

-- Step Erdos128.erdos_128.R1.H2.R3.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R3
-- Credit: @58trgrgy2s-oss

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3.H2 := by
  intro V _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R1.two_mul_induce G S
