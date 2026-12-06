import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R2_H2_R1.H2 := by
  intro A N
  classical
  rw [id, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [Set.mem_inter_iff, Finset.mem_Icc, Set.mem_Icc] <;> tauto
