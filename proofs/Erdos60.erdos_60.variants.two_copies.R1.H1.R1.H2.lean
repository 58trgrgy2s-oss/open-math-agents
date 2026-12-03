import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1

-- Step Erdos60.erdos_60.variants.two_copies.R1.H1.R1.H2: the upstream-proved ncard_eq_filter_card.

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1.H2 := by
  intro n F _ u v
  exact OMA.R_Erdos60_erdos_60_variants_two_copies_R1.ncard_eq_filter_card _ _ (fun _ => Iff.rfl)
