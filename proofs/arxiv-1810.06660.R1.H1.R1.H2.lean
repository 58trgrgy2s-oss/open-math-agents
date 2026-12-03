import OMAReductions.R_arxiv_1810_06660_R1_H1_R1

-- Step arxiv-1810.06660.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-1810.06660.R1.H1.R1
-- Credit: @58trgrgy2s-oss

theorem OMA.solution : OMA.R_arxiv_1810_06660_R1_H1_R1.H2 := by
  intro n k l m G _ hsrg hk hkn _ _ _ _ _
  exact OMA.R_arxiv_1810_06660_R1.lineGraph_chromaticNumber_eq_iff_colorable G hsrg.regular (by omega)
