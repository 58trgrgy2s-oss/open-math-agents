import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H1.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H1.R3
-- Credit: @58trgrgy2s-oss
-- Split A into the part below 4 * (N / 4), covered by the images of the four quarter blocks,
-- and the part above, which lies in an interval with at most 3 elements.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro N A hN hA
  have hq : 0 < N / 4 := by omega
  refine ⟨fun t ht => ?_, ?_⟩
  · interval_cases t <;> omega
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := A) (fun x => x < 4 * (N / 4))
    have h2 : (A.filter (fun x => ¬ x < 4 * (N / 4))).card ≤ 3 := by
      calc (A.filter (fun x => ¬ x < 4 * (N / 4))).card
          ≤ (Finset.Ico (4 * (N / 4)) N).card := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_filter] at hx
            have hxN := hA hx.1
            rw [Finset.mem_range] at hxN
            rw [Finset.mem_Ico]
            omega
        _ = N - 4 * (N / 4) := Nat.card_Ico _ _
        _ ≤ 3 := by omega
    have h1 : (A.filter (fun x => x < 4 * (N / 4))).card ≤
        ∑ t ∈ Finset.range 4,
          ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card := by
      calc (A.filter (fun x => x < 4 * (N / 4))).card
          ≤ ((Finset.range 4).biUnion (fun t =>
              ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).image
                (fun i => t * (N / 4) + i * 1))).card := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_biUnion]
            refine ⟨x / (N / 4), ?_, ?_⟩
            · rw [Finset.mem_range]
              exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx.2)
            · rw [Finset.mem_image]
              refine ⟨x % (N / 4), ?_, ?_⟩
              · rw [Finset.mem_filter, Finset.mem_range]
                refine ⟨Nat.mod_lt _ hq, ?_⟩
                rw [mul_one, Nat.div_add_mod']
                exact hx.1
              · rw [mul_one, Nat.div_add_mod']
        _ ≤ ∑ t ∈ Finset.range 4,
              (((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).image
                (fun i => t * (N / 4) + i * 1)).card := Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.range 4,
              ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card :=
            Finset.sum_le_sum (fun t _ => Finset.card_image_le)
    omega
