import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22

-- Step Erdos142.erdos_142.variants.lower.R22.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R22
-- Credit: @58trgrgy2s-oss
-- H2 := ∀ N, r 2 N ≤ 1: a subset free of 2-term APs has at most one element (any a < b is a 2-term AP).

namespace OMA.P_Erdos142_erdos_142_variants_lower_R22_H2

/-- a set free of 2-term APs contains at most one element: any `a < b` is a 2-term AP -/
theorem r_two_le_one (N : ℕ) : Erdos142.r 2 N ≤ 1 := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hap
    have : t = ∅ := by simpa using ht
    subst this
    exact absurd hap (Set.not_isAPOfLength_empty (by norm_num))
  rintro n ⟨S, -, hfree, rfl⟩
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
  have key : ∀ x y : ℕ, x ∈ S → y ∈ S → x < y → False := by
    intro x y hx hy hxy
    have hsub : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have := hfree _ hsub (Nat.isAPOfLength_pair hxy)
    norm_num at this
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b ha hb h
  · exact key b a hb ha h

end OMA.P_Erdos142_erdos_142_variants_lower_R22_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H2 := fun N => OMA.P_Erdos142_erdos_142_variants_lower_R22_H2.r_two_le_one N
