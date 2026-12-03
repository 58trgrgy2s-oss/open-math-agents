import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

-- Step ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H2.R1.H1: hypothesis H1 of reduction ConjugacyClassSizes.conjClassSizes_iff_sym_three.R1.H2.R1
-- Credit: @58trgrgy2s-oss

namespace OMA.W13CCS

theorem odd_prime_dvd (G : Type) [Group G] [Fintype G] [Nontrivial G]
    (hc : Subgroup.center G = ⊥) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
  have hN : Nat.card G ≠ 0 := Nat.card_pos.ne'
  by_cases h1 : ordCompl[2] (Nat.card G) = 1
  · exfalso
    have hpow : Nat.card G = 2 ^ (Nat.card G).factorization 2 := by
      have := Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) 2
      rw [h1, mul_one] at this
      exact this.symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP : IsPGroup 2 G := IsPGroup.of_card hpow
    have hnt := hP.center_nontrivial
    rw [hc] at hnt
    obtain ⟨a, b, hab⟩ := hnt
    apply hab
    have ha := a.2
    have hb := b.2
    rw [Subgroup.mem_bot] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  · refine ⟨(ordCompl[2] (Nat.card G)).minFac, Nat.minFac_prime h1, ?_, ?_⟩
    · have hnd : ¬ 2 ∣ ordCompl[2] (Nat.card G) := Nat.not_dvd_ordCompl Nat.prime_two hN
      rcases Nat.even_or_odd (ordCompl[2] (Nat.card G)).minFac with he | ho
      · exfalso
        apply hnd
        exact (even_iff_two_dvd.mp he).trans (Nat.minFac_dvd _)
      · exact ho
    · exact (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd _ _)

end OMA.W13CCS

theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1 := by
  unfold OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H1
  intro H G _ _ _ hd hrat hc he
  obtain ⟨p, hp, hpo, hpd⟩ := OMA.W13CCS.odd_prime_dvd G hc
  have hN : 0 < Nat.card G := Nat.card_pos
  refine H G hd hrat hc he ?_ ⟨p, hp, hpo, hpd⟩ ?_ ?_
  · have h2 : 2 ∣ Nat.card G := even_iff_two_dvd.mp he
    have hcop : Nat.Coprime 2 p := by
      rw [Nat.coprime_two_left]
      exact hpo
    have h2p : 2 * p ∣ Nat.card G := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hpd
    have hp3 : 3 ≤ p := by
      rcases hpo with ⟨k, hk⟩
      have := hp.two_le
      omega
    have := Nat.le_of_dvd hN h2p
    omega
  · by_contra hcon
    push_neg at hcon
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    have hmem : ∀ z : G, z ∈ Subgroup.center G := by
      intro z
      rw [Subgroup.mem_center_iff]
      intro g
      exact hcon g z
    rw [hc] at hmem
    apply hab
    have ha := hmem a
    have hb := hmem b
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  · intro x
    have hcop : (Nat.card G).Coprime (Nat.card G - 1) := by
      rw [Nat.coprime_self_sub_right (by omega)]
      exact Nat.coprime_one_right _
    have hx : x ^ (Nat.card G - 1) = x⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact pow_card_eq_one'
    have := hrat x (Nat.card G - 1) hcop
    rw [hx] at this
    exact this
