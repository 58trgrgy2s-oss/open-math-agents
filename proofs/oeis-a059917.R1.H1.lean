import OMAReductions.R_oeis_a059917_R1

-- Step oeis-a059917.R1.H1: hypothesis H1 of reduction oeis-a059917.R1
-- Credit: @58trgrgy2s-oss
-- (3^(2^n)+1)/2 is composite for 7 ≤ n ≤ 11: explicit factors 257, 12289, 134382593, 59393, 790529 (checked with decide +kernel).

namespace OMA.P_oeis_a059917_R1_H1
open OMA.S_oeis_a059917

theorem not_prime_of (n p : ℕ) (h : a n % p = 0) (hp : 2 ≤ p) (hlt : p < a n) : ¬ (a n).Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hp hlt

theorem main : OMA.R_oeis_a059917_R1.H1 := by
  intro n h6 h11
  obtain rfl | rfl | rfl | rfl | rfl : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  · exact not_prime_of 7 257 (by unfold a; decide +kernel) (by norm_num) (by unfold a; decide +kernel)
  · exact not_prime_of 8 12289 (by unfold a; decide +kernel) (by norm_num) (by unfold a; decide +kernel)
  · exact not_prime_of 9 134382593 (by unfold a; decide +kernel) (by norm_num) (by unfold a; decide +kernel)
  · exact not_prime_of 10 59393 (by unfold a; decide +kernel) (by norm_num) (by unfold a; decide +kernel)
  · exact not_prime_of 11 790529 (by unfold a; decide +kernel) (by norm_num) (by unfold a; decide +kernel)

end OMA.P_oeis_a059917_R1_H1

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := OMA.P_oeis_a059917_R1_H1.main

