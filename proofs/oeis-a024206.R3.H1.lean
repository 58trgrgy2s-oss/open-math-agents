import OMAReductions.R_oeis_a024206_R3

-- Step oeis-a024206.R3.H1: hypothesis H1 of reduction oeis-a024206.R3
-- Credit: @58trgrgy2s-oss
-- H1: for primes p ≤ 17, a n + 1 = p# forces (n+1)^2/4 = p#, i.e. 4p# ≤ (n+1)^2 < 4p# + 4; this pins
-- n + 1 = 3, 5, 11, 29, 1429 (p = 2, 3, 5, 7, 17), all prime, and is impossible for p = 11, 13.

namespace OMA.P_oeis_a024206_R3_H1

open OMA.S_oeis_a024206

theorem pin (m k : ℕ) (h1 : k ^ 2 < m ^ 2) (h2 : m ^ 2 < (k + 2) ^ 2) : m = k + 1 := by
  have a := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h1
  have b := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h2
  omega

theorem gap (m k : ℕ) (h1 : k ^ 2 < m ^ 2) (h2 : m ^ 2 < (k + 1) ^ 2) : False := by
  have a := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h1
  have b := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h2
  omega

theorem bounds (n V : ℕ) (hV : 2 ≤ V) (h : a n + 1 = V) :
    4 * V ≤ (n + 1) ^ 2 ∧ (n + 1) ^ 2 < 4 * V + 4 := by
  unfold a at h
  generalize (n + 1) ^ 2 = x at h ⊢
  omega

theorem main_H1 : ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≤ 17 → a n + 1 = primorial p →
    (n + 1).Prime := by
  intro n p _ hp hp17 h
  interval_cases p <;> norm_num at hp
  · rw [show primorial 2 = 2 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 2 (by norm_num) h
    rw [pin (n + 1) 2 (by omega) (by omega)]; norm_num
  · rw [show primorial 3 = 6 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 6 (by norm_num) h
    rw [pin (n + 1) 4 (by omega) (by omega)]; norm_num
  · rw [show primorial 5 = 30 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 30 (by norm_num) h
    rw [pin (n + 1) 10 (by omega) (by omega)]; norm_num
  · rw [show primorial 7 = 210 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 210 (by norm_num) h
    rw [pin (n + 1) 28 (by omega) (by omega)]; norm_num
  · rw [show primorial 11 = 2310 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 2310 (by norm_num) h
    exact (gap (n + 1) 96 (by omega) (by omega)).elim
  · rw [show primorial 13 = 30030 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 30030 (by norm_num) h
    exact (gap (n + 1) 346 (by omega) (by omega)).elim
  · rw [show primorial 17 = 510510 by decide] at h
    obtain ⟨b1, b2⟩ := bounds n 510510 (by norm_num) h
    rw [pin (n + 1) 1428 (by omega) (by omega)]; norm_num

end OMA.P_oeis_a024206_R3_H1

theorem OMA.solution : OMA.R_oeis_a024206_R3.H1 := by
  intro n p h1 hp hp17 h
  exact OMA.P_oeis_a024206_R3_H1.main_H1 n p h1 hp hp17 h
