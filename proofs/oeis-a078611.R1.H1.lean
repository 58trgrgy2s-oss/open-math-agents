import OMAReductions.R_oeis_a078611_R1

-- Step oeis-a078611.R1.H1: hypothesis H1 of reduction oeis-a078611.R1
-- Credit: @58trgrgy2s-oss
-- H1: every prime 3 < p ≤ 500 has k < p with p-k, p+k prime (table; trial division in the kernel).

namespace OMA.P_oeis_a078611_R1_H1

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- `w` is a proper divisor of `n` -/
def divB (n w : ℕ) : Bool := decide (1 < w) && decide (w < n) && n % w == 0

theorem not_prime_of_divB {n w : ℕ} (h : divB n w = true) : ¬ n.Prime := by
  simp only [divB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro hp
  rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h.2) with h' | h' <;> omega

def allOK (f : ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: l, n => f n k && allOK f l (n + 1)

theorem allOK_spec (f : ℕ → ℕ → Bool) : ∀ (l : List ℕ) (n i : ℕ) (hi : i < l.length),
    allOK f l n = true → f (n + i) (l[i]) = true := by
  intro l
  induction l with
  | nil => intro n i hi; simp at hi
  | cons k l ih =>
    intro n i hi h
    simp only [allOK, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) i (by simpa using hi) h.2
      simpa [show n + (i + 1) = n + 1 + i by omega] using this

set_option maxRecDepth 200000 in
def ws : List ℕ := [
  2, 2, 2, 4, 2, 3, 2, 6, 2, 6, 2, 3, 2, 6, 2, 12, 2, 3, 2, 6, 2, 5, 2, 3, 2,
  12, 2, 12, 2, 3, 2, 5, 2, 6, 2, 3, 2, 12, 2, 24, 2, 3, 2, 6, 2, 7, 2, 3, 2, 6,
  2, 5, 2, 3, 2, 12, 2, 18, 2, 3, 2, 5, 2, 6, 2, 3, 2, 12, 2, 6, 2, 3, 2, 7, 2,
  18, 2, 3, 2, 24, 2, 5, 2, 3, 2, 18, 2, 7, 2, 3, 2, 5, 2, 30, 2, 3, 2, 12, 2, 6,
  2, 3, 2, 6, 2, 30, 2, 3, 2, 24, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 24, 2,
  3, 2, 18, 2, 7, 2, 3, 2, 30, 2, 12, 2, 3, 2, 11, 2, 5, 2, 3, 2, 18, 2, 12, 2, 3,
  2, 5, 2, 6, 2, 3, 2, 7, 2, 36, 2, 3, 2, 30, 2, 13, 2, 3, 2, 6, 2, 5, 2, 3, 2,
  12, 2, 18, 2, 3, 2, 5, 2, 11, 2, 3, 2, 42, 2, 30, 2, 3, 2, 30, 2, 42, 2, 3, 2, 7,
  2, 5, 2, 3, 2, 11, 2, 12, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 60, 2, 3, 2, 30, 2,
  48, 2, 3, 2, 6, 2, 5, 2, 3, 2, 12, 2, 30, 2, 3, 2, 5, 2, 13, 2, 3, 2, 12, 2, 11,
  2, 3, 2, 6, 2, 7, 2, 3, 2, 6, 2, 5, 2, 3, 2, 12, 2, 42, 2, 3, 2, 5, 2, 6, 2,
  3, 2, 12, 2, 54, 2, 3, 2, 7, 2, 17, 2, 3, 2, 24, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3,
  2, 5, 2, 24, 2, 3, 2, 42, 2, 36, 2, 3, 2, 36, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2,
  7, 2, 18, 2, 3, 2, 5, 2, 30, 2, 3, 2, 11, 2, 7, 2, 3, 2, 36, 2, 18, 2, 3, 2, 6,
  2, 5, 2, 3, 2, 42, 2, 19, 2, 3, 2, 5, 2, 30, 2, 3, 2, 7, 2, 6, 2, 3, 2, 13, 2,
  30, 2, 3, 2, 36, 2, 5, 2, 3, 2, 30, 2, 17, 2, 3, 2, 5, 2, 24, 2, 3, 2, 18, 2, 13,
  2, 3, 2, 11, 2, 12, 2, 3, 2, 7, 2, 5, 2, 3, 2, 30, 2, 12, 2, 3, 2, 5, 2, 7, 2,
  3, 2, 12, 2, 24, 2, 3, 2, 19, 2, 18, 2, 3, 2, 24, 2, 5, 2, 3, 2, 18, 2, 11, 2, 3,
  2, 5, 2, 84, 2, 3, 2, 18, 2, 24, 2, 3, 2, 24, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2,
  12, 2, 13, 2, 3, 2, 5, 2, 54, 2, 3, 2, 12, 2, 17, 2, 3, 2, 7, 2, 42, 2]

def rowOK (n w : ℕ) : Bool := divB n w || (decide (0 < w) && decide (w < n) && ptest (n - w) && ptest (n + w))

theorem ws_length : ws.length = 497 := by decide +kernel

theorem ws_ok : allOK rowOK ws 4 = true := by decide +kernel

theorem row (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 500) : ∃ w, rowOK n w = true := by
  have hi : n - 4 < ws.length := by rw [ws_length]; omega
  have := allOK_spec rowOK ws 4 (n - 4) hi ws_ok
  rw [show 4 + (n - 4) = n by omega] at this
  exact ⟨_, this⟩

theorem main_H1 : ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 →
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  intro p hp h3 h500
  obtain ⟨w, hw⟩ := row p (by omega) h500
  simp only [rowOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases hw with hd | ⟨⟨⟨h0, hlt⟩, ha⟩, hb⟩
  · exact absurd hp (not_prime_of_divB hd)
  · exact ⟨w, h0, hlt, ptest_sound _ ha, ptest_sound _ hb⟩

end OMA.P_oeis_a078611_R1_H1

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro a b c d
  exact OMA.P_oeis_a078611_R1_H1.main_H1 a b c d
