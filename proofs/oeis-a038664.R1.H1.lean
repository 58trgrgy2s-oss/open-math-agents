import OMAReductions.R_oeis_a038664_R1

-- Step oeis-a038664.R1.H1: hypothesis H1 of reduction oeis-a038664.R1
-- Credit: @58trgrgy2s-oss
-- First prime gap of size 2n for n ≤ 40 as explicit witness p; endpoints prime by norm_num, interior composite via Bool trial-division checker (decide +kernel).

namespace OMA.P_oeis_a038664_R1_H1

/-- Trial division: some `d' ∈ [d, d + f)` is a proper divisor of `q`. -/
def hf (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => (q % d == 0 && d < q) || hf q f (d + 1)

theorem hf_sound (q : ℕ) : ∀ (f d : ℕ), 2 ≤ d → hf q f d = true → ¬ q.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; simp [hf] at h
  | succ f ih =>
    intro d hd h
    simp only [hf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h1) hd h2
    · exact ih (d + 1) (by omega) h

/-- All of `p + 1, ..., p + len` have a proper divisor below `2 + 1000`. -/
def allC (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => hf (p + k + 1) 1000 2 && allC p k

theorem allC_sound (p : ℕ) : ∀ k, allC p k = true → ∀ i, 1 ≤ i → i ≤ k → ¬ (p + i).Prime := by
  intro k
  induction k with
  | zero => intro _ i h1 h2; omega
  | succ k ih =>
    intro h i h1 h2
    simp only [allC, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i (k + 1) with hi | hi
    · exact ih h.2 i h1 (by omega)
    · have : i = k + 1 := by omega
      subst this
      exact hf_sound _ 1000 2 le_rfl (by simpa [Nat.add_assoc] using h.1)

theorem gap_of (p n : ℕ) (hp : p.Prime) (hq : (p + 2 * n).Prime) (hc : allC p (2 * n - 1) = true) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 2 * n) ∧ ∀ q : ℕ, p < q → q < p + 2 * n → ¬Nat.Prime q := by
  refine ⟨p, hp, hq, fun q h1 h2 => ?_⟩
  have := allC_sound p _ hc (q - p) (by omega) (by omega)
  rwa [show p + (q - p) = q by omega] at this

theorem main : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h40
  interval_cases n
  · exact gap_of 3 1 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 7 2 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 23 3 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 89 4 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 139 5 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 199 6 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 113 7 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 1831 8 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 523 9 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 887 10 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 1129 11 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 1669 12 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 2477 13 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 2971 14 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 4297 15 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 5591 16 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 1327 17 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 9551 18 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 30593 19 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 19333 20 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 16141 21 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 15683 22 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 81463 23 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 28229 24 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 31907 25 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 19609 26 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 35617 27 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 82073 28 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 44293 29 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 43331 30 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 34061 31 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 89689 32 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 162143 33 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 134513 34 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 173359 35 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 31397 36 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 404597 37 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 212701 38 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 188029 39 (by norm_num) (by norm_num) (by decide +kernel)
  · exact gap_of 542603 40 (by norm_num) (by norm_num) (by decide +kernel)

end OMA.P_oeis_a038664_R1_H1

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := OMA.P_oeis_a038664_R1_H1.main

