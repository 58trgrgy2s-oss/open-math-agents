import OMAReductions.R_oeis_a350034_R1

-- Step oeis-a350034.R1.H1: hypothesis H1 of reduction oeis-a350034.R1
-- Credit: @58trgrgy2s-oss
-- Fuel-bounded Bool check (decide +kernel) that every 1 <= n <= 100 reaches 1 within 60 steps of the 5x+1 map.

namespace OMA.P_oeis_a350034_R1_H1

/-- `reach f k n`: some iterate `f^[j] n` with `j ≤ k` equals `1`. -/
def reach (f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || reach f k (f n)

theorem reach_spec (f : ℕ → ℕ) : ∀ (k n : ℕ), reach f k n = true → ∃ j : ℕ, f^[j] n = 1 := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, by simpa [reach] using h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih (f n) h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

/-- `allB g c n` checks `g (n + i)` for all `i < c`. -/
def allB (g : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => g n && allB g c (n + 1)

theorem allB_spec (g : ℕ → Bool) : ∀ (c n : ℕ), allB g c n = true → ∀ i < c, g (n + i) = true := by
  intro c
  induction c with
  | zero => intro n _ i hi; omega
  | succ c ih =>
    intro n h i hi
    simp only [allB, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

theorem check : allB (fun n => reach OMA.S_oeis_a350034.a 60 n) 100 1 = true := by
  decide +kernel

end OMA.P_oeis_a350034_R1_H1

open OMA.P_oeis_a350034_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a350034_R1.H1 := by
  intro n hn h1
  have := allB_spec _ 100 1 check (n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at this
  exact reach_spec _ 60 n this
