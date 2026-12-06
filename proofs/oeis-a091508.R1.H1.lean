import OMAReductions.R_oeis_a091508_R1

-- Step oeis-a091508.R1.H1: hypothesis H1 of reduction oeis-a091508.R1
-- Credit: @58trgrgy2s-oss
-- Fuel-bounded iteration of the defining step (decide +kernel): every 1 <= n <= 300 reaches 1 within 150 steps.

namespace OMA.P_oeis_a091508_R1_H1

open OMA.S_oeis_a091508

/-- One step of the recursion defining `b`. -/
def stp (j x : ℕ) : ℕ := if Nat.gcd (j + 2) x = 1 then x + (j + 2) else x / Nat.gcd (j + 2) x

theorem b_succ (n j : ℕ) : b n (j + 1) = stp j (b n j) := by
  simp only [b, stp]

/-- Fuel-bounded search: starting at index `j` with value `x`, value `1` is reached. -/
def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == 1
  | f + 1, j, x => x == 1 || loop f (j + 1) (stp j x)

theorem loop_spec (n : ℕ) : ∀ (f j : ℕ), loop f j (b n j) = true → ∃ j', b n j' = 1 := by
  intro f
  induction f with
  | zero => intro j h; exact ⟨j, by simpa [loop] using h⟩
  | succ f ih =>
    intro j h
    simp only [loop, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨j, h⟩
    · rw [← b_succ] at h
      exact ih (j + 1) h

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

theorem check : allB (fun n => loop 150 0 n) 300 1 = true := by
  decide +kernel

end OMA.P_oeis_a091508_R1_H1

open OMA.P_oeis_a091508_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := by
  intro n h1 h2
  have := allB_spec _ 300 1 check (n - 1) (by omega)
  rw [show 1 + (n - 1) = n by omega] at this
  exact loop_spec n 150 0 this
