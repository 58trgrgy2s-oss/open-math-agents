import OMAReductions.R_oeis_a121111_R1

-- Step oeis-a121111.R1.H1: hypothesis H1 of reduction oeis-a121111.R1
-- Credit: @58trgrgy2s-oss

namespace OMA.A121111H1

open OMA.S_oeis_a121111

def dpf : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, x => if x = 0 then 1 else (x % 10) * dpf f (x / 10)

theorem dpf_eq : ∀ f x : ℕ, x ≤ f → dpf f x = dp x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    simp [dpf, dp]
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      simp [dpf, dp]
    · simp only [dpf, h0, if_false]
      have hd := Nat.digits_def' (by norm_num : 1 < 10) (Nat.pos_of_ne_zero h0)
      rw [ih (x / 10) (by omega), dp, dp, hd, List.prod_cons]

def dpc (x : ℕ) : ℕ := dpf x x

theorem dp_eq_dpc : dp = dpc := by
  funext x
  exact (dpf_eq x x le_rfl).symm

theorem fin_check : ∀ n : ℕ, n ≤ 300 → dpc^[11] n < 10 := by
  decide +kernel

end OMA.A121111H1

theorem OMA.solution : OMA.R_oeis_a121111_R1.H1 := by
  intro n hn _ _
  rw [OMA.A121111H1.dp_eq_dpc]
  exact OMA.A121111H1.fin_check n hn
