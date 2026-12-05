import OMAReductions.R_oeis_a128666_R1

-- Step oeis-a128666.R1.H1: hypothesis H1 of reduction oeis-a128666.R1
-- Credit: @58trgrgy2s-oss
-- Generalized Wilson primes for n = 1..7: p = 5, 2, 7, 10429, 5, 11, 17; the congruence (n-1)!(p-n)! ≡ (-1)^n (mod p^2) is checked by a kernel computation of k! mod p^2 (fm, proved equal to k! % m).

namespace OMA.P_oeis_a128666_R1_H1

/-- `fm m k = k! % m`, computed with reductions mod `m`. -/
def fm (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (k + 1) * fm m k % m

theorem fm_eq (m : ℕ) : ∀ k, fm m k = k.factorial % m := by
  intro k
  induction k with
  | zero => simp [fm]
  | succ k ih => rw [fm, ih, Nat.factorial_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem dvd_even (a b m k : ℕ) (hk : Even k) (h : (fm m a * fm m b) % m = 1 % m) :
    (m : ℤ) ∣ (a.factorial : ℤ) * (b.factorial : ℤ) - (-1) ^ k := by
  rw [hk.neg_one_pow, fm_eq, fm_eq, ← Nat.mul_mod] at *
  have h2 : (1 : ℤ) ≡ ((a.factorial * b.factorial : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
    unfold Int.ModEq; exact_mod_cast h.symm
  have := h2.dvd
  push_cast at this
  exact this

theorem dvd_odd (a b m k : ℕ) (hk : Odd k) (h : (fm m a * fm m b + 1) % m = 0) :
    (m : ℤ) ∣ (a.factorial : ℤ) * (b.factorial : ℤ) - (-1) ^ k := by
  rw [hk.neg_one_pow, sub_neg_eq_add]
  rw [fm_eq, fm_eq] at h
  have e : (a.factorial % m * (b.factorial % m) + 1) % m = (a.factorial * b.factorial + 1) % m :=
    ((Nat.mod_modEq a.factorial m).mul (Nat.mod_modEq b.factorial m)).add_right 1
  rw [e] at h
  have := Nat.dvd_of_mod_eq_zero h
  exact_mod_cast this

theorem gw_even (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p) (hn : Even n)
    (h : (fm (p ^ 2) (n - 1) * fm (p ^ 2) (p - n)) % p ^ 2 = 1 % p ^ 2) :
    OMA.S_oeis_a128666.IsGenWilsonPrime n p := by
  refine ⟨hp, hnp, ?_⟩
  have := dvd_even (n - 1) (p - n) (p ^ 2) n hn h
  push_cast at this
  exact this

theorem gw_odd (n p : ℕ) (hp : p.Prime) (hnp : n ≤ p) (hn : Odd n)
    (h : (fm (p ^ 2) (n - 1) * fm (p ^ 2) (p - n) + 1) % p ^ 2 = 0) :
    OMA.S_oeis_a128666.IsGenWilsonPrime n p := by
  refine ⟨hp, hnp, ?_⟩
  have := dvd_odd (n - 1) (p - n) (p ^ 2) n hn h
  push_cast at this
  exact this

end OMA.P_oeis_a128666_R1_H1

open OMA.P_oeis_a128666_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a128666_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨5, gw_odd 1 5 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨2, gw_even 2 2 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨7, gw_odd 3 7 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨10429, gw_even 4 10429 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨5, gw_odd 5 5 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨11, gw_even 6 11 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
  · exact ⟨17, gw_odd 7 17 (by norm_num) (by norm_num) (by decide) (by decide +kernel)⟩
