import OMAReductions.R_oeis_a054408_R1

-- Step oeis-a054408.R1.H1: the greedy sequence exists. After any n terms some new positive m
-- keeps the running sum prime: take a prime p beyond the running sum plus the largest term used,
-- and m = p - sum. The sequence is built from prefixes g n, where g (n + 1) appends the least
-- eligible term (Nat.find); eligibility only depends on terms 1, …, n, on which the prefixes agree.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_oeis_a054408_R1_H1

open OMA.S_oeis_a054408

/-- Some new positive number always keeps the running sum prime. -/
theorem exists_eligible (b : ℕ → ℕ) (n : ℕ) : ∃ m, eligible b n m := by
  obtain ⟨p, hpK, hp⟩ := Nat.exists_infinite_primes (partialSum b n + (used b n).sup id + 1)
  refine ⟨p - partialSum b n, by omega, ?_, ?_⟩
  · intro hm
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    omega
  · rwa [Nat.add_sub_cancel' (by omega)]

lemma used_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    used a n = used b n := by
  unfold used
  exact Finset.image_congr (fun k hk => by
    rw [Finset.coe_Icc, Set.mem_Icc] at hk; exact h k hk.1 hk.2)

lemma partialSum_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    partialSum a n = partialSum b n := by
  unfold partialSum
  exact Finset.sum_congr rfl (fun k hk => by
    rw [Finset.mem_Icc] at hk; exact h k hk.1 hk.2)

lemma eligible_congr {a b : ℕ → ℕ} {n m : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → a k = b k) :
    eligible a n m ↔ eligible b n m := by
  unfold eligible
  rw [used_congr h, partialSum_congr h]

open Classical in
/-- The greedy prefixes: `g n` agrees with the greedy sequence on `1, …, n`. -/
noncomputable def g : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 => Function.update (g n) (n + 1) (Nat.find (exists_eligible (g n) n))

lemma g_stable : ∀ n k, k ≤ n → g n k = g k k := by
  intro n
  induction n with
  | zero => intro k hk; rw [show k = 0 by omega]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [g, Function.update_of_ne (by omega), ih k (by omega)]
    · rw [show k = n + 1 by omega]

theorem main_step : ∃ a : ℕ → ℕ, IsGreedy a := by
  classical
  refine ⟨fun k => g k k, fun n => ?_⟩
  have hagree : ∀ k, 1 ≤ k → k ≤ n → (fun k => g k k) k = g n k :=
    fun k _ hk => (g_stable n k hk).symm
  have hnext : (fun k => g k k) (n + 1) = Nat.find (exists_eligible (g n) n) := by
    show g (n + 1) (n + 1) = _
    rw [g, Function.update_self]
  rw [hnext]
  refine ⟨(eligible_congr hagree).2 (Nat.find_spec (exists_eligible (g n) n)), ?_⟩
  intro m hm
  exact Nat.find_min' _ ((eligible_congr hagree).1 hm)

end OMA.P_oeis_a054408_R1_H1

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := OMA.P_oeis_a054408_R1_H1.main_step
