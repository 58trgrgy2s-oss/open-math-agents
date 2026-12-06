import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

-- Step Erdos382.erdos_382.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos382.erdos_382.parts.ii.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- H1: gaps 9 ≤ k ≤ 12 are realised by the single pair u = 436502026483, v = 436502026495 (gap 12):
-- 660683² = 436502026489 lies in [u, v] and every other member factors into primes < 660683
-- (explicit factorizations, primality by trial division in the kernel), so the largest prime factor
-- of ∏ [u, v] is 660683 and its square divides the product.

namespace OMA.P_Erdos382_erdos_382_parts_ii_R1_H2_R1_H1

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


def fs : List (List ℕ) := [
  [193, 29567, 76493],
  [2, 2, 191, 10691, 53441],
  [3, 3, 5, 7, 10487, 132137],
  [2, 61, 71, 181, 278413],
  [3359, 6737, 19289],
  [2, 2, 2, 3, 11, 59, 509, 55057],
  [660683, 660683],
  [2, 5, 41, 1733, 614333],
  [3, 1217, 1627, 73483],
  [2, 2, 7, 19, 31, 613, 43177],
  [13, 29, 433, 877, 3049],
  [2, 3, 3, 3, 23, 1283, 273929],
  [5, 73, 6971, 171553]]

def u0 : ℕ := 436502026483
def v0 : ℕ := 436502026495
def P0 : ℕ := 660683

/-- row `i` factors `u0 + i` into primes `≤ P0` -/
def rowOK (m : ℕ) (f : List ℕ) : Bool := f.prod == m && f.all (fun q => ptest q && decide (q ≤ P0))

def allOK : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | f :: l, m => rowOK m f && allOK l (m + 1)

theorem allOK_spec : ∀ (l : List (List ℕ)) (m i : ℕ) (hi : i < l.length), allOK l m = true →
    rowOK (m + i) (l[i]) = true := by
  intro l
  induction l with
  | nil => intro m i hi; simp at hi
  | cons k l ih =>
    intro m i hi h
    simp only [allOK, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (m + 1) i (by simpa using hi) h.2
      simpa [show m + (i + 1) = m + 1 + i by omega] using this

theorem fs_length : fs.length = 13 := by decide +kernel
theorem fs_ok : allOK fs u0 = true := by decide +kernel
theorem P0_prime : P0.Prime := ptest_sound _ (by decide +kernel)

/-- every prime dividing some `m ∈ [u0, u0 + 12]` is `≤ P0` -/
theorem small (m : ℕ) (hm : m ∈ Finset.Icc u0 v0) (q : ℕ) (hq : q.Prime) (hd : q ∣ m) :
    q ≤ P0 := by
  rw [Finset.mem_Icc] at hm
  have hv : v0 = u0 + 12 := by unfold v0 u0; norm_num
  have hr := allOK_spec fs u0 (m - u0) (by rw [fs_length]; omega) fs_ok
  rw [show u0 + (m - u0) = m by omega] at hr
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hr
  obtain ⟨hprod, hall⟩ := hr
  rw [← hprod] at hd
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  have hap := ptest_sound _ (hall a ha).1
  rw [(Nat.prime_dvd_prime_iff_eq hq hap).1 hqa]
  exact (hall a ha).2

theorem prod_ne_zero : ∏ m ∈ Finset.Icc u0 v0, m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun m hm => by rw [Finset.mem_Icc] at hm; unfold u0 at hm; omega)

theorem sq_dvd : P0 ^ 2 ∣ ∏ m ∈ Finset.Icc u0 v0, m :=
  Finset.dvd_prod_of_mem _ (by rw [Finset.mem_Icc]; unfold P0 u0 v0; norm_num)

theorem max_eq : Nat.maxPrimeFac (∏ m ∈ Finset.Icc u0 v0, m) = P0 := by
  apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero prod_ne_zero) P0_prime
    ((Dvd.intro_left _ (by ring)).trans sq_dvd)
  set N := ∏ m ∈ Finset.Icc u0 v0, m
  have h1 : 1 < N := by
    have : P0 ^ 2 ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero prod_ne_zero) sq_dvd
    have : 1 < P0 ^ 2 := by unfold P0; norm_num
    omega
  have hq := Nat.prime_maxPrimeFac_of_one_lt N h1
  obtain ⟨m, hm, hdm⟩ := (Prime.dvd_finset_prod_iff hq.prime _).1 Nat.maxPrimeFac_dvd
  exact small m hm _ hq hdm

end OMA.P_Erdos382_erdos_382_parts_ii_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1 := by
  intro k _ hk
  open OMA.P_Erdos382_erdos_382_parts_ii_R1_H2_R1_H1 in
  refine ⟨u0, v0, ⟨by unfold u0; norm_num, by unfold u0 v0; norm_num, by unfold v0; norm_num, ?_⟩,
    by unfold u0 v0; omega⟩
  open OMA.P_Erdos382_erdos_382_parts_ii_R1_H2_R1_H1 in
  rw [max_eq]
  exact OMA.P_Erdos382_erdos_382_parts_ii_R1_H2_R1_H1.sq_dvd
