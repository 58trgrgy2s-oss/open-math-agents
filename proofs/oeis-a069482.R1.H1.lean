import OMAReductions.R_oeis_a069482_R1

-- Step oeis-a069482.R1.H1: hypothesis H1 of reduction oeis-a069482.R1
-- Credit: @58trgrgy2s-oss
-- For each admissible m <= 45, an explicit n with a(n) = p(n+1)^2 - p(n)^2 factored into certified primes summing to m; p(n) pinned via a checked prime list.


namespace OMA.P_oeis_a069482_R1_H1
open OMA.S_oeis_a069482

theorem nth_of_list (P : ℕ → Prop) (L : List ℕ) (B : ℕ) (hs : L.Pairwise (· < ·))
    (hB : ∀ x ∈ L, x < B) (hiff : ∀ m < B, P m ↔ m ∈ L) (i : ℕ) (hi : i < L.length) :
    Nat.nth P i = L[i] := by
  classical
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hx : P (L[i]) := (hiff _ (hB _ hmem)).2 hmem
  have hcount : Nat.count P (L[i]) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (L[i])).filter P = (L.take i).toFinset := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hm, hp⟩
        have hmL := (hiff m (lt_trans hm (hB _ hmem))).1 hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmL
        rw [List.mem_take_iff_getElem]
        refine ⟨j, by
          refine lt_min ?_ hj
          by_contra hc
          push Not at hc
          rcases Nat.eq_or_lt_of_le hc with h | h
          · subst h; omega
          · exact absurd hm (not_lt.2 (le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hi hj h))), by
          simp⟩
      · intro hm
        rw [List.mem_take_iff_getElem] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨List.pairwise_iff_getElem.1 hs _ _ hjl hi hji, ?_⟩
        exact (hiff _ (hB _ (List.getElem_mem hjl))).2 (List.getElem_mem hjl)
    have hnd : L.Nodup := hs.imp ne_of_lt
    rw [hset, List.card_toFinset, List.Nodup.dedup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h := Nat.nth_count hx
  rw [hcount] at h
  exact h



/-- `blk n C`: no `e = 30 c + r` with `c < C`, `r ∈ {1, 7, 11, 13, 17, 19, 23, 29}`, `e ≥ 2`,
divides `n` (written with `Nat.rec` for fast kernel evaluation). -/
def okB (n e : ℕ) : Bool := decide (e < 2) || decide (n < e * e) || n % e != 0

def blkStep (n c : ℕ) : Bool :=
  okB n (30 * c + 1) && okB n (30 * c + 7) && okB n (30 * c + 11) && okB n (30 * c + 13) &&
  okB n (30 * c + 17) && okB n (30 * c + 19) && okB n (30 * c + 23) && okB n (30 * c + 29)

theorem okB_sound {n e : ℕ} (h : okB n e = true) (h2 : 2 ≤ e) (hs : e * e ≤ n) : n % e ≠ 0 := by
  simp only [okB, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with (h | h) | h
  · omega
  · omega
  · exact h

noncomputable def blk (n C : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun c acc => blkStep n c && acc) C

theorem blk_succ (n C : ℕ) : blk n (C + 1) = (blkStep n C && blk n C) := rfl

theorem blk_sound (n : ℕ) : ∀ C, blk n C = true → ∀ e, 2 ≤ e → e * e ≤ n → e < 30 * C →
    e % 2 ≠ 0 → e % 3 ≠ 0 → e % 5 ≠ 0 → n % e ≠ 0 := by
  intro C
  induction C with
  | zero => intro _ e _ _ h; omega
  | succ C ih =>
    intro h e h2 hsq hC h2' h3 h5
    rw [blk_succ] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hs, hb⟩ := h
    by_cases hlt : e < 30 * C
    · exact ih hb e h2 hsq hlt h2' h3 h5
    · simp only [blkStep, Bool.and_eq_true] at hs
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩ := hs
      have hr : e = 30 * C + e % 30 := by omega
      have : e % 30 < 30 := Nat.mod_lt _ (by norm_num)
      have h2'' : e % 30 % 2 ≠ 0 := by omega
      interval_cases hh : e % 30 <;> first | omega | (subst hr; first
        | exact okB_sound h1 (by omega) hsq | exact okB_sound h7 (by omega) hsq
        | exact okB_sound h11 (by omega) hsq | exact okB_sound h13 (by omega) hsq
        | exact okB_sound h17 (by omega) hsq | exact okB_sound h19 (by omega) hsq
        | exact okB_sound h23 (by omega) hsq | exact okB_sound h29 (by omega) hsq)

/-- primality test by the 2·3·5 wheel, with `30 * C > ⌊√n⌋`. -/
noncomputable def ptest3 (n C : ℕ) : Bool :=
  (n == 2 || n == 3 || n == 5) ||
  (decide (2 ≤ n) && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 &&
    decide (n < (30 * C) * (30 * C)) && blk n C)

theorem ptest3_sound (n C : ℕ) (h : ptest3 n C = true) : n.Prime := by
  simp only [ptest3, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h with ((rfl | rfl) | rfl) | ⟨⟨⟨⟨⟨h2, n2⟩, n3⟩, n5⟩, hs⟩, hb⟩
  · norm_num
  · norm_num
  · norm_num
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  set q := n.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ n := Nat.minFac_dvd n
  have hq2 := hqp.two_le
  have hqlt : q < 30 * C := by
    by_contra hc
    push Not at hc
    have : (30 * C) * (30 * C) ≤ q * q := Nat.mul_le_mul hc hc
    rw [sq] at hsq
    omega
  have hmod : ∀ d, d ∣ q → d ∣ n := fun d hd => dvd_trans hd hqd
  have q2 : q % 2 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).1 (Nat.dvd_of_mod_eq_zero h0)
    exact n2 (Nat.mod_eq_zero_of_dvd (this ▸ hqd))
  have q3 : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).1 (Nat.dvd_of_mod_eq_zero h0)
    exact n3 (Nat.mod_eq_zero_of_dvd (this ▸ hqd))
  have q5 : q % 5 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hqp).1 (Nat.dvd_of_mod_eq_zero h0)
    exact n5 (Nat.mod_eq_zero_of_dvd (this ▸ hqd))
  exact blk_sound n C hb q hq2 (by rw [sq] at hsq; exact hsq) hqlt q2 q3 q5 (Nat.mod_eq_zero_of_dvd hqd)

noncomputable def isP (m : ℕ) : Bool := ptest3 m 4

def notP (m : ℕ) : Bool :=
  decide (m < 2) || (List.range 120).any (fun d => decide (2 ≤ d) && decide (d < m) && m % d == 0)

theorem notP_sound (m : ℕ) (h : notP m = true) : ¬ m.Prime := by
  simp only [notP, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨d, _, ⟨h2, hlt⟩, hd⟩
  · intro hp; have := hp.two_le; omega
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) h2 hlt

noncomputable def walk : ℕ → ℕ → List ℕ → Bool
  | 0, _, L => L.isEmpty
  | k + 1, m, [] => notP m && walk k (m + 1) []
  | k + 1, m, x :: L => if x = m then isP m && walk k (m + 1) L
      else notP m && decide (m < x) && walk k (m + 1) (x :: L)

theorem walk_sound : ∀ k m L, walk k m L = true →
    (∀ j, m ≤ j → j < m + k → (Nat.Prime j ↔ j ∈ L)) ∧ (∀ x ∈ L, m ≤ x ∧ x < m + k) ∧
      L.Pairwise (· < ·) := by
  intro k
  induction k with
  | zero =>
    intro m L h
    simp only [walk, List.isEmpty_iff] at h
    subst h
    exact ⟨fun j h1 h2 => by omega, by simp, List.Pairwise.nil⟩
  | succ k ih =>
    intro m L h
    cases L with
    | nil =>
      simp only [walk, Bool.and_eq_true] at h
      obtain ⟨hp, hw⟩ := h
      obtain ⟨h1, -, -⟩ := ih _ _ hw
      refine ⟨fun j hj1 hj2 => ?_, by simp, List.Pairwise.nil⟩
      rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
      · simp only [List.not_mem_nil, iff_false]
        exact notP_sound _ hp
      · exact h1 j hlt (by omega)
    | cons x L =>
      by_cases hx : x = m
      · subst hx
        simp only [walk, if_true, Bool.and_eq_true] at h
        obtain ⟨hp, hw⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih _ _ hw
        refine ⟨fun j hj1 hj2 => ?_, fun y hy => ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
          · exact ⟨fun _ => List.mem_cons_self, fun _ => ptest3_sound _ _ hp⟩
          · rw [h1 j hlt (by omega)]
            simp only [List.mem_cons]
            constructor
            · intro h; exact Or.inr h
            · rintro (h | h)
              · omega
              · exact h
        · rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := h2 y hy; omega
        · refine List.Pairwise.cons (fun y hy => ?_) h3
          have := h2 y hy; omega
      · simp only [walk, hx, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hp, hmx⟩, hw⟩ := h
        obtain ⟨h1, h2, h3⟩ := ih _ _ hw
        refine ⟨fun j hj1 hj2 => ?_, fun y hy => ?_, h3⟩
        · rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
          · constructor
            · intro h; exact absurd h (notP_sound _ hp)
            · intro h
              have := (h2 _ h).1
              omega
          · exact h1 j hlt (by omega)
        · have := h2 y hy; omega


def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291]

theorem walk_ok : walk 1292 0 PL = true := by decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 210) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  obtain ⟨h1, h2, h3⟩ := walk_sound _ _ _ walk_ok
  have hl : PL.length = 210 := by decide +kernel
  rw [nth_of_list Nat.Prime PL 1292 h3 (fun x hx => by have := h2 x hx; omega)
    (fun m hm => h1 m (Nat.zero_le _) (by omega)) i (by omega)]
  rw [List.getD_eq_getElem _ _ (by omega)]

theorem sopfr_of (x : ℕ) (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (hx : L.prod = x) :
    sopfr x = L.sum := by
  unfold sopfr
  exact ((Nat.primeFactorsList_unique hx hp).sum_eq).symm

noncomputable def rowOK (r : ℕ × ℕ × List ℕ) : Bool :=
  decide (1 ≤ r.2.1) && decide (r.2.1 < 210) && r.2.2.all (fun p => ptest3 p 4) &&
    r.2.2.prod == PL.getD r.2.1 0 ^ 2 - PL.getD (r.2.1 - 1) 0 ^ 2 && r.2.2.sum == r.1

def R : List (ℕ × ℕ × List ℕ) := [(5, 1, [5]), (8, 2, [2, 2, 2, 2]), (9, 3, [2, 2, 2, 3]), (11, 5, [2, 2, 2, 2, 3]), (12, 4, [2, 2, 2, 3, 3]), (14, 6, [2, 2, 2, 3, 5]), (16, 8, [2, 2, 2, 3, 7]), (17, 14, [2, 2, 2, 3, 3, 5]), (18, 22, [2, 2, 2, 3, 3, 3, 3]), (19, 15, [2, 2, 2, 3, 5, 5]), (20, 16, [2, 2, 2, 2, 2, 3, 7]), (21, 27, [2, 2, 2, 3, 5, 7]), (22, 9, [2, 2, 2, 3, 13]), (23, 25, [2, 2, 2, 3, 3, 11]), (24, 65, [2, 2, 2, 3, 3, 5, 7]), (25, 30, [2, 2, 2, 2, 2, 3, 5, 7]), (26, 11, [2, 2, 2, 3, 17]), (27, 36, [2, 2, 2, 3, 7, 11]), (28, 62, [2, 2, 2, 2, 3, 5, 5, 7]), (29, 55, [2, 2, 2, 2, 3, 5, 13]), (30, 21, [2, 2, 2, 2, 3, 19]), (31, 39, [2, 2, 2, 3, 5, 17]), (32, 19, [2, 2, 2, 3, 23]), (33, 72, [2, 2, 2, 2, 3, 11, 11]), (34, 100, [2, 2, 2, 2, 2, 2, 2, 3, 17]), (35, 56, [2, 2, 2, 3, 7, 19]), (36, 68, [2, 2, 2, 3, 3, 5, 19]), (37, 141, [2, 2, 2, 2, 2, 2, 3, 5, 17]), (38, 127, [2, 2, 2, 3, 5, 7, 17]), (39, 172, [2, 2, 2, 3, 3, 3, 5, 19]), (40, 69, [2, 2, 2, 2, 3, 29]), (41, 92, [2, 2, 2, 2, 3, 7, 23]), (42, 24, [2, 2, 2, 2, 3, 31]), (43, 59, [2, 2, 2, 3, 3, 31]), (44, 204, [2, 2, 2, 3, 5, 11, 19]), (45, 42, [2, 2, 2, 3, 5, 31])]

theorem R_ok : ∀ r ∈ R, rowOK r = true := by decide +kernel

theorem R_cover : ∀ m < 46, 2 ≤ m → m ∉ excluded → ∃ r ∈ R, r.1 = m := by
  unfold excluded
  decide +kernel

end OMA.P_oeis_a069482_R1_H1

open OMA.P_oeis_a069482_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a069482_R1.H1 := by
  intro m h2 h45 hex
  obtain ⟨⟨m', n, L⟩, hr, rfl⟩ := R_cover m (by omega) h2 hex
  have h := R_ok _ hr
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, hn⟩, hp⟩, hprod⟩, hsum⟩ := h
  refine ⟨n, h1, ?_⟩
  have ha : OMA.S_oeis_a069482.a n = L.prod := by
    rw [hprod, OMA.S_oeis_a069482.a, OMA.S_oeis_a069482.prime, OMA.S_oeis_a069482.prime, nth_eq _ (by omega), nth_eq _ (by omega),
      show n + 1 - 1 = n by omega]
  rw [ha, sopfr_of _ L (fun p hp' => ptest3_sound p 4 (hp p hp')) rfl, hsum]
