import OMAReductions.R_oeis_a082770_R1

-- Step oeis-a082770.R1.H1: hypothesis H1 of reduction oeis-a082770.R1
-- Credit: @58trgrgy2s-oss
-- H1: explicit palindromic prime for each of the 444 prefixes (7- or 9-digit palindromes); primality by 6-wheel trial division, digits via a fuel-bounded digit list equal to Nat.digits.


namespace OMA.P_oeis_a082770_R1_H1

/-- trial division by `d, d + 2, d + 6, d + 8, …` (the numbers `≡ ±1 mod 6` from `d ≡ 5`) -/
def pw (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt n (d * d) ||
      (!(Nat.beq (n % d) 0) && !(Nat.beq (n % (d + 2)) 0) && pw n f (d + 6))

theorem pw_sound (n : ℕ) : ∀ (f d : ℕ), d % 6 = 5 → pw n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → (e % 6 = 1 ∨ e % 6 = 5) → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; simp [pw] at h
  | succ f ih =>
    intro d hd h e hde hen he6
    simp only [pw, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Nat.beq_eq, ne_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · have hc : e = d ∨ e = d + 2 ∨ d + 6 ≤ e := by omega
      rcases hc with rfl | rfl | hc
      · exact h1
      · exact h2
      · exact ih (d + 6) (by omega) h3 e hc hen he6

/-- primality from the 6-wheel trial division -/
def pt (n : ℕ) : Bool :=
  Nat.ble 5 n && !(Nat.beq (n % 2) 0) && !(Nat.beq (n % 3) 0) && pw n 32000 5

theorem pt_sound (n : ℕ) (h : pt n = true) : n.Prime := by
  simp only [pt, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, Nat.beq_eq,
    ne_eq] at h
  obtain ⟨⟨⟨h5, h2⟩, h3⟩, hw⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hm2 : n.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm3 : n.minFac ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm5 : 5 ≤ n.minFac := by
    have := hmp.two_le
    rcases (show n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ 5 ≤ n.minFac by omega) with
      h | h | h | h
    · exact absurd h hm2
    · exact absurd h hm3
    · exfalso; rw [h] at hmp; norm_num at hmp
    · exact h
  have h6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by
    have a2 : ¬ 2 ∣ n.minFac := fun hd =>
      hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd).symm
    have a3 : ¬ 3 ∣ n.minFac := fun hd =>
      hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd).symm
    omega
  exact pw_sound n 32000 5 rfl hw n.minFac hm5 (by nlinarith) h6
    (Nat.mod_eq_zero_of_dvd hdvd)

/-- decimal digits (little-endian) with fuel -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ (f n : ℕ), n < 10 ^ f → dg f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero => intro n h; simp at h; subst h; simp [dg]
  | succ f ih =>
    intro n h
    by_cases h0 : n = 0
    · subst h0; simp [dg]
    · rw [dg, if_neg h0, Nat.digits_def' (by norm_num) (by omega), ih]
      rw [pow_succ] at h
      omega

/-- the k-th pair `(p, e)` of `L` certifies prefix `m + k` -/
def chk : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, (p, e) :: L =>
    decide (p < 10 ^ 10) && decide (m < 10 ^ 10) && pt p &&
      ((dg 10 p).reverse == dg 10 p) && (p / 10 ^ e == m) &&
      decide (2 * (dg 10 m).length < (dg 10 p).length) && chk (m + 1) L

theorem chk_spec : ∀ (L : List (ℕ × ℕ)) (m : ℕ), chk m L = true →
    ∀ x, m ≤ x → x < m + L.length →
      ∃ p : ℕ, Nat.Prime p ∧ OMA.S_oeis_a082770.IsPalindrome p ∧
        OMA.S_oeis_a082770.BeginsWith p x ∧
        2 * OMA.S_oeis_a082770.digitCount x < OMA.S_oeis_a082770.digitCount p := by
  intro L
  induction L with
  | nil => intro m _ x h1 h2; simp at h2; omega
  | cons a L ih =>
    obtain ⟨p, e⟩ := a
    intro m h x hx1 hx2
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hp, hm⟩, hpl⟩, hpal⟩, hbeg⟩, hdc⟩, hr⟩ := h
    rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
    · rw [dg_eq 10 _ hp] at hpal hdc
      rw [dg_eq 10 _ hm] at hdc
      exact ⟨p, pt_sound p hpl, hpal, ⟨e, hbeg⟩, hdc⟩
    · exact ih (m + 1) hr x hlt (by simp at hx2; omega)

def T1_0 : List (ℕ × ℕ) := [(101, 2)]

theorem c1_0 : chk 1 T1_0 = true := by decide +kernel

theorem l1_0 : T1_0.length = 1 := by rfl

def T1_1 : List (ℕ × ℕ) := [(10301, 3), (11311, 3), (12421, 3), (13331, 3), (14341, 3), (15451, 3), (16061, 3), (17471, 3), (18181, 3), (19391, 3)]

theorem c1_1 : chk 10 T1_1 = true := by decide +kernel

theorem l1_1 : T1_1.length = 10 := by rfl

def T1_2 : List (ℕ × ℕ) := [(1003001, 4), (101030101, 6), (1022201, 4), (1035301, 4), (1043401, 4), (1055501, 4), (1062601, 4), (1074701, 4), (1082801, 4), (1092901, 4), (110111011, 6), (1114111, 4), (1120211, 4), (1134311, 4), (1145411, 4), (1150511, 4), (1160611, 4), (1175711, 4), (1180811, 4), (1190911, 4), (1201021, 4), (1212121, 4), (1221221, 4), (1235321, 4), (1242421, 4), (1250521, 4), (1262621, 4), (1273721, 4), (1280821, 4), (129080921, 6), (1300031, 4), (1311131, 4), (1327231, 4), (1333331, 4), (1343431, 4), (135010531, 6), (1360631, 4), (1371731, 4), (138040831, 6), (1390931, 4), (1407041, 4), (1411141, 4), (1422241, 4), (1437341, 4), (1444441, 4), (1452541, 4), (1461641, 4), (147191741, 6), (1486841, 4), (1490941, 4), (1508051, 4), (1513151, 4), (1520251, 4), (1532351, 4), (1542451, 4), (1550551, 4), (1565651, 4), (1572751, 4), (1580851, 4), (1594951, 4), (1600061, 4), (1611161, 4), (1628261, 4), (1630361, 4), (1640461, 4), (1654561, 4), (1660661, 4), (1670761, 4), (1684861, 4), (1695961, 4), (1703071, 4), (1712171, 4), (172060271, 6), (1730371, 4), (1748471, 4), (1755571, 4), (1761671, 4), (1777771, 4), (178101871, 6), (1793971, 4), (1802081, 4), (181111181, 6), (1820281, 4), (1831381, 4), (1842481, 4), (1851581, 4), (1865681, 4), (1876781, 4), (1880881, 4), (1895981, 4), (1903091, 4), (1917191, 4), (1924291, 4), (1930391, 4), (1941491, 4), (1951591, 4), (1963691, 4), (1970791, 4), (1981891, 4), (1993991, 4)]

theorem c1_2 : chk 100 T1_2 = true := by decide +kernel

theorem l1_2 : T1_2.length = 100 := by rfl

def T3_0 : List (ℕ × ℕ) := [(313, 2)]

theorem c3_0 : chk 3 T3_0 = true := by decide +kernel

theorem l3_0 : T3_0.length = 1 := by rfl

def T3_1 : List (ℕ × ℕ) := [(30103, 3), (31013, 3), (32323, 3), (33533, 3), (34543, 3), (35053, 3), (36263, 3), (37273, 3), (38083, 3), (39293, 3)]

theorem c3_1 : chk 30 T3_1 = true := by decide +kernel

theorem l3_1 : T3_1.length = 10 := by rfl

def T3_2 : List (ℕ × ℕ) := [(3001003, 4), (3016103, 4), (3026203, 4), (303050303, 6), (304050403, 6), (305090503, 6), (3064603, 4), (3072703, 4), (3083803, 4), (3091903, 4), (3103013, 4), (311262113, 6), (3127213, 4), (3135313, 4), (3140413, 4), (3155513, 4), (3160613, 4), (317060713, 6), (3181813, 4), (3193913, 4), (320060023, 6), (3211123, 4), (3222223, 4), (3233323, 4), (3241423, 4), (3252523, 4), (3260623, 4), (3272723, 4), (3283823, 4), (3291923, 4), (3304033, 4), (3310133, 4), (3321233, 4), (3331333, 4), (3343433, 4), (3353533, 4), (3362633, 4), (337000733, 6), (3380833, 4), (3391933, 4), (3400043, 4), (3411143, 4), (3424243, 4), (3439343, 4), (3441443, 4), (3452543, 4), (3460643, 4), (3470743, 4), (3485843, 4), (349050943, 6), (3503053, 4), (3515153, 4), (3528253, 4), (353060353, 6), (3541453, 4), (3553553, 4), (3563653, 4), (357020753, 6), (3586853, 4), (3590953, 4), (3601063, 4), (3618163, 4), (3621263, 4), (3635363, 4), (3643463, 4), (365282563, 6), (366040663, 6), (3670763, 4), (3680863, 4), (3698963, 4), (3708073, 4), (3716173, 4), (3721273, 4), (3732373, 4), (3743473, 4), (375070573, 6), (3762673, 4), (3773773, 4), (3781873, 4), (3792973, 4), (3804083, 4), (3812183, 4), (3826283, 4), (3836383, 4), (3842483, 4), (3853583, 4), (3863683, 4), (3871783, 4), (388111883, 6), (3893983, 4), (390050093, 6), (3913193, 4), (3924293, 4), (3931393, 4), (3942493, 4), (395202593, 6), (3964693, 4), (3970793, 4), (3983893, 4), (3991993, 4)]

theorem c3_2 : chk 300 T3_2 = true := by decide +kernel

theorem l3_2 : T3_2.length = 100 := by rfl

def T7_0 : List (ℕ × ℕ) := [(727, 2)]

theorem c7_0 : chk 7 T7_0 = true := by decide +kernel

theorem l7_0 : T7_0.length = 1 := by rfl

def T7_1 : List (ℕ × ℕ) := [(70207, 3), (71317, 3), (72227, 3), (73037, 3), (74047, 3), (75557, 3), (76367, 3), (77377, 3), (78487, 3), (79397, 3)]

theorem c7_1 : chk 70 T7_1 = true := by decide +kernel

theorem l7_1 : T7_1.length = 10 := by rfl

def T7_2 : List (ℕ × ℕ) := [(700020007, 6), (7014107, 4), (702010207, 6), (7035307, 4), (7041407, 4), (7057507, 4), (7065607, 4), (7073707, 4), (7082807, 4), (7093907, 4), (7100017, 4), (7114117, 4), (7129217, 4), (7134317, 4), (7141417, 4), (7155517, 4), (716040617, 6), (7177717, 4), (718000817, 6), (7190917, 4), (720080027, 6), (7215127, 4), (7226227, 4), (723020327, 6), (7246427, 4), (7250527, 4), (7261627, 4), (7276727, 4), (728030827, 6), (7291927, 4), (7300037, 4), (7310137, 4), (7324237, 4), (733050337, 6), (7347437, 4), (7352537, 4), (7362637, 4), (737171737, 6), (7381837, 4), (7392937, 4), (7401047, 4), (7415147, 4), (742101247, 6), (7434347, 4), (744020447, 6), (7452547, 4), (7461647, 4), (7472747, 4), (7485847, 4), (7493947, 4), (7507057, 4), (7518157, 4), (7521257, 4), (753080357, 6), (7540457, 4), (755000557, 6), (7562657, 4), (7576757, 4), (7586857, 4), (7592957, 4), (7600067, 4), (7611167, 4), (7622267, 4), (7630367, 4), (7644467, 4), (7654567, 4), (7662667, 4), (7674767, 4), (7681867, 4), (7690967, 4), (770141077, 6), (7715177, 4), (7722277, 4), (7733377, 4), (7742477, 4), (7750577, 4), (7764677, 4), (7772777, 4), (7782877, 4), (7791977, 4), (7807087, 4), (7819187, 4), (7820287, 4), (7831387, 4), (7843487, 4), (7850587, 4), (7865687, 4), (7873787, 4), (7884887, 4), (7891987, 4), (790000097, 6), (7913197, 4), (792020297, 6), (7930397, 4), (7941497, 4), (7957597, 4), (7960697, 4), (7977797, 4), (7984897, 4), (7996997, 4)]

theorem c7_2 : chk 700 T7_2 = true := by decide +kernel

theorem l7_2 : T7_2.length = 100 := by rfl

def T9_0 : List (ℕ × ℕ) := [(919, 2)]

theorem c9_0 : chk 9 T9_0 = true := by decide +kernel

theorem l9_0 : T9_0.length = 1 := by rfl

def T9_1 : List (ℕ × ℕ) := [(90709, 3), (91019, 3), (9200029, 5), (93139, 3), (94049, 3), (95959, 3), (96269, 3), (97379, 3), (98389, 3), (9902099, 5)]

theorem c9_1 : chk 90 T9_1 = true := by decide +kernel

theorem l9_1 : T9_1.length = 10 := by rfl

def T9_2 : List (ℕ × ℕ) := [(9002009, 4), (9015109, 4), (9024209, 4), (9037309, 4), (9042409, 4), (905030509, 6), (9067609, 4), (9073709, 4), (908000809, 6), (9091909, 4), (9103019, 4), (9110119, 4), (9127219, 4), (9136319, 4), (9149419, 4), (915010519, 6), (9169619, 4), (9173719, 4), (9185819, 4), (9196919, 4), (9200029, 4), (9212129, 4), (9222229, 4), (9230329, 4), (924020429, 6), (9255529, 4), (9269629, 4), (9271729, 4), (9280829, 4), (929151929, 6), (930383039, 6), (9318139, 4), (9320239, 4), (9332339, 4), (934090439, 6), (9351539, 4), (936020639, 6), (9375739, 4), (9384839, 4), (9397939, 4), (9400049, 4), (9414149, 4), (942131249, 6), (9433349, 4), (9440449, 4), (9451549, 4), (946050649, 6), (9470749, 4), (948535849, 6), (9492949, 4), (9504059, 4), (9514159, 4), (9526259, 4), (953030359, 6), (9547459, 4), (9556559, 4), (9561659, 4), (9577759, 4), (9583859, 4), (959141959, 6), (9601069, 4), (9610169, 4), (9620269, 4), (9632369, 4), (9645469, 4), (9650569, 4), (966020669, 6), (9670769, 4), (9686869, 4), (969010969, 6), (9700079, 4), (9711179, 4), (9724279, 4), (9732379, 4), (9743479, 4), (9752579, 4), (9762679, 4), (9770779, 4), (9781879, 4), (9795979, 4), (9801089, 4), (9817189, 4), (9820289, 4), (9836389, 4), (9845489, 4), (9852589, 4), (986000689, 6), (9871789, 4), (9888889, 4), (9896989, 4), (9902099, 4), (9916199, 4), (9921299, 4), (9931399, 4), (994020499, 6), (9957599, 4), (9965699, 4), (9978799, 4), (9980899, 4), (999070999, 6)]

theorem c9_2 : chk 900 T9_2 = true := by decide +kernel

theorem l9_2 : T9_2.length = 100 := by rfl

end OMA.P_oeis_a082770_R1_H1

open OMA.P_oeis_a082770_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a082770_R1.H1 := by
  intro d hd k hk r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  interval_cases k <;> rcases hd with rfl | rfl | rfl | rfl
  · exact chk_spec _ _ c1_0 _ (by norm_num) (by rw [l1_0]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c3_0 _ (by norm_num) (by rw [l3_0]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c7_0 _ (by norm_num) (by rw [l7_0]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c9_0 _ (by norm_num) (by rw [l9_0]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c1_1 _ (by norm_num) (by rw [l1_1]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c3_1 _ (by norm_num) (by rw [l3_1]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c7_1 _ (by norm_num) (by rw [l7_1]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c9_1 _ (by norm_num) (by rw [l9_1]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c1_2 _ (by norm_num) (by rw [l1_2]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c3_2 _ (by norm_num) (by rw [l3_2]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c7_2 _ (by norm_num) (by rw [l7_2]; norm_num at hr ⊢ <;> omega)
  · exact chk_spec _ _ c9_2 _ (by norm_num) (by rw [l9_2]; norm_num at hr ⊢ <;> omega)

