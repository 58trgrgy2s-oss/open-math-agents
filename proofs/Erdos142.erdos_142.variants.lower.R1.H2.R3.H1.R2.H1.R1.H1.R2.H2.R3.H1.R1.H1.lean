import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3.H1.R1
-- Credit: @58trgrgy2s-oss
import Mathlib

-- A modular k-AP among residues of points of [1, N], with modulus p > 2 N, lifts:
-- consecutive second differences vanish in the integers, so the points form an integer k-AP.

namespace OMA.Erdos142KLift

theorem lift_eq {p : ℕ} (u v : ℕ) (hu : u < p) (hv : v < p)
    (h : ((u : ℕ) : ZMod p) = ((v : ℕ) : ZMod p)) : u = v := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at this

theorem klift (k N p : ℕ) (hk : 2 ≤ k) (hp : 2 * N < p) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hS (Finset.mem_coe.mp hx)
    have hy' := hS (Finset.mem_coe.mp hy)
    rw [Finset.mem_Icc] at hx' hy'
    exact lift_eq (p := p) x y (by omega) (by omega) hxy
  · rintro ⟨a, d, hd, hall⟩
    have hx0 : ∀ i : ℕ, ∃ y : ℕ, i < k → y ∈ S ∧ (y : ZMod p) = a + (i : ZMod p) * d := by
      intro i
      by_cases hi : i < k
      · obtain ⟨y, hy, hy2⟩ := Finset.mem_image.mp (hall i hi)
        exact ⟨y, fun _ => ⟨hy, hy2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using hx0
    have hb : ∀ i, i < k → 1 ≤ x i ∧ x i ≤ N := by
      intro i hi
      have h := hS (hx i hi).1
      rw [Finset.mem_Icc] at h
      exact h
    have sd : ∀ i, i + 2 < k → x i + x (i + 1 + 1) = 2 * x (i + 1) := by
      intro i hi
      have h0 := hx i (by omega)
      have h1 := hx (i + 1) (by omega)
      have h2 := hx (i + 1 + 1) (by omega)
      have b0 := hb i (by omega)
      have b1 := hb (i + 1) (by omega)
      have b2 := hb (i + 1 + 1) (by omega)
      refine lift_eq (p := p) (x i + x (i + 1 + 1)) (2 * x (i + 1)) (by omega) (by omega) ?_
      push_cast
      rw [h0.2, h1.2, h2.2]
      push_cast
      ring
    have key : ∀ i, i + 1 < k → (x i : ℤ) = x 0 + (i : ℤ) * ((x 1 : ℤ) - x 0) ∧
        (x (i + 1) : ℤ) = x 0 + ((i : ℤ) + 1) * ((x 1 : ℤ) - x 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp only [zero_add, Nat.cast_zero]
        constructor <;> ring
      | succ i ih =>
        intro hi
        obtain ⟨h1, h2⟩ := ih (by omega)
        have e := sd i (by omega)
        have e' : (x i : ℤ) + x (i + 1 + 1) = 2 * x (i + 1) := by exact_mod_cast e
        refine ⟨?_, ?_⟩
        · rw [h2]
          push_cast
          ring
        · have e2 : (x (i + 1 + 1) : ℤ) = 2 * x (i + 1) - x i := by linarith
          rw [e2, h1, h2]
          push_cast
          ring
    have full : ∀ i, i < k → (x i : ℤ) = x 0 + (i : ℤ) * ((x 1 : ℤ) - x 0) := by
      intro i hi
      cases i with
      | zero => simp
      | succ j =>
        rw [(key j (by omega)).2]
        push_cast
        ring
    have hne : x 0 ≠ x 1 := by
      intro h
      apply hd
      have hdd : ((x 1 : ℕ) : ZMod p) - ((x 0 : ℕ) : ZMod p) = d := by
        rw [(hx 0 (by omega)).2, (hx 1 (by omega)).2]
        push_cast
        ring
      rw [h, sub_self] at hdd
      exact hdd.symm
    apply hfree
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
      have h := full i hi
      have e : x 0 + i * (x 1 - x 0) = x i := by
        zify [hlt.le]
        linear_combination -h
      rw [e]
      exact (hx i hi).1
    · refine ⟨x (k - 1), x 0 - x 1, by omega, fun j hj => ?_⟩
      have h1 := full (k - 1) (by omega)
      have h2 := full (k - 1 - j) (by omega)
      have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have c2 : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j := by omega
      rw [c1] at h1
      rw [c2] at h2
      have e : x (k - 1) + j * (x 0 - x 1) = x (k - 1 - j) := by
        zify [hgt.le]
        linear_combination h1 - h2
      rw [e]
      exact (hx _ (by omega)).1

end OMA.Erdos142KLift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3_H1_R1.H1 :=
  fun k N p hk hp S hS hfree => OMA.Erdos142KLift.klift k N p hk hp S hS hfree
