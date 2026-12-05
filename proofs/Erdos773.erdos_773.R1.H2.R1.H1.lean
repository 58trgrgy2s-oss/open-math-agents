import OMAReductions.R_Erdos773_erdos_773_R1_H2_R1

-- Step Erdos773.erdos_773.R1.H2.R1.H1: hypothesis H1 of reduction Erdos773.erdos_773.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- H1: |A|^m ≥ N^(m-1) for every m gives |A| ≥ N^(1-ε): take m = ⌈1/ε⌉+2 and m-th roots (exponent bookkeeping).

open Filter

namespace OMA.P_Erdos773_erdos_773_R1_H2_R1_H1

/-- If `x^(m-1) ≤ c^m` with `x ≥ 1`, `m ≥ 1` and `1/m ≤ ε`, then `x^(1-ε) ≤ c`. -/
theorem root_bound (x c : ℕ) (m : ℕ) (ε : ℝ) (hx : 1 ≤ x) (hm : 1 ≤ m)
    (hε : 1 / (m : ℝ) ≤ ε) (h : x ^ (m - 1) ≤ c ^ m) :
    (x : ℝ) ^ (1 - ε) ≤ (c : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (((m - 1 : ℕ) : ℝ) * (m : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    rw [Nat.cast_sub hm]
    field_simp
    rw [one_div, inv_le_iff_one_le_mul₀ hm0] at hε
    push_cast
    nlinarith
  have h2 : (x : ℝ) ^ (((m - 1 : ℕ) : ℝ) * (m : ℝ)⁻¹)
      = (((x : ℝ)) ^ (m - 1)) ^ (m : ℝ)⁻¹ := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  have h3 : (((x : ℝ)) ^ (m - 1)) ^ (m : ℝ)⁻¹ ≤ (((c : ℝ)) ^ m) ^ (m : ℝ)⁻¹ := by
    apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
  have h4 : (((c : ℝ)) ^ m) ^ (m : ℝ)⁻¹ = c :=
    Real.pow_rpow_inv_natCast (by positivity) (by omega)
  linarith [h1, h2, h3, h4]

end OMA.P_Erdos773_erdos_773_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1_H2_R1.H1 := by
  intro hyp ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 2 with hmdef
  obtain ⟨K, hK⟩ := hyp m (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hA, hcard, hS⟩ := hK k hk
  refine ⟨A, hA, ?_, hS⟩
  apply OMA.P_Erdos773_erdos_773_R1_H2_R1_H1.root_bound _ _ m ε (Nat.one_le_two_pow) (by omega)
  · have hm : (1 / ε) < (m : ℝ) := by
      have := Nat.le_ceil (1 / ε)
      rw [hmdef]; push_cast; linarith
    rw [div_lt_iff₀ hε] at hm
    rw [div_le_iff₀ (by positivity)]
    linarith
  · exact hcard

