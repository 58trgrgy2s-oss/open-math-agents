import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

-- Step Erdos322.erdos_322.R1.H2.R1.H1: hypothesis H1 of reduction Erdos322.erdos_322.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- H1: if for every k ≥ 4 some power m ≥ 1 has n < r(k,n)^m for arbitrarily large n, then
-- n^c < r(k,n) for infinitely many n with c = 1/m (take m-th roots). Holds for any r.

namespace OMA.P_Erdos322_erdos_322_R1_H2_R1_H1

theorem generic (r : ℕ → ℕ → ℕ)
    (h : ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n < (r k n) ^ m) :
    ∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ), {n : ℕ | (n : ℝ) ^ c < r k n}.Infinite := by
  intro k hk
  obtain ⟨m, hm, hN⟩ := h k hk
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact ne_of_gt this
  refine ⟨(m : ℝ)⁻¹, by positivity, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hlt⟩ := hN (N + 1)
  refine ⟨n, ?_, by omega⟩
  show (n : ℝ) ^ (m : ℝ)⁻¹ < r k n
  have hlt' : (n : ℝ) < ((r k n : ℝ)) ^ m := by exact_mod_cast hlt
  have hr0 : (0 : ℝ) ≤ r k n := by positivity
  calc (n : ℝ) ^ (m : ℝ)⁻¹ < (((r k n : ℝ)) ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_lt_rpow (by positivity) hlt' (by positivity)
    _ = r k n := Real.pow_rpow_inv_natCast hr0 (by omega)

end OMA.P_Erdos322_erdos_322_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h
  exact OMA.P_Erdos322_erdos_322_R1_H2_R1_H1.generic _ h
