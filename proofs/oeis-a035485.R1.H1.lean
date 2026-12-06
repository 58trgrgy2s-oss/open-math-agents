import OMAReductions.R_oeis_a035485_R1

-- Step oeis-a035485.R1.H1: hypothesis H1 of reduction oeis-a035485.R1
-- Credit: @58trgrgy2s-oss (argument as in the reduction's h1_finite by @hafidh561)
-- Each card c ≤ 53 is on top at its first-occurrence stage (A035490), checked by kernel evaluation of the deck recursion.

open OMA.S_oeis_a035485 in
/-- Witness stages are the first occurrences (OEIS A035490); each `top n = c` is checked by
kernel evaluation of the deck recursion. (Same argument as `h1_finite` in the reduction file,
by @hafidh561.) -/
theorem OMA.solution : OMA.R_oeis_a035485_R1.H1 := by
  intro c h1 h53
  refine ⟨([0,1,2,8,5,4,78,37,6,11,28,12,349,13,383,10,18,16,29,17,33,210,14,133,32,60,19,106,57,
    20,48,26,21,35,97,217,25,22,13932,863,205,54,30452,306,2591,40,44,39,49,38,51,47,30] :
    List ℕ).getD (c - 1) 0, ?_⟩
  interval_cases c <;> decide +kernel
