import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1
import Mathlib

open SimpleGraph Finset
open scoped Classical

namespace OMAW14R38

theorem sum_filter_iso {α β : Type*} [Fintype α] [AddCommMonoid β] (e : α ≃ α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (f g : α → β)
    (hp : ∀ x, p x ↔ q (e x)) (hf : ∀ x, p x → f x = g (e x)) :
    ∑ x ∈ univ.filter p, f x = ∑ x ∈ univ.filter q, g x := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro x
  by_cases h : p x
  · rw [if_pos h, if_pos ((hp x).1 h), hf x h]
  · rw [if_neg h, if_neg (fun h' => h ((hp x).2 h'))]

theorem L1 {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v u : Fin 27) :
    (univ.filter fun w => J.Adj (e v) w ∧ J.Adj (e u) w).card
      = (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card := by
  symm
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  apply sum_filter_iso e.toEquiv
  · intro x
    simp [e.map_adj_iff]
  · intro x _
    rfl

theorem L2 {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27) :
    (∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u),
        2 ^ (5 * (univ.filter fun w => J.Adj (e v) w ∧ J.Adj u w).card))
      = ∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u),
        2 ^ (5 * (univ.filter fun w => G.Adj v w ∧ G.Adj u w).card) := by
  symm
  apply sum_filter_iso e.toEquiv
  · intro x
    simp [e.map_adj_iff]
  · intro x _
    try simp only [RelIso.coe_fn_toEquiv]
    first | rw [L1 e v x] | erw [L1 e v x]

theorem L3 {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27) :
    (∑ u ∈ univ.filter (fun u => J.Adj (e v) u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ J.Adj u t),
          2 ^ (5 * (univ.filter fun w => J.Adj u w ∧ J.Adj t w).card)) ^ 2)
      = ∑ u ∈ univ.filter (fun u => G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 2 := by
  symm
  apply sum_filter_iso e.toEquiv
  · intro x
    simp [e.map_adj_iff]
  · intro x _
    try simp only [RelIso.coe_fn_toEquiv]
    first | rw [L2 e x] | erw [L2 e x]

theorem L4 {G J : SimpleGraph (Fin 27)} (e : G ≃g J) (v : Fin 27) :
    (∑ u ∈ univ.filter (fun u => u ≠ e v ∧ ¬ J.Adj (e v) u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ J.Adj u t),
          2 ^ (5 * (univ.filter fun w => J.Adj u w ∧ J.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => J.Adj (e v) w ∧ J.Adj u w).card + 1))
      = ∑ u ∈ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u), (∑ t ∈ univ.filter (fun t => t ≠ u ∧ ¬ G.Adj u t),
          2 ^ (5 * (univ.filter fun w => G.Adj u w ∧ G.Adj t w).card)) ^ 3 *
        ((univ.filter fun w => G.Adj v w ∧ G.Adj u w).card + 1) := by
  symm
  apply sum_filter_iso e.toEquiv
  · intro x
    simp [e.map_adj_iff]
  · intro x _
    try simp only [RelIso.coe_fn_toEquiv]
    first | rw [L2 e x, L1 e v x] | erw [L2 e x, L1 e v x]

end OMAW14R38

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R1_H2_R1.H1 := by
  intro F hF G J hGJ
  obtain ⟨e⟩ := hGJ
  subst hF
  beta_reduce
  apply Fintype.sum_equiv e.toEquiv
  intro v
  try simp only [RelIso.coe_fn_toEquiv]
  first | rw [OMAW14R38.L2 e v, OMAW14R38.L3 e v, OMAW14R38.L4 e v] | erw [OMAW14R38.L2 e v, OMAW14R38.L3 e v, OMAW14R38.L4 e v]
