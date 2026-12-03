import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1

-- Step CernyConjecture.cerny_conjecture.R2.H1.R1.H1.R1.H2: induction on the word length m.
-- For any set T of states, the letters together send exactly |α| |T| states into T, since
-- the (state, letter) pairs landing in T are counted fibrewise over T and every state has
-- exactly |α| incoming pairs. Splitting off the first letter of a word and applying this to
-- the set of states that the rest of the word sends into S gives the factor |α| per letter.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1_H2

/-- One step of the averaging: with all in-degrees equal to `|α|`, the letters together send
exactly `|α| |T|` states into `T`. -/
theorem step_sum {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (hdeg : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α)
    (T : Set σ) :
    ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T := by
  classical
  have hT : Nat.card T = (Finset.univ.filter (fun r => r ∈ T)).card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    congr 1
    ext r
    simp
  have hl : ∀ a : α, Nat.card {q : σ // M.step q a ∈ T} =
      (Finset.univ.filter (fun q => M.step q a ∈ T)).card := by
    intro a
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : ∀ r : σ, (Finset.univ.filter (fun t : σ × α => M.step t.1 t.2 = r)).card =
      Fintype.card α := by
    intro r
    rw [← hdeg r, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hl, hT]
  have h1 : ∑ a : α, (Finset.univ.filter (fun q => M.step q a ∈ T)).card =
      (Finset.univ.filter (fun t : σ × α => M.step t.1 t.2 ∈ T)).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
  have h2 : (Finset.univ.filter (fun t : σ × α => M.step t.1 t.2 ∈ T)).card =
      ∑ r ∈ Finset.univ.filter (fun r => r ∈ T),
        (Finset.univ.filter (fun t : σ × α => M.step t.1 t.2 = r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t : σ × α => M.step t.1 t.2)
      (t := Finset.univ.filter (fun r => r ∈ T))]
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hr, h⟩
    · intro t ht
      simpa using ht
  rw [h1, h2, Finset.sum_congr rfl (fun r _ => hd r), Finset.sum_const, smul_eq_mul, mul_comm]

theorem avg {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ)
    (hdeg : ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) :
    ∀ (m : ℕ) (S : Set σ),
      ∑ v : Fin m → α, Nat.card {q : σ // M.evalFrom q (List.ofFn v) ∈ S} =
        Fintype.card α ^ m * Nat.card S := by
  intro m S
  induction m with
  | zero =>
    simp only [List.ofFn_zero, DFA.evalFrom_nil, Finset.univ_unique, Finset.sum_singleton,
      pow_zero, one_mul]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).sum_comp]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      DFA.evalFrom_cons]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hw : ∀ w : Fin m → α, ∑ a : α,
        Nat.card {q : σ // M.evalFrom (M.step q a) (List.ofFn w) ∈ S} =
          Fintype.card α * Nat.card {r : σ // M.evalFrom r (List.ofFn w) ∈ S} :=
      fun w => step_sum M hdeg {r | M.evalFrom r (List.ofFn w) ∈ S}
    rw [Finset.sum_congr rfl (fun w _ => hw w), ← Finset.mul_sum, ih, pow_succ]
    ring

end OMA.P_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro α σ _ _ M hdeg m S
  exact OMA.P_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1_H2.avg M hdeg m S
