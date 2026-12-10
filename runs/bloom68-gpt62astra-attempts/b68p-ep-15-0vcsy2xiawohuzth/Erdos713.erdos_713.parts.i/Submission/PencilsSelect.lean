import Submission.PencilsCounts

/-! # Averaging over collinear triples

A bad ordered pair is charged *on each of its lines*. Pairs with multiplicity ≥ 2
are charged directly to the ordered excess, rather than to their number.
-/
namespace E713.Pencils
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

private def compatible (G : SimpleGraph V) (h : ℕ) (i j : V) :=
  i ≠ j ∧ cg G i j = 1 ∧ (missing G i).card ≤ h ∧ (missing G j).card ≤ h ∧ pairCost G i j ≤ h

private def penalty (G : SimpleGraph V) (h : ℕ) (i j : V) := if compatible G h i j then 0 else h

private lemma weighted_bad (G : SimpleGraph V) {M : ℕ} (deg : ∀ x, (N G x).card ≤ M) (h : ℕ) :
    ∑ L, ∑ i ∈ N G L, ∑ j ∈ N G L, penalty G h i j ≤
      h*(Fintype.card V*M + 2*excess G 1) + 2*Fintype.card V*(∑ i, (missing G i).card) +
      2*M^2*excess G 1 := by
  have cap := total_cost G deg
  have bound (i j : V) : cg G i j * penalty G h i j ≤
      (if i = j then h*M else 0) + 2*h*errorTerm G i j + (missing G i).card + (missing G j).card + pairCost G i j := by
    by_cases e : i = j
    · subst j
      simp only [cg_self, penalty, compatible, ne_self_iff_false, false_and, if_false, if_true,
        errorTerm, mul_zero, add_zero]
      have := Nat.mul_le_mul_right h (deg i); nlinarith
    simp only [if_neg e, errorTerm, zero_add]
    by_cases g : compatible G h i j
    · simp [penalty, g]
    rw [penalty, if_neg g]
    by_cases c : cg G i j ≤ 1
    · by_cases z : cg G i j = 0
      · simp [z]
      have one : cg G i j = 1 := by omega
      simp only [one, one_mul, Nat.sub_self, mul_zero, zero_add]
      by_contra! lt
      exact g ⟨e, one, by omega, by omega, by omega⟩
    · have hn : cg G i j ≤ 2*(cg G i j - 1) := by omega
      have := Nat.mul_le_mul_right h hn; nlinarith
  rw [wedges]
  have tot := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => bound i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    smul_eq_mul, ← mul_sum] at tot
  calc _ ≤ _ := tot
       _ ≤ _ := by unfold excess errorTerm at *; nlinarith

/-- Without a triangle of compatible directions, every ordered triple pays `h` in
at least one of its three pair positions (this includes triples with repeats). -/
private lemma no_triangle_cost {s : Finset V} {h : ℕ} (G : SimpleGraph V)
    (no : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ¬(compatible G h i j ∧ compatible G h i k ∧ compatible G h j k)) :
    h*s.card^3 ≤ 3*s.card*(∑ i ∈ s, ∑ j ∈ s, penalty G h i j) := by
  let w := penalty G h
  have pt (i) (hi : i ∈ s) (j) (hj : j ∈ s) (k) (hk : k ∈ s) : h ≤ w i j + w i k + w j k := by
    have := no i hi j hj k hk
    dsimp only [w, penalty]; split_ifs <;> first | omega | exact False.elim (this ⟨by assumption, by assumption, by assumption⟩)
  calc h*s.card^3 = ∑ _i ∈ s, ∑ _j ∈ s, ∑ _k ∈ s, h := by simp; ring
       _ ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (w i j + w i k + w j k) :=
         sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => pt i hi j hj k hk
       _ = _ := by simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, w]; ring

/-- The finite selection inequality, before replacing the local counts by global moments. -/
theorem table_of_cap (G : SimpleGraph V) (free : F.Free G) {M h : ℕ} (deg : ∀ x, (N G x).card ≤ M)
    (gap : 3*M*(h*(Fintype.card V*M + 2*excess G 1) + 2*Fintype.card V*(∑ i, (missing G i).card) +
      2*M^2*excess G 1) + 3*h*M^2*deficit G M < h*Fintype.card V*M^3) :
    ∃ T : Fin M → Fin M → Option (Fin M), Closed T ∧
      holes T + Fintype.card V ≤ M^2 + 4*M + 4 + 6*h := by
  classical
  by_cases good : ∃ L, ∃ i ∈ N G L, ∃ j ∈ N G L, ∃ k ∈ N G L,
      compatible G h i j ∧ compatible G h i k ∧ compatible G h j k
  · obtain ⟨L,i,hi,j,hj,k,hk,⟨nij,cij,mi,mj,bij⟩,⟨nik,cik,_,mk,bik⟩,⟨njk,cjk,_,_,bjk⟩⟩ := good
    let d : Fin 3 ↪ V := ⟨![i,j,k], by
      intro a b e
      fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (nij e) | exact False.elim (nij e.symm)
                                             | exact False.elim (nik e) | exact False.elim (nik e.symm)
                                             | exact False.elim (njk e) | exact False.elim (njk e.symm)⟩
    apply table_of_directions G free deg L d _ _ _ bij bik bjk
    · intro a; fin_cases a <;> first | exact ((G.mem_neighborFinset ..).mp hi).symm
                                     | exact ((G.mem_neighborFinset ..).mp hj).symm
                                     | exact ((G.mem_neighborFinset ..).mp hk).symm
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | contradiction | exact cij | exact cik | exact cjk
        | exact (cg_comm G _ _).trans cij | exact (cg_comm G _ _).trans cik | exact (cg_comm G _ _).trans cjk
    · intro a; fin_cases a <;> first | exact mi | exact mj | exact mk
  · exfalso
    push Not at good
    have local_bound (L) : h*M^3 ≤ 3*M*(∑ i ∈ N G L, ∑ j ∈ N G L, penalty G h i j) +
        3*h*M^2*(M-(N G L).card) := by
      have nt := no_triangle_cost G (s := N G L) (h := h) (by
        intro i hi j hj k hk t; exact good L i hi j hj k hk t.1 t.2.1 t.2.2)
      have hc := Nat.mul_le_mul_right (∑ i ∈ N G L, ∑ j ∈ N G L, penalty G h i j)
        (Nat.mul_le_mul_left 3 (deg L))
      have lo : M^3 ≤ (N G L).card^3 + 3*M^2*(M-(N G L).card) := by
        have := Nat.sub_add_cancel (deg L)
        generalize hu : M - (N G L).card = u at *
        rw [← this]; ring_nf; omega
      have := Nat.mul_le_mul_left h lo; nlinarith
    have tot := sum_le_sum (s := univ) fun L _ => local_bound L
    simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at tot
    have up := Nat.mul_le_mul_left (3*M) (weighted_bad G deg h)
    change _ < _ at gap
    unfold deficit at gap
    nlinarith

end
end E713.Pencils
