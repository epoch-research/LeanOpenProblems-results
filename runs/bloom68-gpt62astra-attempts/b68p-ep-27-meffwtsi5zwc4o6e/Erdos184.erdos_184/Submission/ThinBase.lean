import Submission.ThinRow
import Submission.ThinCuts

/-! The edge-by-row count, carried through the iteration as a bound for every
possible final subgraph. No list of previously chosen paths is needed. -/
namespace EG.Thin
open SimpleGraph

/-- For an arbitrary eventual residual `F`, charge every edge meeting the row
to one of its incidences. Row degree is at least one at each occupied vertex. -/
private lemma rowCharge {S : VS} {R C F : ES} {D : ℕ} (hv : Valid S R) (hf : F ⊆ R)
    (hr : (onV R (S \ verts C)).card ≤ D) :
    F.card ≤ D + ∑ x ∈ S, deg F x * deg C x := by
  let T := S ∩ verts C
  have inc : F ⊆ onV R (S \ verts C) ∪ atV F T := by
    intro e he; by_cases hh : ∃ z ∈ T, z ∈ e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hh⟩)
    apply Finset.mem_union_left; apply Finset.mem_filter.mpr; refine ⟨hf he, ?_⟩
    intro z hz; have hs := ends hv (hf he) hz
    exact Finset.mem_sdiff.mpr ⟨hs, fun h ↦ hh ⟨_, Finset.mem_inter.mpr ⟨hs,h⟩, Sym2.mem_toFinset.mp hz⟩⟩
  have hdeg : ∑ x ∈ T, deg F x ≤ ∑ x ∈ T, deg F x * deg C x := by
    apply Finset.sum_le_sum; intro x hx
    simpa using Nat.mul_le_mul_left (deg F x) (show 1 ≤ deg C x from deg_pos (Finset.mem_inter.mp hx).2)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ deg F x * deg C x) (show T ⊆ S from Finset.inter_subset_left) (by intros; omega)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans (Nat.add_le_add hr ((card_atV_le ..).trans (hdeg.trans hsum))))

private lemma expandThin {b : ℕ} {S : VS} {E : ES} (hb : 2000 ≤ b) (hv : Valid S E) (hn : S.card ≤ b^100) (hx : Expands b S E) :
    ∃ J ⊆ E, cost (E \ J) ≤ 4*S.card ∧ J.card ≤ S.card*(2*b^99) := by
  by_cases hsmall : S.card < 2
  · exact ⟨E, Finset.Subset.rfl, by simp, (card_edges hv).trans (Nat.mul_le_mul_left _ (by have := pow_pos (by omega : 0 < b) 99; omega))⟩
  obtain ⟨U, hu, hUc, lk⟩ := exists_router hv hb hn (by omega) hx
  -- Summing the charges immediately in the spent-edge degrees avoids storing rows.
  have aux (i : ℕ) (hi : i ≤ 4*S.card) : ∃ J ⊆ E, cost (E \ J) ≤ i ∧ (atV (E \ J) U).card ≤ i*b^15 ∧
      ∀ F ⊆ J, i*F.card ≤ i*(S.card*b^99) + ∑ x ∈ S, deg F x * deg (E \ J) x := by
    induction i with
    | zero => exact ⟨E, Finset.Subset.rfl, by simp, by simp [atV], by simp⟩
    | succ i ih =>
      obtain ⟨R, hR, hcR, spent, account⟩ := ih (by omega)
      obtain ⟨C,hC,hpiece,hcost,hr⟩ := row hb hn hv hu hUc lk hR (spent.trans (Nat.mul_le_mul_right _ (by omega)))
      let J := R \ C
      have hJR : J ⊆ R := Finset.sdiff_subset
      have eqn : E \ J = (E \ R) ∪ C := by
        ext e; simp [J]; constructor <;> intro he
        · tauto
        · rcases he with h | h
          · tauto
          · exact ⟨hR (hC h), fun _ ↦ h⟩
      have hd : Disjoint (E \ R) C := Finset.disjoint_left.mpr fun e he hh ↦ (Finset.mem_sdiff.mp he).2 (hC hh)
      have hc₁ : cost C ≤ 1 := hpiece.elim (fun h ↦ cost_piece (Or.inl h)) (fun h ↦ by simp [h])
      refine ⟨J, hJR.trans hR, ?_, ?_, ?_⟩
      · rw [eqn]; exact (cost_union hd).trans (by omega)
      · rw [eqn, atV_union, Nat.succ_mul]; exact (Finset.card_union_le ..).trans (Nat.add_le_add spent hcost)
      · intro F hf; have hFR := hf.trans hJR; have h₁ := account F hFR; have h₂ := rowCharge (validSub hv hR) hFR hr
        simp only [eqn, deg_add hd, Nat.mul_add, Finset.sum_add_distrib, Nat.succ_mul]; omega
  obtain ⟨J, hJ, hc, _, account⟩ := aux (4*S.card) le_rfl
  -- At an end of a final edge, at most `n` incidences can ever have been spent.
  specialize account J Finset.Subset.rfl
  have hsum : ∑ x ∈ S, deg J x * deg (E \ J) x ≤ 2*J.card*S.card := calc
    _ ≤ ∑ x ∈ S, deg J x * S.card := Finset.sum_le_sum (fun x _ ↦ Nat.mul_le_mul_left _ (deg_le (validSub hv Finset.sdiff_subset) x))
    _ = (∑ x ∈ S, deg J x)*S.card := (Finset.sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (degree_sum S J)
  refine ⟨J, hJ, hc, Nat.le_of_mul_le_mul_right (c := 2*S.card) ?_ (by omega)⟩
  nlinarith only [hsum, account]

/-- Base saving in integer scale: linear cost, residual density at most `3*b^99`
for every order at most `b^100`, uniformly in `b`. -/
theorem thinScale {b : ℕ} (hb : 2000 ≤ b) (S : VS) (E : ES) (hv : Valid S E) (hn : S.card ≤ b^100) :
    ∃ J ⊆ E, cost (E \ J) ≤ 4*S.card ∧ J.card ≤ S.card*(3*b^99) :=
  cutReduce hb (fun _ _ h n x ↦ expandThin hb h n x) S E hv hn

end EG.Thin
