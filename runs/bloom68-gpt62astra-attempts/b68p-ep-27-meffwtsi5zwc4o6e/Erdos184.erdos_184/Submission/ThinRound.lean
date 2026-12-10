import Submission.ThinBase

/-! Circumference bootstrap. First pay for cycles above the initial cutoff;
only then localize. The scale in the base saving is uniform across the bags. -/
namespace EG.Thin
open SimpleGraph

lemma cost_chain {J F E : ES} (hf : F ⊆ E) (hj : J ⊆ F) :
    cost (E \ J) ≤ cost (E \ F) + cost (F \ J) := by
  have eqn : E \ J = (E \ F) ∪ (F \ J) := by
    ext e; have h₁ : e ∈ F → e ∈ E := fun h ↦ hf h
    have h₂ : e ∈ J → e ∈ F := fun h ↦ hj h
    simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [eqn]; exact cost_union (Finset.disjoint_sdiff.symm.mono_right Finset.sdiff_subset)

private lemma deleteLong (E : ES) (t : ℕ) : ∃ R ⊆ E, NoLongCycle R t ∧ cost (E \ R)*t + R.card ≤ E.card := by
  by_cases h : NoLongCycle E t
  · exact ⟨E, Finset.Subset.rfl, h, by simp⟩
  unfold NoLongCycle at h; push Not at h; obtain ⟨C, hC, hcyc, hlen⟩ := h
  have hcnt := Finset.card_sdiff_add_card_eq_card hC
  obtain ⟨R, hr, hcap, hc⟩ := deleteLong (E \ C) t
  have eqn : E \ (E \ C) = C := by ext e; simp; exact fun h ↦ hC h
  have hcost := cost_chain (show E \ C ⊆ E from Finset.sdiff_subset) hr
  rw [eqn] at hcost
  have hp := cost_piece (Or.inl hcyc)
  have hh := Nat.mul_le_mul_right t (show cost (E \ R) ≤ 1 + cost ((E \ C) \ R) by omega)
  rw [Nat.add_mul, Nat.one_mul] at hh
  exact ⟨R, hr.trans Finset.sdiff_subset, hcap, by omega⟩
termination_by E.card

theorem thinBags {b : ℕ} (hb : 2000 ≤ b) (bs : List Bag)
    (hv : ∀ d ∈ bs, Valid d.1 d.2) (hs : ∀ d ∈ bs, d.1.card ≤ b^100)
    (hd : bs.Pairwise fun d f ↦ Disjoint d.2 f.2) :
    ∃ J ⊆ bagEdges bs, cost (bagEdges bs \ J) ≤ 4*bagOrder bs ∧ J.card ≤ bagOrder bs*(3*b^99) := by
  induction bs with
  | nil => exact ⟨∅, by simp, by simp [bagEdges, bagOrder], by simp⟩
  | cons d bs ih =>
    obtain ⟨T, ht, hct, hrt⟩ := ih (fun f hf ↦ hv f (by simp [hf])) (fun f hf ↦ hs f (by simp [hf])) (List.pairwise_cons.mp hd).2
    obtain ⟨J, hj, hcj, hrj⟩ := thinScale hb d.1 d.2 (hv d (by simp)) (hs d (by simp))
    have hdt : Disjoint d.2 (bagEdges bs) := by
      apply Finset.disjoint_left.mpr; intro e he he'
      obtain ⟨f, hf, hef⟩ := mem_bagEdges.mp he'
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hd).1 _ hf) he hef
    have eqn : bagEdges (d :: bs) = d.2 ∪ bagEdges bs := by simp [bagEdges]
    rw [eqn, bagOrder_cons, Nat.mul_add, Nat.add_mul]
    refine ⟨J ∪ T, Finset.union_subset_union hj ht, ?_, (Finset.card_union_le ..).trans (Nat.add_le_add hrj hrt)⟩
    have eqn' : (d.2 ∪ bagEdges bs) \ (J ∪ T) = (d.2 \ J) ∪ (bagEdges bs \ T) := by
      ext e; have h₁ : e ∈ J → e ∈ d.2 := fun h ↦ hj h
      have h₂ : e ∈ T → e ∈ bagEdges bs := fun h ↦ ht h
      have h₃ : e ∈ d.2 → e ∉ bagEdges bs := fun h ↦ Finset.disjoint_left.mp hdt h
      simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [eqn']; exact (cost_union (hdt.mono Finset.sdiff_subset Finset.sdiff_subset)).trans (Nat.add_le_add hcj hct)

/-- An integer-scale round. The long-cycle bill `d` comes from edges of this
input graph, even though the base saving acts on its subsequent residual. -/
theorem round {b : ℕ} (hb : 2000 ≤ b) {S : VS} {E : ES} (hv : Valid S E) :
    ∃ J ⊆ E, ∃ d : ℕ, d*b^100 ≤ E.card ∧ cost (E \ J) ≤ d+8*S.card ∧ J.card ≤ 6*S.card*(2*b)^99 := by
  obtain ⟨R, hr, hcap, hd⟩ := deleteLong E (b^100)
  have hpos := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 100)
  simp only [pow_one] at hpos
  obtain ⟨bs, db, hsum⟩ := bags (validSub hv hr) hcap (by omega)
  have hlarge : 8*b^100 ≤ (2*b)^100 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  obtain ⟨J, hJ, hc, hm⟩ := thinBags (b := 2*b) (by omega) bs db.valid (fun d hd ↦ (db.small d hd).trans hlarge) db.edge_disjoint
  rw [db.edge_cover] at hJ hc
  refine ⟨J, hJ.trans hr, cost (E \ R), by omega, (cost_chain hr hJ).trans (by omega), hm.trans ?_⟩
  nlinarith only [Nat.mul_le_mul_right (3*(2*b)^99) hsum]

end EG.Thin
