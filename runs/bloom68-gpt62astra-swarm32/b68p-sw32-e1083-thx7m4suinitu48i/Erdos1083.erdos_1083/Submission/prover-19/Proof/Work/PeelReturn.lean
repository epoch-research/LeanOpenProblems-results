import Submission.Proof.Work.OwnPeel

/-! # Actual parent-scale returns of a dirty strict child

This file prices a returned source rectangle only at target labels for which an
actual selected edge occurs. The shape `t` and its (excess) order remain the same
as in the child certificate; containment caps are transferred from the parent.
-/

namespace Erdos1083.OwnPeel.Cert
open Finset

variable {α β T : Type*} {test : T → α → Prop} {grade cap : T → ℕ}
  {P : Finset α} (C : Cert test cap grade P)

/-- Returned containers, batched by actual order. -/
noncomputable def atGrade (k : ℕ) := C.names.filter (fun t => grade t = k)

@[simp] theorem mem_atGrade {k : ℕ} {t : T} : t ∈ C.atGrade k ↔ t ∈ C.names ∧ grade t = k :=
  mem_filter

/-- Actual queries asked of the higher-order instance. The edge mask `S` need not
contain every compatible pair, nor be dense in the full queried rectangles. -/
noncomputable def promotedFlags (k : ℕ) (S : Finset (α × β)) (Y : Finset β)
    (full : T → β → Prop) : Finset (T × β) := by
  classical exact (C.atGrade k ×ˢ Y).filter fun z => full z.1 z.2 ∧
    ∃ x ∈ C.support z.1, (x,z.2) ∈ S

@[simp] theorem mem_promotedFlags {k : ℕ} {S : Finset (α × β)} {Y : Finset β}
    {full : T → β → Prop} {t : T} {y : β} : (t,y) ∈ C.promotedFlags k S Y full ↔
    t ∈ C.names ∧ grade t = k ∧ y ∈ Y ∧ full t y ∧ ∃ x ∈ C.support t, (x,y) ∈ S := by
  classical simp [promotedFlags, and_assoc]

/-- Any old forbidden rectangle lifted by containment excludes the corresponding
new pair, without charging a square of the size of some candidate large clique. -/
theorem promoted_avoids {k : ℕ} {S : Finset (α × β)} {Y : Finset β} {full : T → β → Prop}
    {bad : α → β → Prop} {newBad : T → β → Prop} (safe : ∀ z ∈ S, ¬bad z.1 z.2)
    (lift : ∀ t ∈ C.names, ∀ y, newBad t y → ∀ x, test t x → bad x y)
    {z : T × β} (hz : z ∈ C.promotedFlags k S Y full) : ¬newBad z.1 z.2 := by
  obtain ⟨t,y⟩ := z
  obtain ⟨ht,_,_,_,x,hx,hxy⟩ := (C.mem_promotedFlags).mp hz
  exact fun h => safe (x,y) hxy (lift t ht y h x (mem_trace.mp hx).2)

/-- General transfer of a containment count, using just disjointness and a
uniform lower bound on block size over the given grade. -/
theorem filter_card_mul_le {k lower : ℕ} {Q : T → Prop} [DecidablePred Q] {testParent : Finset α}
    (hlo : ∀ t ∈ C.atGrade k, lower ≤ (C.support t).card)
    (hsub : ∀ t ∈ C.atGrade k, Q t → C.support t ⊆ testParent) :
    ((C.atGrade k).filter Q).card * lower ≤ testParent.card := by
  classical
  let A := (C.atGrade k).filter Q
  have ha {t : T} (ht : t∈A) : t∈C.atGrade k := (mem_filter.mp ht).1
  have hd : (A:Set T).PairwiseDisjoint C.support := C.disj.subset (fun _ ht =>
    (C.mem_atGrade.mp (ha ht)).1)
  calc
    A.card * lower ≤ ∑ t ∈ A, (C.support t).card := by
      simpa only [Nat.nsmul_eq_mul] using card_nsmul_le_sum A (fun t => (C.support t).card)
         lower (fun t ht => hlo t (ha ht))
    _ = (A.biUnion C.support).card := (card_biUnion hd).symm
    _ ≤ testParent.card := card_le_card (biUnion_subset.mpr fun t ht =>
      hsub t (ha ht) (mem_filter.mp ht).2)

/-- Transfer from a parent scale `R` to a reported grade-`k` container count.
The constant `M` may depend on the fixed cut tier (child scale `r`, `R ≤ M*r`),
not on the point counts. `P₀` is a *parent* trace, possibly much larger than the
child's support. This is uniform over every larger containment test. -/
theorem cap_at_parent {R r M k j : ℕ} (c : Cert test (fun t => r ^ grade t) grade P)
    {Q : T → Prop} [DecidablePred Q] {P₀ : Finset α} (hscale : R ≤ M*r)
    (hkj : k ≤ j) (hcap : P₀.card ≤ R^j)
    (hsub : ∀ t ∈ c.atGrade k, Q t → c.support t ⊆ P₀) :
    ((c.atGrade k).filter Q).card ≤ M^k * R^(j-k) := by
  have h := c.filter_card_mul_le (lower := r^k+1) (fun t ht => by
    obtain ⟨ht,heq⟩ := c.mem_atGrade.mp ht
    have hr : r^k < (c.support t).card := by
      simpa only [Cert.support, heq] using c.rich t ht
    exact Nat.succ_le_of_lt hr) hsub
  apply Nat.le_of_mul_le_mul_right (c := r^k+1) _ (Nat.succ_pos _)
  calc
    _ ≤ R^j := h.trans hcap
    _ = R^(j-k) * R^k := (pow_sub_mul_pow R hkj).symm
    _ ≤ R^(j-k) * (M*r)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hscale k)
    _ = (M^k * R^(j-k)) * r^k := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)

end Erdos1083.OwnPeel.Cert
