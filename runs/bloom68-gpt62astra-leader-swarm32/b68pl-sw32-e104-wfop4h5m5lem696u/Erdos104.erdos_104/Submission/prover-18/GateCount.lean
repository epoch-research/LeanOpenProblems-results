import FormalConjecturesUtil

/-! Three-row decoding gates for incidences with two possible centers per row. -/
namespace Erdos104.GateCount
open Finset

variable {I C X : Type*}

/-- An admissible output of a row lies on a carrier of at least one of its possible centers. -/
def Hit (L : I → Finset C) (R : C → X → Prop) (i : I) (x : X) := ∃ c∈L i, R c x

def Good (L : I → Finset C) (R : C → X → Prop) (p : X) (a b c : I) : Prop :=
  Disjoint (L a) (L b) ∧ Disjoint (L a) (L c) ∧ Disjoint (L b) (L c) ∧
    ∀ x, Hit L R a x → Hit L R b x → Hit L R c x → x=p

section classical
attribute [local instance] Classical.propDecidable Classical.decEq

noncomputable def gates (T : Finset I) (L : I→Finset C) (R : C→X→Prop) (p : X) : Finset (I×I×I) :=
  (T ×ˢ (T ×ˢ T)).filter (fun t ↦ Good L R p t.1 t.2.1 t.2.2)

private lemma disjoint_count (T : Finset I) (L : I→Finset C) {m : ℕ}
    (h : ∀ c, (T.filter (fun i ↦ c∈L i)).card ≤ m) (s : Finset C) :
    (T.filter (fun i ↦ ¬Disjoint s (L i))).card ≤ s.card*m := calc
  _ ≤ (s.biUnion (fun c ↦ T.filter (fun i ↦ c∈L i))).card := by
    apply card_le_card
    intro i hi
    obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨(mem_filter.mp hi).1,hc'⟩⟩
  _ ≤ _ := card_biUnion_le.trans (by simpa using sum_le_sum (s := s) (fun c _ ↦ h c))

private lemma two_rows (R : C→X→Prop) {r : ℕ} (h : ∀ a b : C, a≠b →
    ∃ U : Finset X, U.card≤r ∧ ∀ x, R a x → R b x → x∈U) {A B : Finset C} (hab : Disjoint A B) :
    ∃ U : Finset X, U.card ≤ A.card*B.card*r ∧
      ∀ x, (∃ a∈A,R a x) → (∃ b∈B,R b x) → x∈U := by
  let pairs := A ×ˢ B
  have H (p : pairs) : ∃ U : Finset X, U.card≤r ∧ ∀ x, R p.val.1 x → R p.val.2 x → x∈U := by
    apply h; intro he
    have hp := mem_product.mp p.property
    exact Finset.disjoint_left.mp hab hp.1 (he ▸ hp.2)
  choose S hs hS using H
  refine ⟨univ.biUnion S, card_biUnion_le.trans (by simpa [pairs] using sum_le_sum (s := univ) (fun p _ ↦ hs p)),?_⟩
  rintro x ⟨a,ha,hax⟩ ⟨b,hb,hbx⟩
  let t : pairs := ⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩
  exact mem_biUnion.mpr ⟨t,mem_univ _,hS t x hax hbx⟩

private lemma third_count (T : Finset I) (L : I→Finset C) (R : C→X→Prop) (p : X)
    (a b : I) (hab : Disjoint (L a) (L b)) {l r m o : ℕ} (hla : (L a).card≤l) (hlb : (L b).card≤l)
    (hr : ∀ a b:C, a≠b → ∃ U : Finset X, U.card ≤ r ∧ ∀ x, R a x → R b x → x∈U)
    (hm : ∀ c, (T.filter fun i ↦ c∈L i).card ≤ m) (ho : ∀ x, x≠p → (T.filter fun i ↦ Hit L R i x).card ≤ o) :
    T.card - (2*l*m+l^2*r*o) ≤ (T.filter fun c ↦ Good L R p a b c).card := by
  obtain ⟨U,hU,h⟩ := two_rows R hr hab
  let A := T.filter fun c ↦ ¬Disjoint (L a) (L c)
  let B := T.filter fun c ↦ ¬Disjoint (L b) (L c)
  let Z := (U.erase p).biUnion fun x ↦ T.filter fun c ↦ Hit L R c x
  have ha : A.card ≤ l*m := (disjoint_count T L hm _).trans (Nat.mul_le_mul_right _ hla)
  have hb : B.card ≤ l*m := (disjoint_count T L hm _).trans (Nat.mul_le_mul_right _ hlb)
  have hz : Z.card ≤ l^2*r*o := calc
    _ ≤ ∑ x∈U.erase p, o := card_biUnion_le.trans (sum_le_sum fun _ hx ↦ ho _ (mem_erase.mp hx).1)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sq]
      gcongr
      exact (card_le_card (erase_subset ..)).trans (hU.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hla hlb)))
  have hh : (T.filter fun c ↦ ¬Good L R p a b c).card ≤ 2*l*m+l^2*r*o := calc
    _ ≤ ((A ∪ B) ∪ Z).card := by
      apply card_le_card
      intro c hc
      obtain ⟨hc,ng⟩ := mem_filter.mp hc
      by_contra! out
      simp only [mem_union,not_or,A,B,mem_filter,hc,true_and,not_not] at out
      apply ng
      refine ⟨hab,out.1.1,out.1.2,?_⟩
      intro x hx hy hz
      by_contra he
      exact out.2 <| mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨he,h _ hx hy⟩,mem_filter.mpr ⟨hc,hz⟩⟩
    _ ≤ _ := (card_union_le _ _).trans (by have := card_union_le A B; rw [two_mul,add_mul]; omega)
  have := T.card_filter_add_card_filter_not (fun c ↦ Good L R p a b c)
  omega

/-- Uniformly many ordered three-row gates. With `l=r=2`, the row and center codegree
bounds, the two loss terms are `2m` and `4m+8o`. Multiple row labels are allowed. -/
theorem gates_card (T : Finset I) (L : I→Finset C) (R : C→X→Prop) (p : X) {l r m o : ℕ}
    (hl : ∀ a∈T, (L a).card≤l)
    (hr : ∀ a b:C, a≠b → ∃ U : Finset X, U.card≤r ∧ ∀ x, R a x → R b x → x∈U)
    (hm : ∀ c, (T.filter fun i ↦ c∈L i).card ≤ m) (ho : ∀ x, x≠p → (T.filter fun i ↦ Hit L R i x).card ≤ o) :
    T.card*(T.card-l*m)*(T.card-(2*l*m+l^2*r*o)) ≤ (gates T L R p).card := by
  let k := T.card-(2*l*m+l^2*r*o)
  have hsum : (gates T L R p).card = ∑ a∈T, ∑ b∈T, (T.filter fun c ↦ Good L R p a b c).card := by
    simp only [gates,card_filter, sum_product]
  rw [hsum,mul_assoc]
  change T.card*((T.card-l*m)*k) ≤ _
  calc
    _ = ∑ _a∈T, (T.card-l*m)*k := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      let P := T.filter fun b ↦ Disjoint (L a) (L b)
      have hP : T.card-l*m ≤ P.card := by
        have h1 := (disjoint_count T L hm (L a)).trans (Nat.mul_le_mul_right _ (hl _ ha))
        have := T.card_filter_add_card_filter_not (fun b ↦ Disjoint (L a) (L b))
        dsimp [P]; omega
      calc (T.card-l*m)*k ≤ P.card*k := Nat.mul_le_mul_right _ hP
        _ = ∑ _b∈P,k := by simp
        _ ≤ ∑ b∈P, (T.filter fun c ↦ Good L R p a b c).card := by
          apply sum_le_sum
          intro b hb
          obtain ⟨hb,h2⟩ := mem_filter.mp hb
          exact third_count T L R p _ _ h2 (hl _ ha) (hl _ hb) hr hm ho
        _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

end classical
end Erdos104.GateCount
