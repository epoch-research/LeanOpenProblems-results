import Submission.Erdos571.DualLargePoles

/-! Avoidance in a rich fibre, followed by greedy selection with a common
reserved set. Vertices and marks are tagged separately. -/
namespace E571Work.Dual.Large
open Finset Function
noncomputable section
open scoped Classical
variable {V M : Type} {s h : ℕ}

abbrev innerPos (i : Fin s) : Fin (s+2) := i.succ.castSucc

def bag (H : Host V M) (p : Route V (s+1)) : Finset (V ⊕ M) :=
  univ.image (fun i : Fin s ↦ Sum.inl (p (innerPos i))) ∪
  univ.biUnion (fun i : Fin (s+1) ↦ (lab H p i).image Sum.inr)

@[simp] lemma inl_mem_bag (H : Host V M) (p : Route V (s+1)) (v : V) :
    Sum.inl v ∈ bag H p ↔ ∃ i : Fin s, p (innerPos i) = v := by simp [bag]

@[simp] lemma inr_mem_bag (H : Host V M) (p : Route V (s+1)) (m : M) :
    Sum.inr m ∈ bag H p ↔ ∃ i : Fin (s+1), m ∈ lab H p i := by simp [bag]

lemma compatible_bags {H : Host V M} {p q : Route V (s+1)} (hc : compatible H p q) :
    Disjoint (bag H p) (bag H q) := by
  apply disjoint_left.mpr; rintro (v|m) hp hq
  · obtain ⟨i,hi⟩ := (inl_mem_bag ..).mp hp; obtain ⟨j,hj⟩ := (inl_mem_bag ..).mp hq
    rcases hc.2.2.1 _ _ (hi.trans hj.symm) with h|h
    · have he := congrArg Fin.val h.1; simp [innerPos] at he
    · have he := congrArg Fin.val h.1; simp [innerPos] at he; omega
  · obtain ⟨i,hi⟩ := (inr_mem_bag ..).mp hp; obtain ⟨j,hj⟩ := (inr_mem_bag ..).mp hq
    exact disjoint_left.mp (hc.2.2.2 i j) hi hj

lemma bag_size [Fintype V] {H : Host V M} {b B : ℕ} (hb : Bounded H b B)
    {p : Route V (s+1)} (hp : adjRoute H p) : (bag H p).card ≤ s+(s+1)*b := by
  apply (card_union_le ..).trans; apply add_le_add
  · simpa only [card_univ, Fintype.card_fin] using
      (card_image_le (s := univ) (f := fun i : Fin s ↦ (Sum.inl (p (innerPos i)) : V ⊕ M)))
  · simpa only [card_univ, Fintype.card_fin] using card_biUnion_le_card_mul univ
      (fun i : Fin (s+1) ↦ (lab H p i).image (Sum.inr : M → V ⊕ M)) b
      (fun i _ ↦ card_image_le.trans (hb.1 _ _ (hp i)))

/-- Every blocker kills at most one packing member. Endpoints do not go in
`bag`, so they may themselves be reserved without obstructing the route. -/
lemma rich_avoids [Fintype V] (H : Host V M) {x y : V} (hh : 2 ≤ h)
    (hr : Rich H (s+1) h x y) (K : Finset (V ⊕ M)) (hK : K.card < h) :
    ∃ p ∈ routes H (s+1) x y, goodRoute H p ∧ Disjoint (bag H p) K := by
  obtain ⟨f,hm,hc⟩ := hr
  have hav : ∃ i, Disjoint (bag H (f i)) K := by
    by_contra hn; push Not at hn
    have hit (i : Fin h) := not_disjoint_iff.mp (hn i)
    choose a ha hK' using hit
    let g (i : Fin h) : K := ⟨a i, hK' i⟩
    have hg : Injective g := by
      intro i j he; by_contra hij
      have eq : a i = a j := congrArg Subtype.val he
      exact disjoint_left.mp (compatible_bags (hc hij)) (eq ▸ ha i) (ha j)
    have := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin, Fintype.card_coe] at this; omega
  obtain ⟨i,hi⟩ := hav
  let : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.mpr hh
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨f i, hm i, (hc hj.symm).1, hi⟩

/-- Finite greedy routing, independent of the particular definition of a
route. The reserve is fixed; each prior choice adds at most `L` blockers. -/
lemma greedy_bags {I A T : Type} [Fintype I] (a₀ : A) (bag : A → Finset T)
    (ok : I → A → Prop) (K : Finset T) (L : ℕ)
    (size : ∀ i a, ok i a → (bag a).card ≤ L)
    (supply : ∀ i (S : Finset T), S.card ≤ K.card + Fintype.card I * L →
      ∃ a, ok i a ∧ Disjoint (bag a) S) :
    ∃ f : I → A, (∀ i, ok i (f i) ∧ Disjoint (bag (f i)) K) ∧
      Pairwise (fun i j ↦ Disjoint (bag (f i)) (bag (f j))) := by
  suffices aux : ∀ J : Finset I, ∃ f : I → A,
      (∀ i ∈ J, ok i (f i) ∧ Disjoint (bag (f i)) K) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bag (f i)) (bag (f j)) by
    obtain ⟨f,hok,hc⟩ := aux univ
    exact ⟨f,fun i ↦ hok i (mem_univ _),fun i j hij ↦ hc i (mem_univ _) j (mem_univ _) hij⟩
  intro J; induction J using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ a₀, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨f,hm,hpw⟩ := ih
    let S := K ∪ J.biUnion (fun j ↦ bag (f j))
    have hs : S.card ≤ K.card + Fintype.card I * L := by
      apply (card_union_le ..).trans; apply Nat.add_le_add_left
      exact (card_biUnion_le_card_mul J _ L fun j hj ↦ size _ _ (hm j hj).1).trans
        (Nat.mul_le_mul_right L J.card_le_univ)
    obtain ⟨a,ha,hd⟩ := supply i S hs
    obtain ⟨hdK,hdJ⟩ := disjoint_union_right.mp hd
    have hprev := (disjoint_biUnion_right _ _ _).mp hdJ
    have ne {j : I} (hj : j ∈ J) : j ≠ i := fun he ↦ hi (he ▸ hj)
    refine ⟨update f i a, ?_, ?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro ha hdK
      · simpa [update_of_ne (ne hj)] using hm j hj
    · intro j hj l hl hjl; rcases mem_insert.mp hj with hej|hjJ
      · subst j; have hl' := (mem_insert.mp hl).resolve_left hjl.symm
        simpa [update_of_ne (ne hl')] using hprev l hl'
      · rcases mem_insert.mp hl with hel|hlJ
        · subst l; simpa [update_of_ne (ne hjJ)] using (hprev j hjJ).symm
        · simpa [update_of_ne (ne hjJ), update_of_ne (ne hlJ)] using hpw j hjJ l hlJ hjl

end
end E571Work.Dual.Large
