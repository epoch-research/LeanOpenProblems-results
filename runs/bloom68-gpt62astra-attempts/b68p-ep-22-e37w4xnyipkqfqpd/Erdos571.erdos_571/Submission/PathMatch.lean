import Submission.PathPrune
/-! After fixing both hubs, greedily select a simple, simultaneously liftable
set of branch pairs. Branch vertices may be reused. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W α : Type} {m : ℕ}

lemma select_private (s : Finset α) (R : α → α → Prop) (hsym : Symmetric R) (href : Reflexive R) (C : ℕ)
    (hc : ∀ p ∈ s, (above R s p).card ≤ C) : ∃ T ⊆ s, s.card ≤ C*T.card ∧
      ∀ p ∈ T, ∀ q ∈ T, R p q → p = q := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨p,hp⟩ := hs
      let B := above R s p
      let U := s \ B
      have hpB : p ∈ B := mem_above.mpr ⟨hp,href p⟩
      have hb : B ⊆ s := fun _ hz => (mem_above.mp hz).1
      have hcard : U.card+B.card=s.card := card_sdiff_add_card_eq_card hb
      obtain ⟨T,hT,hSize,hI⟩ := ih _ (show U.card < n by have := card_pos.mpr (show B.Nonempty from ⟨p,hpB⟩); omega) U (fun q hq =>
        (card_le_card (fun _ hz => mem_above.mpr ⟨(mem_sdiff.mp (mem_above.mp hz).1).1,(mem_above.mp hz).2⟩)).trans (hc q (mem_sdiff.mp hq).1)) rfl
      have hnot (q) (hq : q ∈ T) : ¬R p q := fun hh => (mem_sdiff.mp (hT hq)).2 (mem_above.mpr ⟨(mem_sdiff.mp (hT hq)).1,hh⟩)
      refine ⟨insert p T,insert_subset hp (hT.trans sdiff_subset),?_,?_⟩
      · rw [card_insert_of_notMem (fun hh => hnot p hh (href p)),Nat.mul_succ]; have := hc p hp; change B.card ≤ C at this; omega
      · intro a ha b hb hr; rcases mem_insert.mp ha with rfl|hA <;> rcases mem_insert.mp hb with rfl|hB
        · rfl
        · exact (hnot b hB hr).elim
        · exact (hnot a hA (hsym hr)).elim
        · exact hI a hA b hB hr
    · exact ⟨∅,by simp,by simp [← hn,not_nonempty_iff_eq_empty.mp hs]⟩

abbrev Full (W : Type) (m : ℕ) := Seq W (m+3)
def left (p : Full W m) := get p 1
def right (p : Full W m) := get p (m+2)
def branches (p : Full W m) := (left p,right p)
def inside (p : Full W m) (i : Fin m) := get p (i.val+2)

def privateC (m A : ℕ) := A+m*(A*A)

lemma match_paths (G : SimpleGraph W) (χ : W → Fin (m+4)) (P : Finset (Full W m))
    (hP : Layered G χ P) {B : Finset (Full W m)} (hB : B ⊆ P) {z z' : W}
    (hH : ∀ p ∈ B, endpoints p = (z,z')) (A : ℕ) (hc : Capped P (m+1) A) :
    ∃ T : Finset (Full W m), T ⊆ B ∧ B.card ≤ privateC m A*T.card ∧ (T : Set (Full W m)).InjOn (branches (m := m)) ∧
      Injective (fun u : T × Fin m => inside u.1.val u.2) := by
  classical
  let R (p q : Full W m) := branches p = branches q ∨ ∃ i : Fin m, inside p i = inside q i
  have hR : Symmetric R := by intro p q h; rcases h with h|⟨i,h⟩; exact Or.inl h.symm; exact Or.inr ⟨i,h.symm⟩
  have hpair (p : Full W m) : (fiber B branches (branches p)).card ≤ A := by
    apply le_trans _ (hc 1 (m+1) (by omega) le_rfl (branches p))
    apply card_le_card_of_injOn (cut 1 (m+1))
    · intro q hq; obtain ⟨hb,he⟩ := mem_fiber.mp hq
      apply mem_fiber.mpr; exact ⟨trace_mem (hB hb) _ _,by simpa [endpoints,branches,left,right,show 1+(m+1)=m+2 by omega] using he⟩
    · intro q hq u hu he; have h1 := hH _ (mem_fiber.mp hq).1; have h2 := hH _ (mem_fiber.mp hu).1
      apply ext_get; intro i hi
      by_cases h0 : i = 0
      · subst i; exact congrArg Prod.fst (h1.trans h2.symm)
      by_cases hlast : i = m+3
      · subst i; exact congrArg Prod.snd (h1.trans h2.symm)
      · simpa only [cut_get _ _ (show i-1 ≤ m+1 by omega),show 1+(i-1)=i by omega] using congrArg (get · (i-1)) he
  have hmid (p : Full W m) (i : Fin m) : (fiber B (inside · i) (inside p i)).card ≤ A*A := by
    apply split_bound (P := P) (a := 0) (x := z) (y := z') (v := inside p i) (j := m+3) (i := i.val+2) _ (by omega) (hc _ _ (by omega) (by omega)) (hc _ _ (by omega) (by omega))
    · intro q hq; exact ⟨hH _ (mem_fiber.mp hq).1,(mem_fiber.mp hq).2⟩
    · intro q hq; simpa using trace_mem (hB (mem_fiber.mp hq).1) 0 (m+3)
  obtain ⟨T,hT,hSize,hI⟩ := select_private B R hR (fun _ => Or.inl rfl) (privateC m A) (by
    intro p hp; let T₁ := fiber B branches (branches p); let T₂ (i : Fin m) := fiber B (inside · i) (inside p i)
    calc (above R B p).card ≤ (T₁ ∪ univ.biUnion T₂).card := by
           apply card_le_card; intro q hq; obtain ⟨hb,he|⟨i,he⟩⟩ := mem_above.mp hq
           · exact mem_union_left _ (mem_fiber.mpr ⟨hb,he.symm⟩)
           · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_fiber.mpr ⟨hb,he.symm⟩⟩)
         _ ≤ T₁.card + ∑ i, (T₂ i).card := (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
         _ ≤ _ := Nat.add_le_add (hpair p) (by simpa [T₂] using sum_le_sum (fun i (_ : i ∈ univ) => hmid p i)))
  refine ⟨T,hT,hSize,fun p hp q hq he => hI _ hp _ hq (Or.inl he),?_⟩
  rintro ⟨⟨p,hp⟩,i⟩ ⟨⟨q,hq⟩,j⟩ he; change inside p i = inside q j at he
  have hh := congrArg (fun w => (χ w).val) he
  change (χ (get p (i.val+2))).val = (χ (get q (j.val+2))).val at hh
  rw [hP.get_color (hB (hT hp)) (by omega),hP.get_color (hB (hT hq)) (by omega)] at hh
  have hij : i = j := Fin.ext (by omega); subst j
  have := hI p hp q hq (Or.inr ⟨i,he⟩); subst q; rfl
end
end E571.Route
