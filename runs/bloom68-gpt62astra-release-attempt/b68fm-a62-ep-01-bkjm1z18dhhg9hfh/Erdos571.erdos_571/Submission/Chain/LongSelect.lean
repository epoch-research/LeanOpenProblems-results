import Submission.Chain.LongPath

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite selection tools: avoiding used sets, charging hits at a specified slot,
 and simultaneous peeling of several systems of fibers. -/
namespace SC.Long
open Finset TreeCount
open scoped Classical
noncomputable section

theorem union_bound {α β : Type*} [DecidableEq β] (S : Finset α) (F : α → Finset β) {c : ℕ}
    (h : ∀ i∈S, (F i).card≤c) : (S.biUnion F).card ≤ S.card*c :=
  card_biUnion_le.trans (by simpa using sum_le_sum h)

theorem choose_apart {ι α : Type*} [Fintype ι] [Inhabited α] (U : α → Finset ℕ)
    (Good : ι → α → Prop) {c : ℕ}
    (pick : ∀ i (Q : Finset ℕ), Q.card ≤ Fintype.card ι*c →
      ∃ v, Good i v ∧ (U v).card ≤ c ∧ Disjoint (U v) Q) :
    ∃ f : ι → α, (∀ i, Good i (f i)) ∧ ∀ i j, i≠j → Disjoint (U (f i)) (U (f j)) := by
  classical
  have aux (I : Finset ι) : ∃ f : ι → α, (∀ i∈I, Good i (f i) ∧ (U (f i)).card ≤ c) ∧
      ∀ i∈I, ∀ j∈I, i≠j → Disjoint (U (f i)) (U (f j)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ default,by simp,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨f,hf,hd⟩ := ih
      let Q := I.biUnion (U ∘ f)
      obtain ⟨v,hv,hc,hq⟩ := pick i Q ((union_bound I _ (fun j hj ↦ (hf j hj).2)).trans
        (Nat.mul_le_mul_right c (card_le_univ I)))
      have hvd (j) (hj : j∈I) : Disjoint (U v) (U (f j)) := hq.mono_right (subset_biUnion_of_mem (U ∘ f) hj)
      have eval (j) (hj : j∈I) := Function.update_of_ne (show j≠i from fun e ↦ hi (e ▸ hj)) v f
      refine ⟨Function.update f i v,?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · simpa using And.intro hv hc
        · simpa only [eval j hj] using hf j hj
      · intro a ha b hb hn
        by_cases e : a=i
        · subst a; have hb' := (mem_insert.mp hb).resolve_left hn.symm
          simpa only [Function.update_self,eval b hb'] using hvd b hb'
        have ha' := (mem_insert.mp ha).resolve_left e
        by_cases eb : b=i
        · subst b; simpa only [Function.update_self,eval a ha'] using (hvd a ha').symm
        have hb' := (mem_insert.mp hb).resolve_left eb
        simpa only [eval a ha',eval b hb'] using hd a ha' b hb' hn
  obtain ⟨f,hf,hd⟩ := aux univ
  exact ⟨f,fun i ↦ (hf i (mem_univ _)).1,fun i j ↦ hd i (mem_univ _) j (mem_univ _)⟩

def inside (t : ℕ) (f : Lab) := (Ioo 0 t).image f

theorem inside_card (t : ℕ) (f : Lab) : (inside t f).card ≤ t+1 := card_image_le.trans (by simp; omega)

theorem hit_bound {S : Finset Lab} {I Q : Finset ℕ} {c : ℕ}
    (h : ∀ a∈I, ∀ x∈Q, (fiber S (fun f ↦ f a) x).card ≤ c) :
    (S.filter fun f ↦ ∃ a ∈ I, f a ∈ Q).card ≤ I.card*(Q.card*c) := by
  apply (card_le_card (t:=I.biUnion (fun a ↦ Q.biUnion (fiber S (fun f ↦ f a)))) ?_).trans
    (union_bound I _ fun a ha ↦ union_bound Q _ (h a ha))
  intro f hf; obtain ⟨hf,a,ha,hx⟩ := mem_filter.mp hf
  exact mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨hf,rfl⟩⟩⟩

theorem miss_of_large {S : Finset Lab} {I Q : Finset ℕ} {c : ℕ}
    (h : ∀ a∈I, ∀ x∈Q, (fiber S (fun f ↦ f a) x).card ≤ c)
    (hs : I.card*(Q.card*c) < S.card) : ∃ f ∈ S, ∀ a∈I, f a ∉ Q := by
  by_contra! bad
  have eq : (S.filter fun f ↦ ∃ a∈I, f a∈Q) = S := filter_eq_self.mpr bad
  have hb := hit_bound h; rw [eq] at hb; omega

/-- Maximize surviving mass plus a fixed credit for each *absent* key. A
positive fiber costs at least its credit, in all the key systems at once. -/
theorem peel_keys {ι α : Type*} [Fintype ι] (β : ι → Type*) [∀ i, DecidableEq (β i)]
    (S : Finset α) (key : (i : ι) → α → β i) (w : ι → ℕ) :
    ∃ T ⊆ S, S.card ≤ T.card + ∑ i, w i*(S.image (key i)).card ∧
      ∀ f∈T, ∀ i, w i ≤ (fiber T (key i) (key i f)).card := by
  classical
  let credit (T : Finset α) (i : ι) := w i*((S.image (key i)).card - (T.image (key i)).card)
  let score (T : Finset α) := T.card + ∑ i, credit T i
  obtain ⟨T,hT,hmax⟩ := exists_max_image S.powerset score ⟨S,mem_powerset_self _⟩
  have sub := mem_powerset.mp hT
  refine ⟨T,sub,?_,?_⟩
  · have h := hmax S (mem_powerset_self _); simp only [score,credit,Nat.sub_self,mul_zero,sum_const_zero,add_zero] at h
    exact h.trans (Nat.add_le_add_left (sum_le_sum fun _ _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)
  · intro f hf i
    let U := T.filter fun g ↦ key i g ≠ key i f
    have hu : U ⊆ T := filter_subset ..
    have hscore := hmax U (mem_powerset.mpr (hu.trans sub))
    have cu : U.card + (fiber T (key i) (key i f)).card = T.card := by
      rw [add_comm]; exact card_filter_add_card_filter_not ..
    have noninc (a) := card_le_card (image_subset_image (f:=key a) hu)
    have nondec (a) : credit T a ≤ credit U a := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (noninc _) _)
    have hdrop : (U.image (key i)).card < (T.image (key i)).card := by
      apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨image_subset_image hu,?_⟩)
      intro eq; have hm := mem_image_of_mem (key i) hf
      rw [← eq] at hm; obtain ⟨g,hg,eg⟩ := mem_image.mp hm; exact (mem_filter.mp hg).2 eg
    have cT := card_le_card (image_subset_image (f:=key i) sub)
    have hinc : credit T i + w i ≤ credit U i := by
      dsimp only [credit]; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hsum : (∑ a, credit T a) + w i ≤ ∑ a, credit U a := by
      rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (credit U) (mem_univ i),add_assoc]
      exact Nat.add_le_add (sum_le_sum fun a _ ↦ nondec a) hinc
    change U.card + _ ≤ T.card + _ at hscore; omega

end
end SC.Long
