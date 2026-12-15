import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
## Assigning distinct representatives to many requests

Rows are requests, columns are resources, with a finite set of available
labels for each column. A row needs one label in each of its columns, all
distinct; distinct requests cannot use the same label in the same column.
We trim excess requests and then solve this allocation problem greedily.
-/

namespace EG
open Finset
variable {α β γ : Type*}

lemma representatives [Nonempty γ] (I : Finset β) (S : β → Finset γ)
    (h : ∀ e ∈ I, I.card ≤ (S e).card) :
    ∃ f : β → γ, (∀ e ∈ I, f e ∈ S e) ∧ Set.InjOn f (↑I : Set β) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary γ, by simp⟩
  | @insert b I hb ih =>
    have sub := subset_insert b I
    obtain ⟨f,hf,hi⟩ := ih (fun e he => (card_le_card sub).trans (h e (sub he)))
    have ht : (I.image f).card < (S b).card :=
      lt_of_lt_of_le (by rw [card_insert_of_notMem hb]; exact Nat.lt_succ_of_le card_image_le)
        (h b (mem_insert_self ..))
    obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card ht
    have neq : ∀ a ∈ I, a ≠ b := fun a ha e => hb (e ▸ ha)
    refine ⟨Function.update f b z,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · simpa
      · rw [Function.update_of_ne (neq a ha)]; exact hf a ha
    · rw [coe_insert,Set.injOn_insert (show b ∉ (I : Set β) from hb)]
      constructor
      · intro x hx y hy eq
        rw [Function.update_of_ne (neq _ hx),Function.update_of_ne (neq _ hy)] at eq
        exact hi hx hy eq
      · rintro ⟨a,ha,eq⟩
        rw [Function.update_of_ne (neq _ ha),Function.update_self] at eq
        exact hn (mem_image.mpr ⟨a,ha,eq⟩)

variable [DecidableEq β]

def col (I : Finset α) (C : α → Finset β) (e : β) := I.filter (fun i => e ∈ C i)

variable {C : α → Finset β} {I J : Finset α} {P : Finset β} {k m : ℕ}

@[simp] lemma mem_col {i : α} {e : β} : i ∈ col I C e ↔ i ∈ I ∧ e ∈ C i := mem_filter
lemma col_sub (C : α → Finset β) (e : β) (h : I ⊆ J) : col I C e ⊆ col J C e :=
  fun _ hi => mem_col.mpr ⟨h (mem_col.mp hi).1,(mem_col.mp hi).2⟩
lemma sum_cols (h : ∀ i ∈ I, C i ⊆ P) : ∑ e ∈ P, (col I C e).card = ∑ i ∈ I, (C i).card := by
  simp only [col,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [← card_filter, filter_mem_eq_of_subset (h i hi)]

/-- Remove at most `k+m` requests per column to leave slack of `k` in
every nonempty column. -/
lemma trim (S : β → Finset γ) (h : ∀ i ∈ I, C i ⊆ P)
    (hs : ∀ e ∈ P, (col I C e).card ≤ (S e).card + m) (k : ℕ) :
    ∃ R ⊆ I, I.card ≤ R.card + P.card * (k + m) ∧
      ∀ e, (col R C e).card ≤ (S e).card - k := by
  classical
  let n (e : β) := (col I C e).card - ((S e).card - k)
  have a (e : β) : ∃ T ⊆ col I C e, T.card = n e := exists_subset_card_eq (Nat.sub_le _ _)
  choose Z sub size using a
  let B := P.biUnion Z
  have hb : B.card ≤ P.card * (k+m) := by
    apply card_biUnion_le_card_mul
    intro e he
    rw [size]; unfold n; have := hs e he; omega
  refine ⟨I \ B, sdiff_subset, ?_, ?_⟩
  · have := card_sdiff_add_card_inter I B
    have := card_le_card (inter_subset_right : I ∩ B ⊆ B)
    omega
  · intro e
    by_cases he : e ∈ P
    · have s : col (I \ B) C e ⊆ col I C e \ Z e := by
        intro i h'
        obtain ⟨m,u⟩ := mem_col.mp h'
        exact mem_sdiff.mpr ⟨mem_col.mpr ⟨(mem_sdiff.mp m).1,u⟩,fun v =>
          (mem_sdiff.mp m).2 (mem_biUnion.mpr ⟨e,he,v⟩)⟩
      apply (card_le_card s).trans
      rw [card_sdiff_of_subset (sub _),size]; unfold n; omega
    · have ne : col (I \ B) C e = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨m,u⟩ := mem_col.mp hi
        exact he (h i (mem_sdiff.mp m).1 u)
      rw [ne,card_empty]; omega

/-- Choose representatives row by row, never reusing a label within a row
or a column. -/
lemma allocate [Nonempty γ] (S : β → Finset γ) (h : ∀ i ∈ I, (C i).card ≤ k)
    (slack : ∀ e, (col I C e).card ≤ (S e).card - k) :
    ∃ f : α → β → γ, (∀ i ∈ I, ∀ e ∈ C i, f i e ∈ S e) ∧
      (∀ i ∈ I, Set.InjOn (f i) (C i)) ∧ (∀ e, Set.InjOn (fun i => f i e) (col I C e)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Classical.arbitrary γ,by simp [col]⟩
  | @insert b I hb ih =>
    have sub := subset_insert b I
    obtain ⟨f,good,row,colIn⟩ := ih (fun i hi => h i (sub hi))
      (fun e => (card_le_card (col_sub C e sub)).trans (slack e))
    let used (e : β) := (col I C e).image (fun i => f i e)
    have cap : ∀ e ∈ C b, (C b).card ≤ (S e \ used e).card := by
      intro e he
      have s : (used e).card ≤ (col (insert b I) C e).card :=
        card_image_le.trans (card_le_card (col_sub C e sub))
      have p := card_pos.mpr (show (col (insert b I) C e).Nonempty from
        ⟨b,mem_col.mpr ⟨mem_insert_self ..,he⟩⟩)
      have := h b (mem_insert_self ..)
      have := slack e
      have := card_sdiff_add_card_inter (S e) (used e)
      have := card_le_card (inter_subset_right : S e ∩ used e ⊆ used e)
      omega
    obtain ⟨g,hg,inj⟩ := representatives _ (fun e => S e \ used e) cap
    have neq : ∀ a ∈ I, a ≠ b := fun a ha e => hb (e ▸ ha)
    have no : ∀ e ∈ C b, ∀ i ∈ col I C e, f i e ≠ g e := by
      intro e he i hi eq
      exact (mem_sdiff.mp (hg e he)).2 (mem_image.mpr ⟨i,hi,eq⟩)
    refine ⟨Function.update f b g,?_,?_,?_⟩
    · intro i hi e he
      rcases mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]; exact (mem_sdiff.mp (hg e he)).1
      · rw [Function.update_of_ne (neq _ hi)]; exact good i hi e he
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]; exact inj
      · rw [Function.update_of_ne (neq _ hi)]; exact row i hi
    · intro e i hi j hj eq
      change Function.update f b g i e = Function.update f b g j e at eq
      obtain ⟨hi,ie⟩ := mem_col.mp hi
      obtain ⟨hj,je⟩ := mem_col.mp hj
      rcases mem_insert.mp hi with eqi|hi' <;> rcases mem_insert.mp hj with eqj|hj'
      · exact eqi.trans eqj.symm
      · subst i; rw [Function.update_self,Function.update_of_ne (neq _ hj')] at eq
        exact (no e ie _ (mem_col.mpr ⟨hj',je⟩) eq.symm).elim
      · subst j; rw [Function.update_self,Function.update_of_ne (neq _ hi')] at eq
        exact (no e je _ (mem_col.mpr ⟨hi',ie⟩) eq).elim
      · rw [Function.update_of_ne (neq _ hi'),Function.update_of_ne (neq _ hj')] at eq
        exact colIn e (mem_col.mpr ⟨hi',ie⟩) (mem_col.mpr ⟨hj',je⟩) eq
end EG
