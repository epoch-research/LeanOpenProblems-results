import Submission.Common

/-! Finite counting tools used in the path estimates. -/
namespace Erdos571.Work.WebCount
open Finset Classical
noncomputable section
variable {α β : Type*}

def fib (S : Finset α) (f : α → β) (b : β) := S.filter fun a => f a = b

@[simp] theorem mem_fib {S : Finset α} {f : α → β} {b : β} {a : α} :
    a ∈ fib S f b ↔ a ∈ S ∧ f a = b := by simp [fib]

theorem fib_mono {S T : Finset α} (h : S ⊆ T) (f : α → β) (b : β) :
    fib S f b ⊆ fib T f b := fun _ hp => mem_fib.mpr ⟨h (mem_fib.mp hp).1,(mem_fib.mp hp).2⟩

theorem count_le (S : Finset α) (T : Finset β) (f : α → β) {N : ℕ}
    (hm : ∀ a ∈ S, f a ∈ T) (hf : ∀ b ∈ T, (fib S f b).card ≤ N) :
    S.card ≤ T.card * N := by
  calc S.card = ∑ b ∈ T, (fib S f b).card := card_eq_sum_card_fiberwise hm
       _ ≤ ∑ _ ∈ T, N := sum_le_sum hf
       _ = _ := by simp

theorem count_ge (S : Finset α) (T : Finset β) (f : α → β) {N : ℕ}
    (hf : ∀ b ∈ T, N ≤ (fib S f b).card) : T.card * N ≤ S.card := by
  calc T.card * N = ∑ _ ∈ T, N := by simp
       _ ≤ ∑ b ∈ T, (fib S f b).card := sum_le_sum hf
       _ = (S.filter (fun a => f a ∈ T)).card := sum_card_fiberwise_eq_card_filter ..
       _ ≤ _ := card_filter_le ..

theorem largest (S : Finset α) (T : Finset β) (f : α → β) (ht : T.Nonempty)
    (hm : ∀ a ∈ S, f a ∈ T) : ∃ b ∈ T, S.card ≤ T.card * (fib S f b).card := by
  obtain ⟨b,hb,h⟩ := T.exists_max_image (fun b => (fib S f b).card) ht
  exact ⟨b,hb,count_le S T f hm h⟩

theorem cover_bound (S : Finset α) (T : Finset β) (A : β → Finset α) {N : ℕ}
    (h : ∀ x ∈ S, ∃ b ∈ T, x ∈ A b) (hn : ∀ b ∈ T, (A b).card ≤ N) :
    S.card ≤ T.card * N := by
  calc S.card ≤ (T.biUnion A).card := card_le_card fun x hx => mem_biUnion.mpr (h x hx)
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _ ∈ T, N := sum_le_sum hn
       _ = _ := by simp

/-- Retain a common neighbor by averaging the incidence counts. -/
theorem popular (S : Finset α) (V : Finset β) (R : α → β → Prop) {T : ℕ}
    (hv : V.Nonempty) (h : ∀ a ∈ S, V.card ≤ T * (V.filter (R a)).card) :
    ∃ b ∈ V, S.card ≤ T * (S.filter fun a => R a b).card := by
  obtain ⟨b,hb,hmax⟩ := V.exists_max_image (fun b => (S.filter fun a => R a b).card) hv
  refine ⟨b,hb,Nat.le_of_mul_le_mul_right (c := V.card) ?_ (card_pos.mpr hv)⟩
  calc S.card * V.card = ∑ _ ∈ S, V.card := by simp
       _ ≤ ∑ a ∈ S, T * (V.filter (R a)).card := sum_le_sum h
       _ = T * ∑ b ∈ V, (S.filter fun a => R a b).card := by
         rw [← mul_sum]; congr 1; simp_rw [card_filter]; rw [sum_comm]
       _ ≤ T * ∑ _ ∈ V, (S.filter fun a => R a b).card := Nat.mul_le_mul_left _ (sum_le_sum hmax)
       _ = _ := by simp; ring

/-- Greedy packing for a symmetric or directed deletion rule: only a bound on the
number deleted at a step is needed. -/
theorem pack (S : Finset α) (R : α → α → Prop) {B : ℕ} (hr : ∀ a ∈ S, R a a)
    (h : ∀ a ∈ S, (S.filter (R a)).card ≤ B) :
    ∃ P ⊆ S, S.card ≤ B * P.card ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ (R a b ∧ R b a) := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨∅,Subset.rfl,by simp,by simp⟩
  let D := S.filter (R a)
  let T := S \ D
  have haD : a ∈ D := mem_filter.mpr ⟨ha,hr a ha⟩
  have hsub : T ⊆ S := sdiff_subset
  have haT : a ∉ T := fun ht => (mem_sdiff.mp ht).2 haD
  obtain ⟨P,hP,hcard,hR⟩ := ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => haT (he ▸ ha)⟩)
    (fun x hx => hr x (hsub hx)) (fun x hx => (card_le_card (filter_subset_filter _ hsub)).trans (h x (hsub hx)))
  have haP : a ∉ P := fun hp => haT (hP hp)
  refine ⟨insert a P,insert_subset ha (hP.trans hsub),?_,?_⟩
  · rw [card_insert_of_notMem haP, Nat.mul_succ]
    exact (card_le_card_sdiff_add_card (s := S) (t := D)).trans (Nat.add_le_add hcard (h a ha))
  · have hnot : ∀ x ∈ P, ¬ R a x := by
      intro x hx hrx
      exact (mem_sdiff.mp (hP hx)).2 (mem_filter.mpr ⟨hsub (hP hx),hrx⟩)
    intro x hx y hy hxy hab
    rcases mem_insert.mp hx with ex | hx' <;> rcases mem_insert.mp hy with ey | hy'
    · exact hxy (ex.trans ey.symm)
    · exact hnot _ hy' (ex ▸ hab.1)
    · exact hnot _ hx' (ey ▸ hab.2)
    · exact hR _ hx' _ hy' hxy hab

end
end Erdos571.Work.WebCount
