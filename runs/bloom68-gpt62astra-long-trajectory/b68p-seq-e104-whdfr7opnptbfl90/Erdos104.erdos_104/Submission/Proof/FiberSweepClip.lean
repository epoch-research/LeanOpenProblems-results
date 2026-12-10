import Mathlib

/-! Finite cuts on monotonicity windows. Endpoints of the retained compact
segments can avoid ANY preassigned finite set (e.g. other endpoints or all
true and projected collision levels). No charge for forbidden endpoints. -/
namespace Research104.FiberSweep
noncomputable section
open Finset
open scoped Classical

structure Clipped (a b : ℝ) (marks cuts forbid : Finset ℝ) where
  segments : Finset (ℝ×ℝ)
  bill : segments.card ≤ cuts.card+1
  inside : ∀ s ∈ segments, a<s.1 ∧ s.1<s.2 ∧ s.2<b ∧ s.1 ∉ forbid ∧ s.2 ∉ forbid
  clean : ∀ s ∈ segments, ∀ x ∈ cuts, x ∉ Set.Icc s.1 s.2
  apart : ∀ s ∈ segments, ∀ t ∈ segments, s ≠ t → s.2<t.1 ∨ t.2<s.1
  saved : ∀ x ∈ marks, x ∈ Set.Ioo a b → x ∉ cuts → ∃ s ∈ segments, x ∈ Set.Ioo s.1 s.2

private theorem one_clip (a b : ℝ) (lt : a<b) (M F : Finset ℝ) : ∃ s : ℝ×ℝ,
    (a<s.1 ∧ s.1<s.2 ∧ s.2<b ∧ s.1 ∉ F ∧ s.2 ∉ F) ∧ ∀ x ∈ M, x ∈ Set.Ioo a b → x ∈ Set.Ioo s.1 s.2 := by
  let c := (a+b)/2
  let A := insert c (M.filter fun x => x ∈ Set.Ioo a b)
  have hn : A.Nonempty := insert_nonempty ..
  have inwin (x : ℝ) (hx : x ∈ A) : x ∈ Set.Ioo a b := by
    rcases mem_insert.mp hx with rfl|h
    · dsimp [c]; constructor <;> linarith
    · exact (mem_filter.mp h).2
  obtain ⟨l,hl,hfl⟩ := (Set.Ioo_infinite (inwin _ (min'_mem A hn)).1).exists_notMem_finset F
  obtain ⟨r,hr,hfr⟩ := (Set.Ioo_infinite (inwin _ (max'_mem A hn)).2).exists_notMem_finset F
  refine ⟨(l,r),⟨hl.1,hl.2.trans_le ((min'_le A _ (max'_mem A hn)).trans hr.1.le),hr.2,hfl,hfr⟩,?_⟩
  intro x hx he; have H : x ∈ A := mem_insert_of_mem (mem_filter.mpr ⟨hx,he⟩)
  exact ⟨hl.2.trans_le (min'_le A _ H),(le_max' A _ H).trans_lt hr.1⟩

theorem clip_window (a b : ℝ) (hab : a<b) (M C F : Finset ℝ) : Nonempty (Clipped a b M C F) := by
  induction C using Finset.induction_on_max generalizing a b with
  | empty =>
    obtain ⟨s,hs,save⟩ := one_clip a b hab M F
    exact ⟨⟨{s},by simp,by simpa using hs,by simp,by simp,fun x hx h _ => ⟨s,by simp,save x hx h⟩⟩⟩
  | insert c C max ih =>
    have newc : c ∉ C := fun h => (max c h).false
    by_cases hc : c ∈ Set.Ioo a b
    · obtain ⟨A⟩ := ih a c hc.1; obtain ⟨s,hs,save⟩ := one_clip c b hc.2 M F
      refine ⟨⟨insert s A.segments,?_,?_,?_,?_,?_⟩⟩
      · rw [card_insert_of_notMem newc]; exact (card_insert_le ..).trans (Nat.add_le_add_right A.bill 1)
      · intro t ht; rcases mem_insert.mp ht with rfl|ht
        · exact ⟨hc.1.trans hs.1,hs.2⟩
        · obtain ⟨h1,h2,h3,h4,h5⟩ := A.inside t ht; exact ⟨h1,h2,h3.trans hc.2,h4,h5⟩
      · intro t ht x hx h; rcases mem_insert.mp ht with rfl|ht <;> rcases mem_insert.mp hx with rfl|hx
        · exact hs.1.not_ge h.1
        · exact ((max _ hx).trans hs.1).not_ge h.1
        · exact (A.inside _ ht).2.2.1.not_ge h.2
        · exact A.clean _ ht _ hx h
      · intro t ht u hu ne; rcases mem_insert.mp ht with et|mt <;> rcases mem_insert.mp hu with eu|mu
        · exact (ne (et.trans eu.symm)).elim
        · exact Or.inr (et ▸ (A.inside _ mu).2.2.1.trans hs.1)
        · exact Or.inl (eu ▸ (A.inside _ mt).2.2.1.trans hs.1)
        · exact A.apart _ mt _ mu ne
      · intro x hx hw hn; have ne := not_or.mp (mt mem_insert.mpr hn)
        rcases lt_or_gt_of_ne ne.1 with lt|lt
        · obtain ⟨t,ht,h⟩ := A.saved _ hx ⟨hw.1,lt⟩ ne.2; exact ⟨t,mem_insert_of_mem ht,h⟩
        · exact ⟨s,mem_insert_self ..,save x hx ⟨lt,hw.2⟩⟩
    · obtain ⟨A⟩ := ih a b hab; refine ⟨⟨A.segments,?_,A.inside,?_,A.apart,?_⟩⟩
      · rw [card_insert_of_notMem newc]; exact A.bill.trans (by omega)
      · intro t ht x hx h; rcases mem_insert.mp hx with rfl|hx
        · exact hc ⟨(A.inside _ ht).1.trans_le h.1,h.2.trans_lt (A.inside _ ht).2.2.1⟩
        · exact A.clean _ ht _ hx h
      · exact fun x hx hw hn => A.saved _ hx hw fun h => hn (mem_insert_of_mem h)

/-- A cut is bought once on the component. `base` embeds the disjoint union
of the actual window cut parameters into the complex base. -/
theorem clips_bill {J : Type*} [Fintype J] (X : J → Finset ℝ) (E : Finset ℂ)
    (base : (Σ j, X j) → ℂ) (inj : Function.Injective base) (sub : ∀ z, base z ∈ E)
    (seg : J → ℕ) (bounds : ∀ j, seg j ≤ (X j).card+1) : ∑ j, seg j ≤ E.card+Fintype.card J := by
  have h := Fintype.card_le_of_injective (fun z => (⟨base z,sub z⟩ : E)) (fun i j eq => inj (congrArg Subtype.val eq))
  simp only [Fintype.card_sigma,Fintype.card_coe] at h
  simpa [sum_add_distrib] using (sum_le_sum (s := univ) (fun j _ => bounds j)).trans (by simpa [sum_add_distrib] using Nat.add_le_add_right h (Fintype.card J))

end
end Research104.FiberSweep
