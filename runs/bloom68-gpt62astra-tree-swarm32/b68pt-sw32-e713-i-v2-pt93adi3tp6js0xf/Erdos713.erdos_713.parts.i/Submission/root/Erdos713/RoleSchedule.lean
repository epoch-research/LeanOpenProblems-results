import FormalConjecturesUtil

/-! # Choosing fresh role mates, preserving lightness at all unprocessed roles -/

namespace E713.RoleMate

open Finset

set_option maxHeartbeats 2000000 in
/-- `Wit i` describes an admissible local choice for the role `i`, including any
book re-routing. Each new label is fresh among old labels, and the new marks avoid
old marks. Only marks at the *future* roles must be light, which makes the choice
possible even if some of the marks at a role have high codegree at that role itself. -/
theorem schedule {I X : Type*} [Fintype I] [DecidableEq X] (Wit : I → Type*)
    (label : ∀ i, Wit i → X) (marks : ∀ i, Wit i → Finset X)
    (valid : ∀ i, Wit i → Prop) (light : I → X → Prop)
    (U₀ S₀ : Finset X) (p : ℕ)
    (hbase : ∀ i w, w ∈ S₀ → light i w)
    (hstep : ∀ (A : Finset I) (i : I), i ∉ A → ∀ (U S : Finset X),
      U.card ≤ U₀.card + A.card → S.card ≤ S₀.card + A.card*p →
      (∀ j ∉ A, ∀ w ∈ S, light j w) → ∃ y : Wit i,
        valid i y ∧ label i y ∉ U ∧ label i y ∉ S ∧ label i y ∉ marks i y ∧
        Disjoint (marks i y) U ∧ Disjoint (marks i y) S ∧ (marks i y).card ≤ p ∧
        ∀ j ∉ A, j ≠ i → ∀ w ∈ marks i y, light j w) :
    ∃ h : ∀ i, Wit i, (∀ i, valid i (h i)) ∧ Function.Injective (fun i ↦ label i (h i)) ∧
      (∀ i, label i (h i) ∉ U₀) ∧ (∀ i, Disjoint (marks i (h i)) S₀) ∧
      Pairwise (fun i j ↦ Disjoint (marks i (h i)) (marks j (h j))) ∧
      (∀ i, Disjoint (marks i (h i)) U₀) ∧ ∀ i j, label i (h i) ∉ marks j (h j) := by
  classical
  have hnonempty (i : I) : Nonempty (Wit i) := by
    obtain ⟨y,_⟩ := hstep ∅ i (by simp) U₀ S₀ (by simp) (by simp) (fun j _ w hw ↦ hbase j w hw)
    exact ⟨y⟩
  let upd (A : Finset I) (h : ∀ i, Wit i) := (U₀ ∪ A.image fun i ↦ label i (h i))
  let led (A : Finset I) (h : ∀ i, Wit i) := S₀ ∪ A.biUnion fun i ↦ marks i (h i)
  have go (A : Finset I) : ∃ h : ∀ i, Wit i, (∀ i ∈ A, valid i (h i)) ∧
      Set.InjOn (fun i ↦ label i (h i)) (A : Set I) ∧ (∀ i ∈ A, label i (h i) ∉ U₀) ∧
      (∀ i ∈ A, Disjoint (marks i (h i)) S₀) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (marks i (h i)) (marks j (h j))) ∧
      (∀ i ∈ A, Disjoint (marks i (h i)) U₀) ∧
      (∀ i ∈ A, ∀ j ∈ A, label i (h i) ∉ marks j (h j)) ∧
      (∀ i ∈ A,(marks i (h i)).card ≤ p) ∧
      (∀ j ∉ A, ∀ w ∈ led A h, light j w) := by
    induction A using Finset.induction with
    | empty => exact ⟨fun i ↦ (hnonempty i).some, by simpa [led] using hbase⟩
    | insert i A hi ih =>
      obtain ⟨h,hv,hinj,hf,hd,hpair,hcu,hls,hc,hl⟩ := ih
      have hU : (upd A h).card ≤ U₀.card + A.card :=
        (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
      have hS : (led A h).card ≤ S₀.card + A.card*p :=
        (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ hc) _)
      obtain ⟨y,hy,huy,hys,hself,hyu,hsy,hcy,hly⟩ := hstep A i hi (upd A h) (led A h) hU hS hl
      let h' := Function.update h i y
      have hnew : h' i = y := Function.update_self ..
      have hold (j) (hj : j ∈ A) : h' j = h j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      have hue0 : label i y ∉ U₀ := fun hx ↦ huy (mem_union_left _ hx)
      have hul (j) (hj : j ∈ A) : label j (h j) ≠ label i y := by
        intro heq; exact huy (mem_union_right _ (mem_image.mpr ⟨_,hj,heq⟩))
      have hsm (j) (hj : j ∈ A) : Disjoint (marks i y) (marks j (h j)) :=
        disjoint_of_subset_right (show marks j (h j) ⊆ led A h from
          fun w hw ↦ mem_union_right S₀ (mem_biUnion.mpr ⟨j,hj,hw⟩)) hsy
      refine ⟨h',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hh
        · rwa [hnew]
        · simpa [hold _ hh] using hv _ hh
      · intro z hz j hj he
        by_cases ez : z = i <;> by_cases ej : j = i
        · exact ez.trans ej.symm
        · subst z; have hh := (mem_insert.mp hj).resolve_left ej
          exact (hul j hh (by simpa only [hnew,hold j hh] using he.symm)).elim
        · subst j; have hh := (mem_insert.mp hz).resolve_left ez
          exact (hul z hh (by simpa only [hnew,hold z hh] using he)).elim
        · have h₁ := (mem_insert.mp hz).resolve_left ez
          have h₂ := (mem_insert.mp hj).resolve_left ej
          exact hinj h₁ h₂ (by simpa only [hold _ h₁,hold _ h₂] using he)
      · intro j hj; rcases mem_insert.mp hj with rfl|hh
        · rwa [hnew]
        · rw [hold _ hh]; exact hf _ hh
      · intro j hj; rcases mem_insert.mp hj with rfl|hh
        · rw [hnew]; exact disjoint_of_subset_right subset_union_left hsy
        · rw [hold _ hh]; exact hd _ hh
      · intro x hx z hz hn
        by_cases ex : x = i
        · subst x; have hh := (mem_insert.mp hz).resolve_left hn.symm
          rw [hnew,hold _ hh]; exact hsm _ hh
        by_cases ez : z = i
        · subst z; have hh := (mem_insert.mp hx).resolve_left hn
          rw [hnew,hold _ hh]; exact (hsm _ hh).symm
        have h₁ := (mem_insert.mp hx).resolve_left ex
        have h₂ := (mem_insert.mp hz).resolve_left ez
        rw [hold _ h₁,hold _ h₂]; exact hpair _ h₁ _ h₂ hn
      · intro j hj; rcases mem_insert.mp hj with rfl|hh
        · rw [hnew]; exact disjoint_of_subset_right subset_union_left hyu
        · rw [hold _ hh]; exact hcu _ hh
      · intro z hz j hj
        by_cases ez : z = i <;> by_cases ej : j = i
        · subst z; subst j; rwa [hnew]
        · subst z; have hh := (mem_insert.mp hj).resolve_left ej; rw [hnew,hold j hh]
          exact fun h ↦ hys (mem_union_right _ (mem_biUnion.mpr ⟨j,hh,h⟩))
        · subst j; have hh := (mem_insert.mp hz).resolve_left ez; rw [hnew,hold z hh]
          exact disjoint_right.mp hyu (mem_union_right _ (mem_image.mpr ⟨z,hh,rfl⟩))
        · have h₁ := (mem_insert.mp hz).resolve_left ez; have h₂ := (mem_insert.mp hj).resolve_left ej
          rw [hold _ h₁,hold _ h₂]; exact hls _ h₁ _ h₂
      · intro j hj; rcases mem_insert.mp hj with rfl|hh
        · rwa [hnew]
        · rw [hold _ hh]; exact hc _ hh
      · intro j hj w hw
        have hjA := notMem_mono (subset_insert _ _) hj
        have hji : j ≠ i := by rintro rfl; exact hj (mem_insert_self ..)
        rcases mem_union.mp hw with hb|hb
        · exact hbase _ _ hb
        obtain ⟨x,hx,hwx⟩ := mem_biUnion.mp hb
        rcases mem_insert.mp hx with rfl|hx'
        · rw [hnew] at hwx
          exact hly _ hjA hji _ hwx
        · rw [hold _ hx'] at hwx
          exact hl _ hjA _ (mem_union_right _ (mem_biUnion.mpr ⟨_,hx',hwx⟩))
  obtain ⟨h,hv,hinj,hf,hd,hp,hcu,hls,_,_⟩ := go univ
  exact ⟨h,fun i ↦ hv i (mem_univ _),fun {i j} ↦ hinj (mem_univ _) (mem_univ _),
    fun i ↦ hf i (mem_univ _),fun i ↦ hd i (mem_univ _),fun {i j} ↦ hp i (mem_univ _) j (mem_univ _),
    fun i ↦ hcu i (mem_univ _),fun i j ↦ hls i (mem_univ _) j (mem_univ _)⟩

end E713.RoleMate
