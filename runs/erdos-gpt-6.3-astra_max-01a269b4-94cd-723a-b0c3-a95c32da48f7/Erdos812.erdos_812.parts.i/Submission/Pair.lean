import Submission.Upper

/-!
# Pair colourings and the diagonal Ramsey threshold

For constructions it is convenient to use a symmetric map on pairs of vertices.
The diagonal of such a map has no effect on clique sizes.
-/

open Combinatorics Finset

namespace Erdos812

local notation "R" => hypergraphRamsey 2

variable {α β : Type} {k m : ℕ} {g : α → α → Bool} {b : Bool} {A B : Finset α}

def Clan (g : α → α → Bool) (b : Bool) (S : Finset α) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x y = b

def Capped (g : α → α → Bool) (k : ℕ) := ∀ b S, Clan g b S → S.card ≤ k

def Reversible (g : α → α → Bool) := ∀ x y, g x y = g y x

theorem Clan.subset (h : Clan g b A) (hs : B ⊆ A) : Clan g b B :=
  fun x hx y hy hn => h x (hs hx) y (hs hy) hn

theorem Clan.union [DecidableEq α] (h : Clan g b A) (hs : Reversible g) (hB : Clan g b B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, g x y = b) : Clan g b (A ∪ B) := by
  intro x hx y hy hn
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact h x hx y hy hn
  · exact hAB x hx y hy
  · rw [hs]; exact hAB y hy x hx
  · exact hB x hx y hy hn

theorem Clan.insert [DecidableEq α] (h : Clan g b A) (hs : Reversible g) {x : α}
    (hx : ∀ y ∈ A, g y x = b) : Clan g b (insert x A) := by
  have hsing : Clan g b {x} := by simp [Clan]
  simpa using h.union hs hsing (by simpa)

theorem Clan.image [DecidableEq β] {g' : β → β → Bool} (h : Clan g b A)
    (i : α → β) (hi : ∀ x y, g' (i x) (i y) = g x y) : Clan g' b (A.image i) := by
  intro x hx y hy hxy
  obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
  obtain ⟨y, hyy, rfl⟩ := mem_image.mp hy
  rw [hi]
  exact h x hxx y hyy fun he => hxy (congrArg i he)

theorem Clan.preimage [DecidableEq α] [Fintype β] (h : Clan g b A)
    (i : β → α) (hi : Function.Injective i) :
    Clan (fun x y => g (i x) (i y)) b {x | i x ∈ A} := by
  exact fun x hx y hy hn => h _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (hi.ne hn)

theorem exists_coloring_of_lt (h : m < R (k+1)) :
    ∃ g : Fin m → Fin m → Bool, Reversible g ∧ Capped g k := by
  obtain ⟨c,hc⟩ := not_forces_iff.mp (not_forces_of_lt_R h)
  exact ⟨fun x y => c {x,y}, fun x y => congrArg c (pair_comm x y), hc⟩

theorem Capped.lt_R [Fintype α] (h : Capped g k) (hs : Reversible g) :
    Fintype.card α < R (k+1) := by
  classical
  let i := (Fintype.equivFin α).symm
  let c (S : Finset (Fin (Fintype.card α))) :=
    decide (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ g (i x) (i y) = true)
  have hpair (x y : Fin (Fintype.card α)) (hne : x ≠ y) : c {x,y} = g (i x) (i y) := by
    simp [c, hne, Ne.symm hne, hs (i y) (i x)]
  refine lt_R_of_not_forces (not_forces_iff.mpr ⟨c, fun b S hb => ?_⟩)
  rw [← card_image_of_injective S i.injective]
  apply h
  intro x hx y hy hxy
  obtain ⟨x, hxx, rfl⟩ := mem_image.mp hx
  obtain ⟨y, hyy, rfl⟩ := mem_image.mp hy
  have hne : x ≠ y := fun he => hxy (congrArg i he)
  rw [← hpair x y hne]
  exact hb x hxx y hyy hne

private def apex (g : α → α → Bool) (b : Bool) : Option α → Option α → Bool
  | some x, some y => g x y
  | _, _ => b

/-- A maximum-order colouring attains its clique bound in each colour. -/
theorem Capped.top [Fintype α] (h : Capped g k) (hs : Reversible g)
    (hn : R (k+1) ≤ Fintype.card α + 1) (hk : 0 < k) (b : Bool) :
    ∃ S, S.card = k ∧ Clan g b S := by
  classical
  by_contra! hno
  have hr : Reversible (apex g b) := by
    rintro (_ | x) (_ | y) <;> simp [apex]
    exact hs x y
  suffices he : Capped (apex g b) k by
    have := he.lt_R hr
    rw [Fintype.card_option] at this
    exact this.not_ge hn
  intro c S hc
  let T : Finset α := {x | some x ∈ S}
  have ht : Clan g c T := hc.preimage some (Option.some_injective α)
  have htk := h c T ht
  have hsub : S ⊆ insert none (T.image some) := by
    rintro (_ | x) hx
    · simp
    · simp [T, hx]
  have htc := card_image_of_injective T (Option.some_injective α)
  by_cases hnS : none ∈ S
  · have hlt : T.card < k := by
      by_contra! hh
      obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_le hh)
      have hbc : b = c := hc none hnS (some x) (mem_filter.mp hx).2 (by simp)
      subst c
      exact hno T (by omega) ht
    have := (card_le_card hsub).trans (card_insert_le _ _)
    omega
  · have hsub' : S ⊆ T.image some := fun _ hh => (mem_insert.mp (hsub hh)).resolve_left
      fun he => hnS (he ▸ hh)
    exact (card_le_card hsub').trans (htc.le.trans htk)

/-- Two disjoint labelled monochromatic sets, one in each colour. -/
structure Marks (g : α → α → Bool) (h : ℕ) where
  point : Bool → Fin h → α
  inj : ∀ b, Function.Injective (point b)
  disj : ∀ b i j, point b i ≠ point (!b) j
  mono : ∀ b i j, i ≠ j → g (point b i) (point b j) = b

theorem Capped.marks [Fintype α] (cap : Capped g k) (hs : Reversible g)
    (hn : R (k+1) ≤ Fintype.card α + 1) {h : ℕ} (hh : h < k) : Nonempty (Marks g h) := by
  classical
  obtain ⟨A,hA,hAm⟩ := cap.top hs hn (by omega) false
  obtain ⟨B,hB,hBm⟩ := cap.top hs hn (by omega) true
  have hI : #(B ∩ A) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    by_contra hne
    have := hAm x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hne
    have := hBm x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 hne
    simp_all
  have hb : h ≤ #(B \ A) := by have := card_sdiff_add_card_inter B A; omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := ↥A) (by simp; omega)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := ↥(B \ A)) (by rw [Fintype.card_fin, Fintype.card_coe]; exact hb)
  refine ⟨⟨fun c i => if c then b i else a i, ?_, ?_, ?_⟩⟩
  · rintro (_|_) i j hij
    · exact a.injective (Subtype.ext hij)
    · exact b.injective (Subtype.ext hij)
  · have hne (i j : Fin h) : (a i : α) ≠ (b j : α) := by
      intro he
      exact (mem_sdiff.mp (b j).property).2 (he ▸ (a i).property)
    rintro (_|_) i j
    · exact hne i j
    · exact (hne j i).symm
  · rintro (_|_) i j hij
    · exact hAm _ (a i).property _ (a j).property fun he => hij (a.injective (Subtype.ext he))
    · exact hBm _ (mem_sdiff.mp (b i).property).1 _ (mem_sdiff.mp (b j).property).1
        fun he => hij (b.injective (Subtype.ext he))

end Erdos812
