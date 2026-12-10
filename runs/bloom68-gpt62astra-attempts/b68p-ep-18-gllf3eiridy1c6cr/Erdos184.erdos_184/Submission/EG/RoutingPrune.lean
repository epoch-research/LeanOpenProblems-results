import Submission.EG.Basic

/-! # Pruning after edge deletions in a robust lane

All neighborhoods here are *external*, relative to the indicated vertex set.
There is no bound on the maximum degree and no randomness assumption.
-/

namespace EG.Routing
open Finset

/-- The vertices outside `S`, in `V`, reached by a single edge of `H` from `S`. -/
noncomputable def extNbr (V : Vs) (H : Ed) (S : Vs) : Vs :=
  open scoped Classical in (V \ S).filter fun z => ∃ x ∈ S, s(x,z) ∈ H

@[simp] theorem mem_extNbr {V S : Vs} {H : Ed} {z : ℕ} :
    z ∈ extNbr V H S ↔ z ∈ V ∧ z ∉ S ∧ ∃ x ∈ S, s(x,z) ∈ H := by
  simp [extNbr, and_assoc]

/-- External vertex expansion with denominator `k`. -/
def Expands (W : Vs) (H : Ed) (k : ℕ) : Prop :=
  ∀ S ⊆ W, 0 < S.card → 2*S.card ≤ W.card → S.card ≤ k*(extNbr W H S).card

theorem exists_max_subset {α : Type*} (I : Finset α) (P : Finset α → Prop) (h0 : P ∅) :
    ∃ J ⊆ I, P J ∧ ∀ K ⊆ I, P K → K.card ≤ J.card := by
  classical
  let A := I.powerset.filter P
  obtain ⟨J,hJ,hmax⟩ := A.exists_max_image card ⟨∅, by simp [A,h0]⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp hJ
  exact ⟨J, mem_powerset.mp hs, hp, fun K hK h => hmax K (mem_filter.mpr ⟨mem_powerset.mpr hK,h⟩)⟩

/-- A separated robust test can be charged in full to deleted edges. -/
theorem robust_cost {V S Z : Vs} {E F : Ed} {b w : ℕ} (hr : Robust V E b w)
    (hs : S ⊆ V) (hp : 0 < S.card) (hh : 2*S.card ≤ V.card)
    (hz : Z ⊆ V \ S) (hsmall : b*Z.card < S.card)
    (hsep : ∀ x ∈ S, ∀ y ∈ V \ (S ∪ Z), s(x,y) ∉ E \ F) : w*S.card ≤ F.card := by
  apply (hr S hs hp hh Z hz hsmall).trans (card_le_card ?_)
  intro e he
  obtain ⟨hE,x,hx,y,hy,rfl⟩ := mem_filter.mp (show e ∈ cross E S (V \ (S ∪ Z)) from he)
  by_contra hf
  exact hsep x hx y hy (mem_sdiff.mpr ⟨hE,hf⟩)

private theorem beyond {V A : Vs} {H : Ed} {x y : ℕ} (hx : x ∈ A)
    (hy : y ∈ V \ (A ∪ extNbr V H A)) : s(x,y) ∉ H := by
  obtain ⟨hyV,hnot⟩ := mem_sdiff.mp hy
  exact fun h => hnot (mem_union_right _ (mem_extNbr.mpr
    ⟨hyV, fun ha => hnot (mem_union_left _ ha), x, hx, h⟩))

private theorem extNbr_union_subset (V U S : Vs) (H : Ed) :
    extNbr V H (U ∪ S) ⊆ extNbr V H U ∪ extNbr (V \ U) H S := by
  intro z hz
  obtain ⟨hzV,hn,x,hx,he⟩ := mem_extNbr.mp hz
  have hnu := fun h => hn (mem_union_left S h)
  have hns := fun h => hn (mem_union_right U h)
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_extNbr.mpr ⟨hzV,hnu,x,hx,he⟩)
  · exact mem_union_right _ (mem_extNbr.mpr ⟨mem_sdiff.mpr ⟨hzV,hnu⟩,hns,x,hx,he⟩)

/-- Prune at most `|F|/w` vertices. The remaining graph is a vertex expander
with denominator `4*b`. The witness `U` consists of the discarded vertices. -/
theorem prune {V : Vs} {E F : Ed} {b w : ℕ} (hr : Robust V E b w)
    (hb : 0 < b) (hw : 0 < w) (hf : 16*F.card ≤ w*V.card) :
    ∃ U ⊆ V, w*U.card ≤ F.card ∧ Expands (V \ U) (E \ F) (4*b) := by
  classical
  let H := E \ F
  let P (A : Vs) := 2*A.card ≤ V.card ∧ 4*b*(extNbr V H A).card ≤ A.card
  have h0 : P ∅ := by simp [P,extNbr]
  obtain ⟨U,hU,⟨hhalf,hthin⟩,hmax⟩ := exists_max_subset V P h0
  have hzsub (A : Vs) : extNbr V H A ⊆ V \ A := filter_subset ..
  have hcost : w*U.card ≤ F.card := by
    by_cases hpos : 0 < U.card
    · exact robust_cost hr hU hpos hhalf (hzsub U) (by rw [mul_assoc] at hthin; omega)
        (fun _ hx _ hy => beyond hx hy)
    · have : U.card = 0 := by omega
      simp [this]
  refine ⟨U,hU,hcost,?_⟩
  have hfrac : 16*U.card ≤ V.card := by
    apply Nat.le_of_mul_le_mul_left _ hw
    calc
      w*(16*U.card) = 16*(w*U.card) := by ring
      _ ≤ 16*F.card := Nat.mul_le_mul_left _ hcost
      _ ≤ _ := hf
  intro S hS hpos hSsmall
  by_contra hbad
  let A := U ∪ S
  let Z := extNbr V H A
  let B := V \ (A ∪ Z)
  have hA : A ⊆ V := union_subset hU (hS.trans sdiff_subset)
  have hdis : Disjoint U S := disjoint_left.mpr fun x hx hs => (mem_sdiff.mp (hS hs)).2 hx
  have hsize : A.card = U.card + S.card := card_union_of_disjoint hdis
  have hWsize := card_sdiff_add_card_eq_card hU
  have hZ : 4*b*Z.card ≤ A.card := by
    have hle := (card_le_card (extNbr_union_subset V U S H)).trans (card_union_le _ _)
    calc
      4*b*Z.card ≤ 4*b*((extNbr V H U).card + (extNbr (V \ U) H S).card) :=
        Nat.mul_le_mul_left _ hle
      _ ≤ A.card := by rw [Nat.mul_add,hsize]; dsimp [H] at *; omega
  have hnotHalf : ¬ 2*A.card ≤ V.card := by
    intro hh
    have := hmax A hA ⟨hh,hZ⟩
    omega
  have hzs := hzsub A
  have hZA : Disjoint A Z := disjoint_left.mpr fun x hx hz => (mem_sdiff.mp (hzs hz)).2 hx
  have hAZV : A ∪ Z ⊆ V := union_subset hA (hzs.trans sdiff_subset)
  have hBsize : B.card + (A.card + Z.card) = V.card := by
    rw [← card_union_of_disjoint hZA]; exact card_sdiff_add_card_eq_card hAZV
  have hZ' : 4*(b*Z.card) ≤ A.card := by simpa [Nat.mul_assoc] using hZ
  have hZ1 : Z.card ≤ b*Z.card := Nat.le_mul_of_pos_left _ hb
  have hrev : w*B.card ≤ F.card := by
    apply robust_cost hr (S := B) (Z := Z) sdiff_subset (by omega) (by omega)
    · intro z hz
      exact mem_sdiff.mpr ⟨hAZV (mem_union_right _ hz), fun h =>
        (mem_sdiff.mp h).2 (mem_union_right _ hz)⟩
    · omega
    · intro x hx y hy he
      have hyA : y ∈ A := by
        by_contra hn
        have hnZ := fun hz => (mem_sdiff.mp hy).2 (mem_union_right B hz)
        have hyB : y ∈ B := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,by simpa using And.intro hn hnZ⟩
        exact (mem_sdiff.mp hy).2 (mem_union_left _ hyB)
      exact beyond hyA hx (by rwa [Sym2.eq_swap] at he)
  have hBfrac : 16*B.card ≤ V.card := by
    apply Nat.le_of_mul_le_mul_left _ hw
    calc
      w*(16*B.card) = 16*(w*B.card) := by ring
      _ ≤ 16*F.card := Nat.mul_le_mul_left _ hrev
      _ ≤ _ := hf
  omega

end EG.Routing
