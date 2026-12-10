import FormalConjecturesUtil

/-! # The finite matching in the Lovász–Fan edge-insertion lemma

`N` indexes the old neighbors of the pivot. An old side is indexed by the neighbor
at which it is attached to the pivot. A new spoke `none` is the edge just being
inserted; new spoke `some b` is the old spoke `b`. A slot `some b` is the old side
`b`. Slot `none` extends a path that had avoided the pivot.
-/
namespace LovaszSpokes
open Finset
variable {N V : Type*} [Fintype N]

open scoped Classical in
private theorem card_le_sum_of_pivot (p : Option N → ℕ) (A : Finset (Option N))
    (h0 : none ∈ A)
    (hp : (univ.filter (fun b : N ↦ p (some b) = 0)).card < p none) :
    A.card ≤ ∑ x ∈ A, p x := by
  classical
  let B := A.erase none
  let Q := B.filter fun x ↦ p x = 0
  let Z := univ.filter fun b : N ↦ p (some b) = 0
  have hQ : Q ⊆ Z.image Option.some := by
    intro x hx
    obtain ⟨hxB, hpx⟩ := mem_filter.mp hx
    cases x with
    | none => exact False.elim ((mem_erase.mp hxB).1 rfl)
    | some b => exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hpx⟩)
  have hQc : Q.card ≤ Z.card := (card_le_card hQ).trans (card_image_le)
  have hB : (B \ Q).card ≤ ∑ x ∈ B, p x := calc
    (B \ Q).card = ∑ _x ∈ B \ Q, 1 := by simp
    _ ≤ ∑ x ∈ B \ Q, p x := by
      apply sum_le_sum
      intro x hx
      have h := mem_sdiff.mp hx
      have hxpos : p x ≠ 0 := fun hpx ↦ h.2 (mem_filter.mpr ⟨h.1, hpx⟩)
      omega
    _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have hqc := card_sdiff_add_card_eq_card (filter_subset (fun x ↦ p x = 0) B)
  change (B \ Q).card + Q.card = B.card at hqc
  have hAc : B.card + 1 = A.card := card_erase_add_one h0
  have hAs : (∑ x ∈ B, p x) + p none = ∑ x ∈ A, p x := sum_erase_add A p h0
  change Z.card < p none at hp
  omega

/-- Allowed assignment of the new spoke `x` to the slot `s`. -/
def Allowed (label : Option N → V) (far : N → V) (free : Option N → Prop)
    (x : Option N) : Option N → Prop
  | none => free x
  | some b => x = some b ∨ far b = label x

open scoped Classical in
/-- If the source has more endpoint occurrences than there are old neighbors
with no endpoints, all new spokes can be reassigned. `hfiber` need only be shown
at spokes not ending an old path which avoids the pivot. -/
theorem exists_spoke_perm (label : Option N → V) (hinj : Function.Injective label)
    (far : N → V) (free : Option N → Prop) (p : Option N → ℕ)
    (hfiber : ∀ x, ¬free x → p x ≤ (univ.filter (fun b : N ↦ far b = label x)).card)
    (hp : (univ.filter (fun b : N ↦ p (some b) = 0)).card < p none) :
    ∃ σ : Equiv.Perm (Option N), ∀ x, Allowed label far free x (σ x) := by
  classical
  let t : Option N → Finset (Option N) := fun x ↦ univ.filter (Allowed label far free x)
  have hmem {x s : Option N} : s ∈ t x ↔ Allowed label far free x s := by simp [t]
  have hHall (A : Finset (Option N)) : A.card ≤ (A.biUnion t).card := by
    have hself {b : N} (hb : some b ∈ A) : some b ∈ A.biUnion t :=
      mem_biUnion.mpr ⟨some b, hb, hmem.mpr (Or.inl rfl)⟩
    by_cases h0 : none ∈ A
    · by_cases hfree : ∃ x ∈ A, free x
      · obtain ⟨x, hx, hfx⟩ := hfree
        apply card_le_card
        rintro (_|b) hz
        · exact mem_biUnion.mpr ⟨x, hx, hmem.mpr hfx⟩
        · exact hself hz
      · let F := univ.filter (fun b : N ↦ far b ∈ A.image label)
        have hfar : F.image Option.some ⊆ A.biUnion t := by
          intro z hz
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
          obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp hb).2
          exact mem_biUnion.mpr ⟨x, hx, hmem.mpr (Or.inr he.symm)⟩
        calc
          A.card ≤ ∑ x ∈ A, p x := card_le_sum_of_pivot p A h0 hp
          _ ≤ ∑ x ∈ A, (univ.filter (fun b : N ↦ far b = label x)).card :=
            sum_le_sum (fun x hx ↦ hfiber x (fun hf ↦ hfree ⟨x,hx,hf⟩))
          _ = ∑ y ∈ A.image label, (univ.filter (fun b : N ↦ far b = y)).card :=
            (sum_image (s := A) (f := fun y ↦ (univ.filter (fun b : N ↦ far b = y)).card) hinj.injOn).symm
          _ = F.card := sum_card_fiberwise_eq_card_filter univ (A.image label) far
          _ = (F.image Option.some).card := (card_image_of_injective F (Option.some_injective N)).symm
          _ ≤ _ := card_le_card hfar
    · apply card_le_card
      rintro (_|b) hz
      · contradiction
      · exact hself hz
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), fun x ↦ hmem.mp (hf x)⟩

end LovaszSpokes

