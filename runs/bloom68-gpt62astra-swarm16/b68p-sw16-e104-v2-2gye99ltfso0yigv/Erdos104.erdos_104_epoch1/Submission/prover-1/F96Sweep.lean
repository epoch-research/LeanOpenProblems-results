import Mathlib

/-! # Common finite input for a polynomial-wall sweep

The menu is global within this one wall instance. Entries remain actual site lists;
marks keep their original IDs. The scale parameters and bounds are all natural numbers.
-/

noncomputable section
namespace Erdos104.F96WallPower
open Finset
open Classical in
attribute [local instance] propDecidable

variable {E V V' I : Type*} {U : Finset E} {a b c : E → V} {n L k : ℕ}

/-- `b` is the anchor/menu role, `a,c` the two free roles. A locally extracted packet
need not contain every compatible mark of the ambient diagram. -/
structure Sweep (U : Finset E) (a b c : E → V) (n L k : ℕ) where
  packets : Finset (Finset E)
  menu : Finset (Finset V)
  inside : ∀ H ∈ packets, H ⊆ U
  separate : ∀ H ∈ packets, ∀ H' ∈ packets, H ≠ H' → Disjoint H H'
  menu_size : menu.card ≤ L*n
  width : ∀ W ∈ menu, W.card ≤ k
  pins : ∀ H ∈ packets, ∃ W ∈ menu, H.image b ⊆ W
  free₁ : ∀ H ∈ packets, (H.image a).card ≤ L*k
  free₂ : ∀ H ∈ packets, (H.image c).card ≤ L*k
  mass : ∀ H ∈ packets, k^2 ≤ L*H.card
  many : n^2 ≤ L*k^2*packets.card

namespace Sweep

/-- On a family of nonempty disjoint owned sets, forgetting the block index loses no
cardinality. This is the constructor for indexed wall-trace blocks. -/
def of_indexed (P : Finset I) (h : I → Finset E) (menu : Finset (Finset V))
    (h0 : 0 < k) (sub : ∀ i ∈ P, h i ⊆ U) (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (h i) (h j))
    (size : menu.card ≤ L*n) (width : ∀ W ∈ menu, W.card ≤ k)
    (pins : ∀ i ∈ P, ∃ W ∈ menu, (h i).image b ⊆ W)
    (free₁ : ∀ i ∈ P, ((h i).image a).card ≤ L*k) (free₂ : ∀ i ∈ P, ((h i).image c).card ≤ L*k)
    (mass : ∀ i ∈ P, k^2 ≤ L*(h i).card) (many : n^2 ≤ L*k^2*P.card) : Sweep U a b c n L k := by
  classical
  have hne {i} (hi : i ∈ P) : (h i).Nonempty := by
    by_contra hnot
    have := mass i hi
    simp only [not_nonempty_iff_eq_empty.mp hnot,card_empty,mul_zero] at this
    exact (pow_pos h0 2).not_ge this
  have hinj : Set.InjOn h P := by
    intro i hi j hj he
    by_contra hij
    obtain ⟨e,he'⟩ := hne hi
    exact disjoint_left.mp (hd i hi j hj hij) he' (he ▸ he')
  refine ⟨P.image h,menu,?_,?_,size,width,?_,?_,?_,?_,by rwa [card_image_of_injOn hinj]⟩
  · rintro _ hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact sub i hi
  · intro x hx y hy hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hd i hi j hj (fun he => hn (congrArg h he))
  · rintro _ hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact pins i hi
  · rintro _ hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact free₁ i hi
  · rintro _ hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact free₂ i hi
  · rintro _ hx; obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact mass i hi

/-- Coarsening the common coefficient and ambient mark set, with the same packets. -/
def weaken (S : Sweep U a b c n L k) {A : Finset E} {L' : ℕ} (sub : U ⊆ A) (le : L ≤ L') :
    Sweep A a b c n L' k :=
  ⟨S.packets,S.menu,fun H h => (S.inside H h).trans sub,S.separate,
    S.menu_size.trans (Nat.mul_le_mul_right _ le),S.width,S.pins,
    fun H h => (S.free₁ H h).trans (Nat.mul_le_mul_right _ le),
    fun H h => (S.free₂ H h).trans (Nat.mul_le_mul_right _ le),
    fun H h => (S.mass H h).trans (Nat.mul_le_mul_right _ le),
    S.many.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))⟩

/-- E.g. relabel Cartesian ordered pairs by their ordinary complex affixes. No
injectivity is needed for this purely counting transfer. -/
def mapSites (S : Sweep U a b c n L k) (f : V → V') : Sweep U (f ∘ a) (f ∘ b) (f ∘ c) n L k := by
  classical
  refine ⟨S.packets,S.menu.image (image f),S.inside,S.separate,card_image_le.trans S.menu_size,?_,?_,?_,?_,S.mass,S.many⟩
  · rintro _ hx; obtain ⟨W,hW,rfl⟩ := mem_image.mp hx; exact card_image_le.trans (S.width W hW)
  · intro H h; obtain ⟨W,hW,hs⟩ := S.pins H h
    refine ⟨W.image f,mem_image_of_mem _ hW,?_⟩; rw [←image_image]; exact image_subset_image hs
  · intro H h; rw [←image_image]; exact card_image_le.trans (S.free₁ H h)
  · intro H h; rw [←image_image]; exact card_image_le.trans (S.free₂ H h)

end Sweep
end Erdos104.F96WallPower
end
