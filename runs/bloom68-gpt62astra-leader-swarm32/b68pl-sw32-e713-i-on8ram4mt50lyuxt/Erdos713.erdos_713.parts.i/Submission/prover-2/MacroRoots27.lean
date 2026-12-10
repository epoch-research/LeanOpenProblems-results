import Submission.RootSelect27
import Submission.DRC21
/-! # Typed point and line root labels for the non-Fano pattern -/
namespace Erdos713.DRC
open Finset Fintype
variable {V X Y : Type*} [Fintype X] [Fintype Y]

private noncomputable def pull {W : Type*} (conf : V → Finset V) (iw : W ↪ V) (v : V) :=
  (conf v).preimage iw iw.injective.injOn

private lemma pull_bound {W : Type*} {conf : V → Finset V} {D : ℕ}
    (hD : ∀ v, (conf v).card ≤ D) (iw : W ↪ V) (v : V) : (pull conf iw v).card ≤ D := by
  classical
  simp only [pull, Finset.card_preimage]; exact (Finset.card_filter_le ..).trans (hD _)

open Classical in
/-- A typed version: the physical label space may have bounded conflicts
regardless of which of the two active sets contains a vertex. -/
theorem typed_roots (N : X → Finset Y) (S : Finset X) (ix : X ↪ V) (iy : Y ↪ V)
    (conf : V → Finset V) {x t D : ℕ} (p q r : Fin t → Fin x)
    (hD : ∀ v, (conf v).card ≤ D) (hr : ∀ v, v ∈ conf v)
    (hsy : ∀ u v, v ∈ conf u → u ∈ conf v) (hS : x*D < S.card)
    (hT : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, (x+t)*D < (N u ∩ N v ∩ N w).card) :
    ∃ f : Fin x → X, ∃ g : Fin t → Y,
      let F := Sum.elim (ix ∘ f) (iy ∘ g)
      Function.Injective F ∧ (∀ i j, i ≠ j → F j ∉ conf (F i)) ∧
      ∀ j i, i = p j ∨ i = q j ∨ i = r j → g j ∈ N (f i) := by
  classical
  obtain ⟨f,hf,hfs,_⟩ := clean_representatives (fun _ : Fin x => S) ∅ (fun u => pull conf ix (ix u))
    (fun _ => pull_bound hD ..) (by simpa using fun _ : Fin x => hS)
  let B := univ.biUnion (fun i : Fin x => pull conf iy (ix (f i)))
  let C (j : Fin t) := N (f (p j)) ∩ N (f (q j)) ∩ N (f (r j))
  have hB : B.card ≤ x*D := by simpa [B] using card_biUnion_le_card_mul univ (fun i : Fin x => pull conf iy (ix (f i))) D (fun _ _ => pull_bound hD ..)
  obtain ⟨g,hg,hgc,hgb⟩ := clean_representatives C B (fun u => pull conf iy (iy u)) (fun _ => pull_bound hD ..) (fun j => by
    have h := hT (f (p j)) (hfs _) _ (hfs (q j)) _ (hfs (r j)); rw [Nat.add_mul] at h
    exact (Nat.add_le_add_right hB _).trans_lt h)
  have sep (i j) : iy (g j) ∉ conf (ix (f i)) := fun h => hgb j <| mem_biUnion.mpr ⟨i,mem_univ _,Finset.mem_preimage.mpr h⟩
  let F := Sum.elim (ix ∘ f) (iy ∘ g)
  have hfree (i j : Fin x ⊕ Fin t) (hne : i ≠ j) : F j ∉ conf (F i) := by
    rcases i with i | i <;> rcases j with j | j
    · have hij : i ≠ j := by simpa using hne
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact fun h => hf i j hij (mem_preimage.mpr h)
      · exact fun h => hf j i hij (mem_preimage.mpr <| hsy _ _ h)
    · exact sep i j
    · exact fun h => sep j i (hsy _ _ h)
    · have hij : i ≠ j := by simpa using hne
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact fun h => hg i j hij (mem_preimage.mpr h)
      · exact fun h => hg j i hij (mem_preimage.mpr <| hsy _ _ h)
  refine ⟨f,g,fun {i j} hij => by by_contra h; apply hfree i j h; change F i = F j at hij; rw [hij]; exact hr _,hfree,?_⟩
  simp only [C, mem_inter] at hgc
  rintro j i (rfl | rfl | rfl)
  · exact (hgc j).1.1
  · exact (hgc j).1.2
  · exact (hgc j).2

/-- Non-Fano incidence profile, the columns being ABX ACY ADZ BCZ BDY
CDX XY XZ YZ. For the last three, repeat the last point when taking triple
common neighbors. Listed here to avoid any dependence on the algebraic
model of the plane. -/
def NFrows : Fin 9 → Finset (Fin 7) :=
  ![{0,1,4}, {0,2,5}, {0,3,6}, {1,2,6}, {1,3,5}, {2,3,4}, {4,5}, {4,6}, {5,6}]

open Classical in
theorem macro_roots_of_rich (N : X → Finset Y) (S : Finset X) (ix : X ↪ V) (iy : Y ↪ V)
    (conf : V → Finset V) (D : ℕ)
    (hD : ∀ v, (conf v).card ≤ D) (hr : ∀ v, v ∈ conf v)
    (hsy : ∀ u v, v ∈ conf u → u ∈ conf v) (hS : 7*D < S.card)
    (hT : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, 16*D+1 ≤ (N u ∩ N v ∩ N w).card) :
    ∃ f : Fin 7 → X, ∃ g : Fin 9 → Y,
      let F := Sum.elim (ix ∘ f) (iy ∘ g)
      Function.Injective F ∧ (∀ i j, i ≠ j → F j ∉ conf (F i)) ∧
      ∀ i j, i ∈ NFrows j → g j ∈ N (f i) := by
  classical
  let p : Fin 9 → Fin 7 := ![0,0,0,1,1,2,4,4,5]
  let q : Fin 9 → Fin 7 := ![1,2,3,2,3,3,5,6,6]
  let r : Fin 9 → Fin 7 := ![4,5,6,6,5,4,5,6,6]
  have hh : ∀ i j, i ∈ NFrows j → i = p j ∨ i = q j ∨ i = r j := by decide +revert
  obtain ⟨f,g,hi,hf,hw⟩ := typed_roots N S ix iy conf p q r hD hr hsy hS hT
  exact ⟨f,g,hi,hf,fun i j hij => hw j i <| hh i j hij⟩

/-- The complete logical-root output consumed by the diamond scaffold. -/
def Branches (N : X → Finset Y) (ix : X ↪ V) (iy : Y ↪ V) (conf : V → Finset V) : Prop :=
  ∃ f : Fin 7 → X, ∃ g : Fin 9 → Y,
    let F := Sum.elim (ix ∘ f) (iy ∘ g)
    Function.Injective F ∧ (∀ i j, i ≠ j → F j ∉ conf (F i)) ∧
    ∀ i j, i ∈ NFrows j → g j ∈ N (f i)

/-- Explicit finite input in terms of the total number of endpoint cells. -/
theorem macro_roots_of_dense (N : X → Finset Y) (ix : X ↪ V) (iy : Y ↪ V)
    (conf : V → Finset V) (D : ℕ)
    (hD : ∀ v, (conf v).card ≤ D) (hr : ∀ v, v ∈ conf v)
    (hsy : ∀ u v, v ∈ conf u → u ∈ conf v)
    (he : Fintype.card X^2 * (Fintype.card Y^3 * (7*D) + Fintype.card X^3 * (16*D+1)^3) < (∑ x, (N x).card)^3) :
    Branches N ix iy conf := by
  obtain ⟨S,hS,hT⟩ := rich_triples_of_edges N (7*D) (16*D+1) he
  exact macro_roots_of_rich N S ix iy conf D hD hr hsy hS hT

/-- Explicit finite input in terms of a lower bound on each row. -/
theorem macro_roots_of_deg (N : X → Finset Y) (ix : X ↪ V) (iy : Y ↪ V)
    (conf : V → Finset V) (D A : ℕ)
    (hD : ∀ v, (conf v).card ≤ D) (hr : ∀ v, v ∈ conf v)
    (hsy : ∀ u v, v ∈ conf u → u ∈ conf v) (hA : ∀ x, A ≤ (N x).card)
    (hs : Fintype.card Y^3 * (7*D) + Fintype.card X^3 * (16*D+1)^3 < Fintype.card X * A^3) :
    Branches N ix iy conf := by
  have hcube := Finset.sum_le_sum (s := univ) (f := fun _ => A^3) (fun x _ => Nat.pow_le_pow_left (hA x) 3)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcube
  obtain ⟨S,hS,hT⟩ := rich_triples_of_moment N (7*D) (16*D+1) (hs.trans_le hcube)
  exact macro_roots_of_rich N S ix iy conf D hD hr hsy hS hT

open Filter
universe ux uy uv

/-- Analytic adapter for a linear-sized physical left side and at least
`κ n^{3/4}` possible endpoints at every left vertex.  All constants except
the eventual threshold are uniform over the physical labeling and the
bounded conflict relation; the sides can be arbitrary subtypes. -/
theorem macro_roots_large (D : ℕ) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type ux) (Y : Type uy) (V : Type uv) [Fintype X] [Fintype Y]
      (N : X → Finset Y) (ix : X ↪ V) (iy : Y ↪ V) (conf : V → Finset V),
      (∀ v, (conf v).card ≤ D) → (∀ v, v ∈ conf v) →
      (∀ u v, v ∈ conf u → u ∈ conf v) → Fintype.card X ≤ n → Fintype.card Y ≤ n →
      c*n ≤ (Fintype.card X : ℝ) → (∀ x, κ*(n : ℝ)^(3/4 : ℝ) ≤ (N x).card) → Branches N ix iy conf := by
  filter_upwards [rich_triples_large.{ux,uy} (7*D) (16*D+1) (mul_pos hc hκ) (show (5/3:ℝ)<7/4 by norm_num)] with n h
  intro X Y V _ _ N ix iy conf hD hr hsy hX hY hcard hdeg
  have hsum : (c*κ) * (n : ℝ)^(7/4 : ℝ) ≤ ((∑ x, (N x).card : ℕ) : ℝ) := calc
    _ = (c*n) * (κ*(n:ℝ)^(3/4:ℝ)) := by
      rw [show (7/4:ℝ) = 3/4 + 1 by norm_num, Real.rpow_add_one' (by positivity) (by norm_num)]
      ring
    _ ≤ (Fintype.card X : ℝ) * (κ * (n:ℝ)^(3/4:ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by simpa [Nat.cast_sum] using Finset.sum_le_sum (s := univ) (fun x _ => hdeg x)
  obtain ⟨S,hS,hT⟩ := h X Y N hX hY hsum
  exact macro_roots_of_rich N S ix iy conf D hD hr hsy hS hT

end Erdos713.DRC
