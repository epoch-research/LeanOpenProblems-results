import Submission.E713.TorsionIncidence
import Submission.E713.TorsionGap

/-! # Paired intersection witnesses in the common affine labels -/

namespace E713.Torsion
open Finset Round SimpleGraph
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Cover an event by the image of a source event. Only choose preimages of
points actually being counted. -/
lemma hits_covered {P : X → Prop} {Q : Y → Prop} (f : Y → X)
    (h : ∀ x, P x → ∃ y, Q y ∧ f y = x) : hits P ≤ hits Q := by
  classical
  choose g hg hf using fun x : {x // P x} => h x.val x.property
  apply hits_map (fun x => ⟨g x,hg x⟩)
  intro x y he; apply Subtype.ext
  exact (hf x).symm.trans ((congrArg f (congrArg Subtype.val he)).trans (hf y))

private lemma loss_coordinates (P : X → Prop) :
    loss (fun p : X × X => P p.1 ∧ P p.2) ≤ 2 * Fintype.card X * loss P := by
  apply (loss_and_le _ _).trans
  have ht : hits (fun _ : X => True) = Fintype.card X := by simp [hits]
  have h₁ := hits_rectangle (fun x => ¬ P x) (fun _ : X => True)
  have h₂ := hits_rectangle (fun _ : X => True) (fun x => ¬ P x)
  simp only [and_true, true_and, ht] at h₁ h₂
  unfold loss; rw [h₁,h₂]; exact le_of_eq (by ring)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {D : Steiner V} {t : ℕ} (M : D.AffineModel t)

abbrev SoundAt (D : Steiner V) := ∀ a b k, D.op a b = some k → GoodTriple G a b k

abbrev Valid (p : V × V) := D.AffineAt M.U M.f M.c p.1 p.2

open Classical in
/-- Original neighbourhoods restricted to `U`, with one row per original
vertex (including vertices outside `U`), and no identification of equal rows. -/
def labelledRows (w : V) : Finset M.K :=
  ((G.neighborFinset w).filter (· ∈ M.U)).image M.f

lemma mem_labelled {z : M.K} {w : V} :
    z ∈ labelledRows G M w ↔ ∃ a ∈ M.U, G.Adj a w ∧ M.f a = z := by
  classical
  simp only [labelledRows, mem_image, mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨a,⟨hwa,ha⟩,he⟩ => ⟨a,ha,hwa.symm,he⟩,
    fun ⟨a,ha,haw,he⟩ => ⟨a,⟨haw.symm,ha⟩,he⟩⟩

private lemma mem_mates_iff {a b w : V} : w ∈ mates G a b ↔ G.Adj a w ∧ G.Adj b w := by
  classical simp [mates]

/-- A defined and correctly labelled table input supplies two actual indices.
Injectivity on `U` lets us pull their labelled intersection back to the
*same* host points before using `GoodTriple.entire`. -/
theorem witness_of_valid (hs : SoundAt G D) {a b : V} (h : Valid M (a,b)) :
    BlockWitness (labelledRows G M) M.c (M.f a,M.f b) := by
  classical
  obtain ⟨ha,hb,k,hop,hk,he⟩ := h
  have g := hs a b k hop
  have hc : 1 < (mates G a b).card := by rw [g.three]; decide
  obtain ⟨r,hr,s,hs',hne⟩ := one_lt_card.mp hc
  have pair (w : V) (hw : w ∈ mates G a b) : ContainsPair (labelledRows G M w) (M.f a,M.f b) :=
    ⟨(mem_labelled G M).mpr ⟨a,ha,((mem_mates_iff G).mp hw).1,rfl⟩,
     (mem_labelled G M).mpr ⟨b,hb,((mem_mates_iff G).mp hw).2,rfl⟩⟩
  refine ⟨r,s,hne,pair r hr,pair s hs',?_⟩
  intro z hzr hzs
  obtain ⟨d,hd,hdr,rfl⟩ := (mem_labelled G M).mp hzr
  obtain ⟨d',hd',hds,eq⟩ := (mem_labelled G M).mp hzs
  have ed : d' = d := M.injective hd' hd eq; subst d'
  have hm : d ∈ mates G r s := (mem_mates_iff G).mpr ⟨hdr.symm,hds.symm⟩
  rw [g.entire r hr s hs' hne] at hm
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr he)

/-- (B3), witness budget: used label pairs which fail pull back to invalid
host pairs; for the other pairs charge one unused coordinate. -/
theorem witness_budget (hs : SoundAt G D) :
    loss (BlockWitness (labelledRows G M) M.c) ≤ loss (Valid M) +
      2 * Fintype.card M.K * loss (fun z => z ∈ M.f '' M.U) := by
  classical
  let U (z : M.K) := z ∈ M.f '' M.U
  let W := BlockWitness (labelledRows G M) M.c
  let B (p : M.K × M.K) := (U p.1 ∧ U p.2) ∧ ¬ W p
  have hB : hits B ≤ loss (Valid M) := by
    apply hits_covered (fun p : V × V => (M.f p.1,M.f p.2))
    rintro ⟨u,v⟩ ⟨⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,hn⟩
    exact ⟨(a,b),fun hv => hn (witness_of_valid G M hs hv),rfl⟩
  have cover : ∀ p, ¬ W p → ¬ (U p.1 ∧ U p.2) ∨ B p := by
    intro p hp; by_cases hh : U p.1 ∧ U p.2
    · exact Or.inr ⟨hh,hp⟩
    · exact Or.inl hh
  exact (hits_mono cover).trans ((hits_or_le _ _).trans
    ((Nat.add_le_add (loss_coordinates U) hB).trans_eq (Nat.add_comm _ _)))

/-- Every failed row reflection lifts to an invalid input adjacent to this
row's index at both endpoints. A valid input could not fail because `see`
puts the correctly labelled third point in this very row. -/
theorem row_defect_le (hs : SoundAt G D) (w : V) :
    defect (labelledRows G M w) M.c ≤ hits (fun p : V × V => ¬ Valid M p ∧ w ∈ mates G p.1 p.2) := by
  apply hits_covered (fun p : V × V => (M.f p.1,M.f p.2))
  rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,hout⟩
  obtain ⟨a,ha,haw,rfl⟩ := (mem_labelled G M).mp hu
  obtain ⟨b,hb,hbw,rfl⟩ := (mem_labelled G M).mp hv
  have hw := (mem_mates_iff G).mpr ⟨haw,hbw⟩
  refine ⟨(a,b),⟨?_,hw⟩,rfl⟩
  rintro ⟨_,_,k,hop,hk,he⟩
  exact hout ((mem_labelled G M).mpr ⟨k,hk,(hs a b k hop).see w hw,he⟩)

open Classical in
/-- (B3), reflection budget summed over all row indices. `tail` already
counts both orientations, so its coefficient here is one. -/
theorem defect_budget (hs : SoundAt G D) :
    ∑ w, defect (labelledRows G M w) M.c ≤
      3 * loss (Valid M) + tail G 4 + 2 * G.edgeFinset.card :=
  (sum_le_sum fun w _ => row_defect_le G M hs w).trans
    (incidence_charge G (fun p => ¬ Valid M p))

end
end E713.Torsion
