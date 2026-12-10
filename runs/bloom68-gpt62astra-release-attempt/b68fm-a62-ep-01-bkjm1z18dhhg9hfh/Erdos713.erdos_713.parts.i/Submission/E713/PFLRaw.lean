import Submission.E713.PFLPacking

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A raw index is an ordered high owner and one of its packed triples. -/
noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PFL
variable {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℕ)

abbrev hood (q : V × V) := (G.commonNeighbors q.1 q.2).toFinset
abbrev lowEdges (q : V × V) := (hood G q).offDiag.filter fun p ↦ code G p ≤ a
abbrev owners := (pairs V).filter fun q ↦ 4 ≤ code G q

lemma card_hood (q : V × V) : (hood G q).card = code G q := by
  simp only [hood, code, Nat.card_eq_fintype_card, Set.toFinset_card]

lemma degree_le_D (v : V) : G.degree v ≤ Dmax G := le_sup (f := fun w ↦ G.degree w) (mem_univ v)

lemma code_le_u {p : V × V} (hne : p.1 ≠ p.2) : code G p ≤ umax G :=
  le_sup (f := code G) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩)

lemma u_le_D : umax G ≤ Dmax G := by
  apply Finset.sup_le; intro p _
  simp only [code, Nat.card_eq_fintype_card]; exact (G.card_commonNeighbors_le_degree_left ..).trans (degree_le_D G _)

private theorem get_packing (q : V × V) : ∃ W, Packed (lowEdges G a q) W ∧
    low G q a - code G q ≤ 12 * W.card := by
  rw [← card_hood G q]
  apply exists_packing (hood G q) (lowEdges G a q) (filter_subset ..)
  intro x y h
  obtain ⟨hp,hc⟩ := mem_filter.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,by simpa only [code, G.commonNeighbors_symm y x] using hc⟩

def family (q : V × V) := (get_packing G a q).choose
lemma packed_family (q : V × V) : Packed (lowEdges G a q) (family G a q) := (get_packing G a q).choose_spec.1

def rawSet := (univ : Finset ((V × V) × Triple V)).filter fun i ↦ i.1 ∈ owners G ∧ i.2 ∈ family G a i.1
abbrev Raw := ↥(rawSet G a)

lemma mem_rawSet (i : (V × V) × Triple V) : i ∈ rawSet G a ↔ i.1 ∈ owners G ∧ i.2 ∈ family G a i.1 := by
  simp only [rawSet, mem_filter, mem_univ, true_and]

/-- Summing on *all* high owners loses only the local packing factor. -/
theorem flux_le_raw : flux G a ≤ 12 * Nat.card (Raw G a) := by
  have hsum : (rawSet G a).card = ∑ q ∈ owners G, (family G a q).card := by
    simpa using sum_finset_product (rawSet G a) (owners G) (family G a) (mem_rawSet G a) (f := fun _ ↦ (1:ℕ))
  have hc : Nat.card (Raw G a) = (rawSet G a).card := by simp [Raw, Nat.card_eq_fintype_card]
  rw [hc, hsum, mul_sum, flux, ← sum_filter]
  exact sum_le_sum fun q _ ↦ (get_packing G a q).choose_spec.2

namespace Raw
variable {G a} (i : Raw G a)
abbrev q := i.val.1
abbrev t := i.val.2
lemma high : i.q ∈ owners G := ((mem_rawSet G a _).mp i.property).1
lemma chosen : i.t ∈ family G a i.q := ((mem_rawSet G a _).mp i.property).2
lemma owner_ne : i.q.1 ≠ i.q.2 := (mem_offDiag.mp (mem_filter.mp i.high).1).2.2
lemma wedge : Wedge (lowEdges G a i.q) i.t := (packed_family G a i.q).wedge _ i.chosen
lemma xz_ne : i.t.x ≠ i.t.z := (mem_offDiag.mp (mem_filter.mp i.wedge.xz).1).2.2
lemma yz_ne : i.t.y ≠ i.t.z := (mem_offDiag.mp (mem_filter.mp i.wedge.yz).1).2.2
lemma xz_low : code G (i.t.x,i.t.z) ≤ min a (umax G) :=
  le_min (mem_filter.mp i.wedge.xz).2 (code_le_u G (p := (i.t.x,i.t.z)) i.xz_ne)
lemma yz_low : code G (i.t.y,i.t.z) ≤ min a (umax G) :=
  le_min (mem_filter.mp i.wedge.yz).2 (code_le_u G (p := (i.t.y,i.t.z)) i.yz_ne)
lemma xy_mem : (i.t.x,i.t.y) ∈ i.t.foot := mem_offDiag.mpr ⟨by simp [Triple.points],by simp [Triple.points],i.wedge.ne⟩
lemma xz_mem : (i.t.x,i.t.z) ∈ i.t.foot := mem_offDiag.mpr ⟨by simp [Triple.points],by simp [Triple.points],i.xz_ne⟩
lemma yz_mem : (i.t.y,i.t.z) ∈ i.t.foot := mem_offDiag.mpr ⟨by simp [Triple.points],by simp [Triple.points],i.yz_ne⟩
lemma in_hood : i.t.points ⊆ hood G i.q := i.wedge.points_subset (filter_subset ..)
lemma adj_of_point {r : V} (hr : r ∈ i.t.points) : G.Adj r i.q.1 ∧ G.Adj r i.q.2 := by
  have h := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp (i.in_hood hr))
  exact ⟨h.1.symm,h.2.symm⟩

private lemma exists_fourth : ∃ w ∈ hood G i.q, w ∉ i.t.points := by
  apply exists_mem_notMem_of_card_lt_card
  rw [card_hood]; exact i.t.card_points.trans_lt (mem_filter.mp i.high).2

def w : V := i.exists_fourth.choose
lemma fourth_out : i.w ∉ i.t.points := i.exists_fourth.choose_spec.2
lemma fourth_adj : G.Adj i.w i.q.1 ∧ G.Adj i.w i.q.2 := by
  have h := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp i.exists_fourth.choose_spec.1)
  exact ⟨h.1.symm,h.2.symm⟩

/-- In a fixed owner a reserved pair identifies at most one indexed wedge. -/
lemma eq_of_pair {i j : Raw G a} (hq : i.q = j.q) {p : V × V}
    (hi : p ∈ i.t.foot) (hj : p ∈ j.t.foot) : i = j := by
  apply Subtype.ext; apply Prod.ext hq
  have hj' : j.t ∈ family G a i.q := hq ▸ j.chosen
  exact (packed_family G a i.q).sep.elim i.chosen hj' (not_disjoint_iff.mpr ⟨p,hi,hj⟩)

end Raw
end Erdos713Partial.Prism.PFL
