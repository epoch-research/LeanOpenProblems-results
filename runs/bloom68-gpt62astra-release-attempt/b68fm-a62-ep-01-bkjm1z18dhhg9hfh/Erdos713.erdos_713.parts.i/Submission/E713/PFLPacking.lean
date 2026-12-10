import Submission.E713.PFLResidual

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Maximal wedge packings, with all three unordered pairs reserved. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713Partial.Prism.PFL
variable {V : Type}

structure Triple (V : Type) where
  x : V
  y : V
  z : V
  deriving DecidableEq, Fintype

def Triple.points (t : Triple V) : Finset V := {t.x,t.y,t.z}
def Triple.foot (t : Triple V) := t.points.offDiag

lemma Triple.card_points (t : Triple V) : t.points.card ≤ 3 := card_le_three
lemma Triple.card_foot (t : Triple V) : t.foot.card ≤ 6 := by
  have h := t.card_points
  rw [Triple.foot, offDiag_card]
  generalize t.points.card = k at *
  interval_cases k <;> decide

structure Wedge (E : Finset (V × V)) (t : Triple V) : Prop where
  ne : t.x ≠ t.y
  xz : (t.x,t.z) ∈ E
  yz : (t.y,t.z) ∈ E

lemma Wedge.points_subset {S : Finset V} {E : Finset (V × V)} (hE : E ⊆ S.offDiag)
    {t : Triple V} (ht : Wedge E t) : t.points ⊆ S := by
  have hx := mem_offDiag.mp (hE ht.xz)
  have hy := mem_offDiag.mp (hE ht.yz)
  intro u hu
  simp only [Triple.points, mem_insert, mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact hx.1
  · exact hy.1
  · exact hx.2.1

structure Packed (E : Finset (V × V)) (W : Finset (Triple V)) : Prop where
  wedge : ∀ t ∈ W, Wedge E t
  sep : (W : Set (Triple V)).PairwiseDisjoint Triple.foot

/-- The ordered low-edge excess is at most twelve times the packing size. -/
theorem exists_packing [Fintype V] (S : Finset V) (E : Finset (V × V)) (hE : E ⊆ S.offDiag)
    (esym : ∀ {x y}, (x,y) ∈ E → (y,x) ∈ E) :
    ∃ W : Finset (Triple V), Packed E W ∧ E.card - S.card ≤ 12 * W.card := by
  let choices := univ.filter (Packed E)
  have hempty : Packed E ∅ := ⟨by simp, by simp⟩
  obtain ⟨W,hW,hm⟩ := choices.exists_max_image card ⟨∅, mem_filter.mpr ⟨mem_univ _, hempty⟩⟩
  have pack : Packed E W := (mem_filter.mp hW).2
  let R := W.biUnion Triple.foot
  let H := E \ R
  have rsym {x y : V} (h : (x,y) ∈ R) : (y,x) ∈ R := by
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp h
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    exact mem_biUnion.mpr ⟨t,ht,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩⟩
  have hsym {x y : V} (h : (x,y) ∈ H) : (y,x) ∈ H :=
    mem_sdiff.mpr ⟨esym (mem_sdiff.mp h).1,fun hh ↦ (mem_sdiff.mp h).2 (rsym hh)⟩
  have hpath {x y z : V} (hx : (x,z) ∈ H) (hy : (z,y) ∈ H) (hn : x ≠ y) : (x,y) ∈ R := by
    by_contra hxy
    let t : Triple V := ⟨x,y,z⟩
    have h1 := mem_sdiff.mp hx
    have h2 := mem_sdiff.mp (hsym hy)
    have gd : Wedge E t := ⟨hn,h1.1,h2.1⟩
    have nxz := (mem_offDiag.mp (hE h1.1)).2.2
    have hfoot : (x,z) ∈ t.foot := mem_offDiag.mpr ⟨by simp [t,Triple.points],by simp [t,Triple.points],nxz⟩
    have ht : t ∉ W := fun h ↦ h1.2 (mem_biUnion.mpr ⟨t,h,hfoot⟩)
    have free : Disjoint t.foot R := by
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ hij hr
      obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
      simp only [t,Triple.points,mem_insert,mem_singleton] at hi hj
      change i ≠ j at hne
      rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> subst i <;> subst j <;>
        first | exact hne rfl | exact hxy hr | exact hxy (rsym hr) | exact h1.2 hr |
          exact h1.2 (rsym hr) | exact h2.2 hr | exact h2.2 (rsym hr)
    have pack' : Packed E (insert t W) := by
      constructor
      · intro b hb; rcases mem_insert.mp hb with rfl|hb
        · exact gd
        · exact pack.wedge b hb
      · rw [coe_insert]; apply pack.sep.insert_of_notMem ht
        intro b hb; exact free.mono_right (subset_biUnion_of_mem Triple.foot hb)
    have bigger := hm (insert t W) (mem_filter.mpr ⟨mem_univ _,pack'⟩)
    simp [ht] at bigger
  have toS {p : V × V} (hp : p ∈ S.offDiag) : p ∈ S ×ˢ S :=
    mem_product.mpr ⟨(mem_offDiag.mp hp).1,(mem_offDiag.mp hp).2.1⟩
  have hH : H ⊆ S ×ˢ S := fun _ hp ↦ toS (hE (mem_sdiff.mp hp).1)
  have hR : R ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
    exact toS (offDiag_mono ((pack.wedge t ht).points_subset hE) hp)
  have hr := residual_bound S H R hH hR hsym hpath
  have hcard : R.card ≤ 6 * W.card := calc
    R.card ≤ ∑ t ∈ W, t.foot.card := card_biUnion_le
    _ ≤ ∑ _ ∈ W, 6 := sum_le_sum fun t _ ↦ t.card_foot
    _ = _ := by simp [mul_comm]
  have hdel : E.card - R.card ≤ H.card := le_card_sdiff R E
  exact ⟨W,pack,by omega⟩

end Erdos713Partial.Prism.PFL
