import Submission.R970.BoxDecode12

/-! # Quantitative geometry and roughness of the extracted full boxes -/
namespace MarkedBox12
open Finset Real Forced12 PhysicalRosser Erdos970.Rosser
open scoped Classical
noncomputable section

/-- The scale works SIMULTANEOUSLY for every vertex in every full coordinate cell.
In particular `Forced12.two_cell_gain` applies on the decoded first pattern, even
if it differs from the pattern originally witnessed in the stopped flow. -/
theorem Shape.full_axes {s η lo hi a j c} (h : Shape s η lo hi a j c) (hη : 0<η) :
    ∃ Y, lo≤Y ∧ Y≤hi ∧ 0<Y ∧ ∀ i (hi : i<j.length), Good η j[i] ∧ cell η j[i] ⊆ axis s η Y i := by
  obtain ⟨Y,hl,hu,hY,hs,_⟩ := h.geometry
  refine ⟨Y,hl,hu,hY,?_⟩; intro i hi'; have hslot := hs i hi'; refine ⟨hslot.1,?_⟩
  intro p hp; obtain ⟨hpp,hid⟩ := (mem_cell hη).mp hp
  apply (mem_pool hη).mpr; exact ⟨hpp,hid.symm ▸ hslot⟩

lemma Shape.grid_axis {s η lo hi a j c} (h : Shape s η lo hi a j c) (hη : 0<η) :
    ∃ Y, lo≤Y ∧ Y≤hi ∧ 0<Y ∧ ∀u∈grid η j, u.length=s+1 ∧ ∀ i (hi' : i<u.length), u[i]∈axis s η Y i := by
  obtain ⟨Y,hlo,hhi,hY,hs⟩ := h.full_axes hη; refine ⟨Y,hlo,hhi,hY,?_⟩
  intro u hu; obtain ⟨hp,hid⟩ := (mem_grid hη).mp hu
  have hlen : u.length=j.length := by simpa [ids] using congrArg List.length hid
  refine ⟨hlen.trans h.size,?_⟩
  intro i hi'; have hkey := congrArg (fun l : List ℕ => l[i]?) hid
  have he : idx η u[i]=j[i]'(by omega) := by simpa [ids,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem (l:=j) (by omega : i<j.length)] using hkey
  exact (hs i (by omega)).2 ((mem_cell hη).mpr ⟨hp _ (List.getElem_mem hi'),he⟩)

namespace Config
variable (C : Config)

/-- A simple uniform criterion for *all* factors to exceed the small-prime cutoff `w`.
Only frozen input primes and the LOWER envelope of the mesoscopic band are tested. -/
theorem Seed.rough {v} (h : C.Seed v) {w : ℝ} (hf : ∀p∈v, w<(p:ℝ))
    (hw : w < exp ((39/100)*C.lo)) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    ∀p∈(C.reader v).lower u++[P], w<(p:ℝ) := by
  let T := C.reader v
  have hs := h.order_full C hu hP
  obtain ⟨Y,hlo,_,hY,hgeo⟩ := (h.shape C).grid_axis C.hη
  obtain ⟨hsize,haxis⟩ := hgeo u hu
  have hsmall : ∀p∈u, w<(p:ℝ) := by
    intro p hp; obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hpp,h1,_⟩ := axis_log C.hη (haxis i hi)
    have h2 := mul_le_mul_of_nonneg_right (span (s:=C.s) (i:=i) (by omega)).1 hY.le
    have h3 : (39/100)*C.lo ≤ Flow6.ell u[i] := ((mul_le_mul_of_nonneg_left hlo (by norm_num)).trans h2).trans h1
    exact hw.trans_le ((Real.exp_le_exp.mpr h3).trans_eq (exp_log (Nat.cast_pos.mpr hpp.pos)))
  have hlower : ∀p∈T.lower u, w<(p:ℝ) := by
    intro p hp; rcases List.mem_append.mp hp with hp|hp
    · exact hf _ (h.frozen C (.inl hp))
    · rcases List.mem_append.mp hp with hp|hp
      · exact hsmall _ hp
      · exact hf _ (h.frozen C (.inr hp))
  refine List.forall_mem_append.mpr ⟨hlower,?_⟩; simp only [List.forall_mem_singleton]
  have hi : 0<u.length := by omega
  have hu' := List.getElem_mem hi
  have hord := (List.pairwise_append.mp hs).2.2 u[0] (List.mem_append_right _ (List.mem_append_left _ hu')) P (by simp)
  exact (hsmall _ hu').trans (by exact_mod_cast hord)

/-- Certified membership for an arbitrary specified descending physical prime pool, not
just a segment. Under the top cap it specializes to the genuine root recursion. -/
theorem Seed.in_support {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v))
    (pool : Finset ℕ) (hp : ∀ q∈(C.reader v).lower u++[P], q∈pool) :
    (C.reader v).parent P u ∈ support C.D pool := by
  apply mem_wordModuli.mpr
  refine ⟨_,(List.prod_reverse _).trans (Tag.prod_word ..),List.pairwise_reverse.mpr (h.order_full C hu hP),
    (fun q hq => hp q (List.mem_reverse.mp hq)),h.legal C hu hP⟩

end Config
end
end MarkedBox12
