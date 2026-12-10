import Submission.Proof.PolarScreen24
import Submission.Proof.Work.SafePacket26

/-! # Finite positive split screen on selected original pairs

`tx y` is the trace rank of the X coordinates at column `y`; `ty x` is the
trace rank of the Y coordinates at row `x`. The bits are constant on the
selected marker-kind stratum. Proper and absolute bounds are required only on
incident labels. No upper bound on the rank of a missing row or column follows.
What *does* extend to every label is the dependence of its whole low probe.
-/
namespace Polar24.SplitScreen
open Erdos1083.Safe26 Finset MvPolynomial
open scoped Classical

/-- Geometry supplies these numerical bounds on the selected edges of a single
kind. Ranks on labels outside this selection are entirely unconstrained. -/
structure Mask (A B : Type*) (m : Mode) (s h j bitRed bitBlue : ℕ) where
  E : Finset (A × B)
  tx : B → ℕ
  ty : A → ℕ
  bounds : ∀ e ∈ E, (tx e.2 < h ∧ tx e.2 ≤ s-1-bitBlue) ∧ (ty e.1 < j ∧ ty e.1 ≤ s-1-bitRed)

namespace Mask
variable {A B : Type*} {m : Mode} {s h j bitRed bitBlue : ℕ}
    (S : Mask A B m s h j bitRed bitBlue)
local notation "xCap" => cap m s h j bitBlue
local notation "yCap" => cap m.rev s j h bitRed

/-- Ties (both high) are assigned to the column sector. -/
def highCol := S.E.filter fun e => xCap < S.tx e.2
def highRow := S.E.filter fun e => S.tx e.2 ≤ xCap ∧ yCap < S.ty e.1
def low := S.E.filter fun e => S.tx e.2 ≤ xCap ∧ S.ty e.1 ≤ yCap

@[simp] theorem mem_highCol {e} : e ∈ S.highCol ↔ e ∈ S.E ∧ xCap < S.tx e.2 := mem_filter
@[simp] theorem mem_highRow {e} : e ∈ S.highRow ↔ e ∈ S.E ∧ S.tx e.2 ≤ xCap ∧ yCap < S.ty e.1 := mem_filter
@[simp] theorem mem_low {e} : e ∈ S.low ↔ e ∈ S.E ∧ S.tx e.2 ≤ xCap ∧ S.ty e.1 ≤ yCap := mem_filter

theorem cover : (S.highCol ∪ S.highRow) ∪ S.low = S.E := by
  ext e
  simp only [mem_union, mem_highCol, mem_highRow, mem_low]
  grind only

theorem disjoint : Disjoint S.highCol S.highRow ∧ Disjoint S.highCol S.low ∧ Disjoint S.highRow S.low := by
  simp only [disjoint_left, mem_highCol, mem_highRow, mem_low]
  grind only

theorem card_split : S.highCol.card + S.highRow.card + S.low.card = S.E.card := by
  obtain ⟨hcr,hcl,hrl⟩ := S.disjoint
  rw [← card_union_of_disjoint hcr, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hcl,hrl⟩), S.cover]

/-- Both `Exceptional` conclusions are numerical equalities, not a geometric bill. -/
theorem exceptional_col {e} (he : e ∈ S.highCol) : Exceptional m s h j bitBlue (S.tx e.2) := by
  obtain ⟨hE,hH⟩ := S.mem_highCol.mp he
  obtain ⟨hp,ht⟩ := (S.bounds e hE).1
  exact exceptional_of_high hp (by omega) hH

theorem exceptional_row {e} (he : e ∈ S.highRow) : Exceptional m.rev s j h bitRed (S.ty e.1) := by
  obtain ⟨hE,_,hH⟩ := S.mem_highRow.mp he
  obtain ⟨hp,ht⟩ := (S.bounds e hE).2
  exact exceptional_of_high hp (by omega) hH

private theorem le_or_probe_empty {L X Y : Type*} {d w : ℕ} (T : Finset L)
    (src : L → X) (dst : L → Y) (p : X → Pt d) (t : Y → ℕ)
    (bound : ∀ e ∈ T, t (dst e) ≤ w) (y : Y) : t y ≤ w ∨ probe T src dst p y = ∅ := by
  by_cases h : t y ≤ w
  · exact Or.inl h
  · right
    have hem : (T.filter fun e => dst e = y) = ∅ :=
      filter_eq_empty_iff.mpr (fun {e} he hy => h (hy ▸ bound e he))
    simp [probe, hem]

/-- No incidence assumption on the opposite lists. A label of rank above the
cap, whether originally high or entirely absent, has an empty low probe. -/
theorem low_caps_or_empty (p : A → Pt h) (q : B → Pt j) :
    (∀ y : B, S.tx y ≤ xCap ∨ probe S.low Prod.fst Prod.snd p y = ∅) ∧
    (∀ x : A, S.ty x ≤ yCap ∨ probe S.low Prod.snd Prod.fst q x = ∅) :=
  ⟨le_or_probe_empty _ _ _ p S.tx (fun _ he => (S.mem_low.mp he).2.1),
   le_or_probe_empty _ _ _ q S.ty (fun _ he => (S.mem_low.mp he).2.2)⟩

/-- For any submask, use uniform relations on the *whole* original fiber of
an incident label, restricting the sample and padding projection coordinates.
At a missing label the probe is empty and `1` works even at degree zero. -/
theorem relations_on_submask {L X Y : Type*} {d w D : ℕ} {E T : Finset L} (sub : T ⊆ E)
    (src : L → X) (dst : L → Y) (p : X → Pt d) (rank : Y → ℕ)
    (bound : ∀ e ∈ T, rank (dst e) ≤ w)
    (dep : ∀ e ∈ T, Relations (probe E src dst p (dst e)) (rank (dst e)) D)
    (y : Y) : Relations (probe T src dst p y) w D := by
  intro f
  by_cases hit : ∃ e ∈ T, dst e = y
  · obtain ⟨e,he,rfl⟩ := hit
    let g := Fin.castLEEmb (Nat.succ_le_succ (bound e he))
    obtain ⟨P,hn,hd,hz⟩ := dep e he (g.trans f)
    have inc : probe T src dst p (dst e) ⊆ probe E src dst p (dst e) :=
      image_subset_image (filter_subset_filter _ sub)
    exact ⟨rename g P, (map_ne_zero_iff _ (rename_injective g g.injective)).mpr hn,
      (totalDegree_rename_le _ _).trans hd, fun z h => (eval_rename ..).trans (hz z (inc h))⟩
  · refine ⟨1, one_ne_zero, by simp, ?_⟩
    intro z hz
    obtain ⟨e,he,_⟩ := mem_image.mp hz
    exact (hit ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩).elim

/-- At every opposite-list label (including nonincident ones), the finite low
probes satisfy exactly the two rank caps expected by #26. `dx,dy` can be obtained
from bounded-degree dictionaries on a larger real trace; that step is not assumed
for unselected high labels. Neither marker map need be injective. -/
theorem low_relations {DX DY : ℕ} (p : A → Pt h) (q : B → Pt j)
    (dx : ∀ e ∈ S.low, Relations (probe S.E Prod.fst Prod.snd p e.2) (S.tx e.2) DX)
    (dy : ∀ e ∈ S.low, Relations (probe S.E Prod.snd Prod.fst q e.1) (S.ty e.1) DY) :
    (∀ y : B, Relations (probe S.low Prod.fst Prod.snd p y) xCap DX) ∧
    (∀ x : A, Relations (probe S.low Prod.snd Prod.fst q x) yCap DY) :=
  ⟨relations_on_submask (filter_subset ..) _ _ p S.tx (fun _ he => (S.mem_low.mp he).2.1) dx,
   relations_on_submask (filter_subset ..) _ _ q S.ty (fun _ he => (S.mem_low.mp he).2.2) dy⟩

end Mask
end Polar24.SplitScreen
