import Submission.Stroke

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {s : Stroke V} {i j : ℕ} {A : Finset V}

lemma hue_occurs (a : Ink) : ∃ i, i < 12 ∧ hue i = a := by
  have h : ∀ b : Ink, ∃ j : Fin 12, hue j.val = b := by decide +kernel
  obtain ⟨i,e⟩ := h a
  exact ⟨i,i.isLt,e⟩

lemma entry_le (a : Ink) (u : Bool) : entry a u ≤ 12 := by
  have h : ∀ b : Ink, ∀ v, entry b v ≤ 12 := by decide +kernel
  exact h a u

lemma entry_lt (a : Ink) : entry a false < entry a true := by
  have h : ∀ b : Ink, entry b false < entry b true := by decide +kernel
  exact h a

namespace Stroke
lemma Trace.moves (h : s.Trace F) (hi : i < 12) : Move F (s.p i) (s.label (hue i)) (s.p (i+1)) := by
  have e := h i hi
  split at e
  · exact .inl e
  · exact .inr e

lemma Trace.unit (h : s.Trace F) (hi : i ≤ 12) : F.d {s.p i} = 1 := by
  cases i with
  | zero => exact (h.moves (show 0 < 12 by decide)).data.dx
  | succ j => exact (h.moves (show j < 12 by omega)).data.dy

lemma Trace.color (h : s.Trace F) (a : Ink) : F.d {s.label a} = 2 := by
  obtain ⟨i,hi,rfl⟩ := hue_occurs a
  exact (h.moves hi).data.dc

lemma Trace.arrow (h : s.Trace F) (a : Ink) (u : Bool) :
    F.a (s.p (entry a u)) (s.label a) (s.p (centerPos a.1 u)) := by
  have e : ∀ (a : Ink) (u : Bool), ∃ i : Fin 12, hue i.val = a ∧
      (if i.val%2 = 0 then i.val else i.val+1) = entry a u ∧
      (if i.val%2 = 0 then i.val+1 else i.val) = centerPos a.1 u := by decide +kernel
  obtain ⟨i,hue',hl,hr⟩ := e a u
  have hi := h i.val i.isLt
  rw [←hl,←hr,←hue']
  split_ifs at hi ⊢ <;> assumption

lemma Trace.up (h : s.Trace F) (hij : i ≤ j) (hj : j ≤ 12) (hx : Knows F.d A {s.p i})
    (hc : ∀ n, i ≤ n → n < j → Knows F.d A {s.label (hue n)}) : Knows F.d A {s.p j} := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hij ih =>
    apply (h.moves (show j < 12 by omega)).go (ih (by omega) (fun n hin hnj => hc n hin (by omega)))
    exact hc j hij (by omega)

lemma Trace.down (h : s.Trace F) (hij : i ≤ j) (hj : j ≤ 12) (hx : Knows F.d A {s.p j})
    (hc : ∀ n, i ≤ n → n < j → Knows F.d A {s.label (hue n)}) : Knows F.d A {s.p i} := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hij ih =>
    refine ih (by omega) ((h.moves (show j < 12 by omega)).symm.go hx (hc j hij (by omega))) ?_
    exact fun n hin hnj => hc n hin (by omega)

lemma Trace.walk (h : s.Trace F) (hi : i ≤ 12) (hj : j ≤ 12) (hx : Knows F.d A {s.p i})
    (hc : Knows F.d A s.colors) : Knows F.d A {s.p j} := by
  rcases le_total i j with e|e
  · exact h.up e hj hx (fun _ _ _ => hc.get F.D (s.label_mem _))
  · exact h.down e hi hx (fun _ _ _ => hc.get F.D (s.label_mem _))

lemma Trace.path (h : s.Trace F) (hi : i ≤ 12) : Knows F.d (insert (s.p i) s.colors) s.pts := by
  apply Knows.each F.D
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact h.walk hi (Nat.lt_succ_iff.mp (mem_range.mp hj)) (Knows.mem (mem_insert_self ..))
    (Knows.sub (subset_insert ..))

lemma Trace.colors_le (h : s.Trace F) : F.d s.colors ≤ 12 := by
  have hc := F.D.image_le univ s.label (w:=2) (fun a _ => (h.color a).le)
  rw [card_univ,show Fintype.card Ink = 6 by decide] at hc
  unfold colors
  norm_num at hc
  exact hc

lemma Trace.pts_le (h : s.Trace F) : F.d s.pts ≤ 13 := by
  have hc := F.D.image_le (range 13) s.p (w:=1)
    (fun i hi => (h.unit (Nat.lt_succ_iff.mp (mem_range.mp hi))).le)
  norm_num at hc
  exact hc

lemma Good.flat (h : s.Good F) : Flat F.d (range 13) s.p 1 where
  upper _ hi := (h.trace.unit (Nat.lt_succ_iff.mp (mem_range.mp hi))).le
  full := by simpa [pts] using h.rank

lemma Good.unit (h : s.Good F) (hi : i ≤ 12) : F.d {s.p i} = 1 := h.trace.unit hi

lemma Good.pair (h : s.Good F) (hi : i ≤ 12) (hj : j ≤ 12) (hne : i ≠ j) :
    F.d {s.p i,s.p j} = 2 := by
  simpa using h.flat.pair F.D (mem_range.mpr (by omega : i < 13))
    (mem_range.mpr (by omega : j < 13)) hne

lemma Good.gen (h : s.Good F) (hi : i ≤ 12) : F.d (insert (s.p i) s.colors) = 13 := by
  linarith only [h.rank,(h.trace.path hi).le F.D,h.unit hi,F.D.add1 (s.p i) s.colors,h.trace.colors_le]

lemma Good.colors (h : s.Good F) : F.d s.colors = 12 := by
  linarith only [h.trace.colors_le,h.gen (Nat.zero_le 12),F.D.add1 (s.p 0) s.colors,
    h.unit (Nat.zero_le 12)]

lemma Good.map (h : s.Good F) {f : V → V} {A B : Finset V}
    (hf : CopyOver F.G F.d A B f) (hm : Maps F.a f) : (s.map f).Good F := by
  refine ⟨?_,by rw [map_pts,hf.dim,h.rank]⟩
  intro i hi
  have e := h.trace i hi
  split_ifs at e ⊢ <;> exact hm e

end Stroke
end EP713

namespace EP713
open Finset
open scoped Classical
variable {V : Type}
namespace Stroke

/-- Two paths sharing the labels, with independent initial positions over them. -/
structure Paired (F : Canvas V) (s t : Stroke V) : Prop where
  left : s.Good F
  right : t.Good F
  same : t.label = s.label
  full : F.d ({s.p 0,t.p 0} ∪ s.colors) = 14

/-- All labels except a designated one. -/
noncomputable def rest (s : Stroke V) (a : Ink) := (univ.erase a).image s.label

def UniqueIn (i j : ℕ) (a : Ink) : Prop :=
    ∃ n, i ≤ n ∧ n < j ∧ hue n = a ∧ ∀ m, i ≤ m → m < j → hue m = a → m = n

end Stroke
end EP713
