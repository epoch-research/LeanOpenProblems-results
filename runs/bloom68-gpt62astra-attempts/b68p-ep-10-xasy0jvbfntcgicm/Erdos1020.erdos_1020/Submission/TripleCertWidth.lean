import Submission.TripleCertSearch

/-! Monotone leaf test for three distinguished blocks. -/
namespace Erdos1020.Triples.Cert
open Finset Shift

/-- Drop the bits of `y` (within the catalogue) from `x`. -/
def minus (d : Book) (x y : ℕ) : ℕ := x &&& (d.top ^^^ y)

lemma has_minus {d : Book} (g : Good d) {i x y : ℕ} (hi : i < d.n) :
    has (minus d x y) i ↔ has x i ∧ ¬has y i := by
  have ht : has d.top i := by rw [g.top]; exact has_mask.mpr ⟨hi,rfl⟩
  simp [minus, has, show d.top.testBit (8*i) = true from ht]

def layers3 (d : Book) (a b c : ℕ) : ℕ × ℕ × ℕ :=
  let x := (d.row a).hit; let y := (d.row b).hit; let z := (d.row c).hit
  let two := (x &&& y) ||| (y &&& z) ||| (z &&& x)
  let three := x &&& y &&& z
  (minus d (x ||| y ||| z) two, minus d two three, three)

lemma widths_correct {d : Book} (g : Good d) {B : Family d.m} {a b c : ℕ}
    (ha : a < d.n) (hb : b < d.n) (hc : c < d.n)
    (hd : [cell d a,cell d b,cell d c].Nodup) (he : B = {cell d a,cell d b,cell d c})
    {i : ℕ} (hi : i < d.n) :
    (has (layers3 d a b c).1 i ↔ width B (cell d i) = 1) ∧
    (has (layers3 d a b c).2.1 i ↔ width B (cell d i) = 2) ∧
    (has (layers3 d a b c).2.2 i ↔ width B (cell d i) = 3) := by
  simp only [layers3,has_minus g hi,has_or,has_and,has_hit g ha hi,has_hit g hb hi,has_hit g hc hi]
  simp only [List.nodup_cons,List.mem_cons,not_or] at hd
  rw [he,width,card_filter,sum_insert (by simp [hd.1]),sum_insert (by simp [hd.2.1]),sum_singleton]
  by_cases ax : Disjoint (cell d a) (cell d i) <;> by_cases bx : Disjoint (cell d b) (cell d i) <;>
    by_cases cx : Disjoint (cell d c) (cell d i) <;> simp [ax,bx,cx]

def score11 (d : Book) (a b c I : ℕ) : Bool :=
  let ws := layers3 d a b c
  let link := fun x => (d.link &&& x &&& I) % 255
  let gap := fun x => (d.core &&& x &&& (d.top ^^^ I)) % 255
  let p := link ws.1; let h := link ws.2.1
  let x := gap ws.1; let y := gap ws.2.1; let z := gap ws.2.2
  224*(p+h) ≤ 108*(x+y+z) && 120*p+232*h ≤ 30*x+84*y+192*z &&
    16*p+76*h ≤ 15*y+99*z && 8*h ≤ 15*z

lemma score11_sound {d : Book} (g : Good d) {L C B : Family d.m} {s I : ℕ} (hl : Layers L C s)
    (up : Upper d L C I) {a b c : ℕ} (ha : a < d.n) (hb : b < d.n) (hc : c < d.n)
    (hd : [cell d a,cell d b,cell d c].Nodup) (he : B = {cell d a,cell d b,cell d c})
    (h : score11 d a b c I) : LocalOK L C B := by
  have spec := @widths_correct d g B a b c ha hb hc hd he
  have l (w u : ℕ) (sp : ∀ i < d.n, has w i ↔ width B (cell d i) = u) :=
    link_le g hl up (F := atWidth L B u) (filter_subset _ _) (X := w) (fun i hi f => (sp i hi).2 (mem_filter.mp f).2)
  have k (w u : ℕ) (sp : ∀ i < d.n, has w i ↔ width B (cell d i) = u) :=
    gap_ge g up (F := atWidth (gaps C) B u) (X := w) (fun i hi hw hg => mem_filter.mpr ⟨hg,(sp i hi).1 hw⟩)
  have l1 := l _ _ (fun i hi => (spec hi).1); have l2 := l _ _ (fun i hi => (spec hi).2.1)
  have k1 := k _ _ (fun i hi => (spec hi).1); have k2 := k _ _ (fun i hi => (spec hi).2.1)
  have k3 := k _ _ (fun i hi => (spec hi).2.2)
  simp only [score11,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold LocalOK; omega

end Erdos1020.Triples.Cert
