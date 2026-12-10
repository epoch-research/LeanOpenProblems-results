import Submission.QuadMixedSearch

/-! Monotone leaf test for three distinguished blocks. -/
namespace Erdos1020.Blocks.Mixed
open Finset Shift

/-- Drop the bits of `y` (within the catalogue) from `x`. -/
def minus (d : Book) (x y : ℕ) : ℕ := x &&& (d.top ^^^ y)

lemma has_minus {d : Book} (g : Good d) {i x y : ℕ} (hi : i < d.n) :
    has (minus d x y) i ↔ has x i ∧ ¬has y i := by
  have ht : has d.top i := by rw [g.top]; exact has_mask.mpr ⟨hi,rfl⟩
  simp [minus, has, show d.top.testBit (16*i) = true from ht]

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

def layers2 (d : Book) (a b : ℕ) : ℕ × ℕ :=
  let x := (d.row a).hit; let y := (d.row b).hit
  (minus d (x ||| y) (x &&& y), x &&& y)

lemma widths2_correct {d : Book} (g : Good d) {B : Family d.m} {a b : ℕ}
    (ha : a < d.n) (hb : b < d.n) (hd : [cell d a,cell d b].Nodup) (he : B = {cell d a,cell d b})
    {i : ℕ} (hi : i < d.n) :
    (has (layers2 d a b).1 i ↔ width B (cell d i) = 1) ∧
    (has (layers2 d a b).2 i ↔ width B (cell d i) = 2) := by
  simp only [layers2,has_minus g hi,has_or,has_and,has_hit g ha hi,has_hit g hb hi]
  simp only [List.nodup_cons,List.mem_cons,not_or] at hd
  rw [he,width,card_filter,sum_insert (by simp [hd.1]),sum_singleton]
  by_cases ax : Disjoint (cell d a) (cell d i) <;> by_cases bx : Disjoint (cell d b) (cell d i) <;> simp [ax,bx]

/-- The two simultaneous endpoints, for either packet size. -/
def Checks (s x y z : ℕ) : Prop :=
  if s = 2 then 14*x + 5*y ≤ 9*z ∧ (148*96-81*30)*x + (81*51)*y ≤ (148*51)*z
  else (50*162-27*153)*x + (27*37)*y ≤ (50*37)*z ∧ (50*162-28*153)*x + (28*37)*y ≤ (50*37)*z

def Target {m : ℕ} (s : ℕ) (L C B : Family m) : Prop :=
  Checks s (count L B s) (count L B (s-1)) (count (gaps 4 C) B s)

instance (s x y z : ℕ) : Decidable (Checks s x y z) := by unfold Checks; split <;> infer_instance

def score (d : Book) (s I lower top : ℕ) : Bool :=
  let link := fun x => (d.link &&& x &&& I) % 65535
  let gap := fun x => (d.core &&& x &&& (d.top ^^^ I)) % 65535
  decide (Checks s (link top) (link lower) (gap top))

lemma score_sound {d : Book} (g : Good d) {L C B : Family d.m} {s I lower top : ℕ} (hl : Layers 4 s L C)
    (up : Upper d L C I) (spec₁ : ∀ i < d.n, has top i ↔ width B (cell d i) = s)
    (spec₂ : ∀ i < d.n, has lower i ↔ width B (cell d i) = s-1)
    (h : score d s I lower top) : Target s L C B := by
  have l (w u : ℕ) (sp : ∀ i < d.n, has w i ↔ width B (cell d i) = u) :=
    link_le g hl up (F := L.filter (fun e => width B e = u)) (filter_subset _ _) (X := w)
      (fun i hi f => (sp i hi).2 (mem_filter.mp f).2)
  have k := gap_ge g up (F := (gaps 4 C).filter (fun e => width B e = s)) (X := top)
    (fun i hi hw hg => mem_filter.mpr ⟨hg,(spec₁ i hi).1 hw⟩)
  have l₁ := l _ _ spec₁; have l₂ := l _ _ spec₂
  simp only [score,decide_eq_true_eq] at h
  unfold Target count
  by_cases hs : s = 2 <;> simp only [Checks,hs,if_true,if_false] at h ⊢ <;>
    first | (subst s; constructor <;> omega) | (constructor <;> omega)

end Erdos1020.Blocks.Mixed
