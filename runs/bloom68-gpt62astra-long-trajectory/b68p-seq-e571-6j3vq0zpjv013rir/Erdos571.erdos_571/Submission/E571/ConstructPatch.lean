import Submission.E571.Interfaces

/-! The two-apex subdivision with explicit names for all spokes and segments. -/
namespace E571.Construct
open Function SimpleGraph

abbrev PatchE (P : Pattern) (k : ℕ) := P.V ⊕ P.E × Fin k

abbrev old {P : Pattern} {k : ℕ} (u : P.V) : P.PatchV k := .inl u
abbrev pin (P : Pattern) (k : ℕ) (s : Bool) : P.PatchV k := .inr (.inl s)
abbrev inner {P : Pattern} {k : ℕ} (e : P.E) (j : Fin (k-1)) : P.PatchV k := .inr (.inr (e,j))

/-- Position on the replacement path, in the original (not the alternating) direction. -/
def node (P : Pattern) (k : ℕ) (e : P.E) (i : Fin (k+1)) : P.PatchV k :=
  if h₀ : i.val = 0 then old (P.a e)
  else if h₁ : i.val = k then old (P.b e)
  else inner e ⟨i.val-1, by have := i.isLt; omega⟩

@[simp] lemma node_zero (P : Pattern) (k : ℕ) (e : P.E) : node P k e 0 = old (P.a e) := by
  simp [node]

@[simp] lemma node_last (P : Pattern) {k : ℕ} (hk : 1 ≤ k) (e : P.E) :
    node P k e (Fin.last k) = old (P.b e) := by simp [node, Nat.ne_of_gt hk]

@[simp] lemma node_middle (P : Pattern) (k : ℕ) (e : P.E) (j : Fin (k-1)) :
    node P k e ⟨j.val+1, by omega⟩ = inner e j := by
  have h : j.val+1 ≠ k := by have := j.isLt; omega
  simp [node,h]

def parity (n : ℕ) : Bool := decide (n % 2 = 1)
@[simp] lemma parity_zero : parity 0 = false := rfl
@[simp] lemma parity_succ (n : ℕ) : parity (n+1) = !(parity n) := by
  unfold parity; by_cases h : n % 2 = 1
  · have h' : (n+1) % 2 ≠ 1 := by omega
    simp [h,h']
  · have h' : (n+1) % 2 = 1 := by omega
    simp [h,h']

/-- For even length all old vertices have color false; pins use the *old* side to choose neighbors. -/
def color (P : Pattern) (k : ℕ) : P.PatchV k → Bool
  | .inl u => P.side u && parity k
  | .inr (.inl s) => !(s && parity k)
  | .inr (.inr (_,j)) => parity (j.val+1)

@[simp] lemma color_node (P : Pattern) (k : ℕ) (e : P.E) (i : Fin (k+1)) :
    color P k (node P k e i) = parity i.val := by
  unfold node
  split_ifs with h h'
  · simp [color,P.side_a,h]
  · simp [color,P.side_b,h']
  · change parity (i.val-1+1) = parity i.val
    congr 1; omega

/-- Pins have height zero; the height on a path starts at one and increases strictly. -/
private def height (P : Pattern) (k : ℕ) : P.PatchV k → ℕ
  | .inl u => if P.side u then k+1 else 1
  | .inr (.inl _) => 0
  | .inr (.inr (_,j)) => j.val+2

@[simp] private lemma height_node (P : Pattern) (k : ℕ) (e : P.E) (i : Fin (k+1)) :
    height P k (node P k e i) = i.val+1 := by
  unfold node
  split_ifs with h h'
  · simp [height,P.side_a,h]
  · simp [height,P.side_b,h']
  · change i.val-1+2 = i.val+1; omega

lemma node_injective (P : Pattern) (k : ℕ) (e : P.E) : Injective (node P k e) := by
  intro i j h
  apply Fin.ext
  simpa using congrArg (height P k) h

/-- Geographic endpoints: pin to old vertex, or position j to j+1. -/
def left (P : Pattern) (k : ℕ) : PatchE P k → P.PatchV k
  | .inl u => pin P k (P.side u)
  | .inr (e,j) => node P k e j.castSucc

def right (P : Pattern) (k : ℕ) : PatchE P k → P.PatchV k
  | .inl u => old u
  | .inr (e,j) => node P k e j.succ

private lemma increasing (P : Pattern) (k : ℕ) (z : PatchE P k) :
    height P k (left P k z) < height P k (right P k z) := by
  rcases z with u|⟨e,j⟩
  · simp [left,right,height]; split <;> omega
  · simp [left,right]

lemma color_right (P : Pattern) (k : ℕ) (z : PatchE P k) :
    color P k (right P k z) = !(color P k (left P k z)) := by
  rcases z with u|⟨e,j⟩
  · simp [right,left,color]
  · simp [right,left]

private lemma segment_inj {P : Pattern} {k : ℕ} {e f : P.E} {j l : Fin k}
    (ha : node P k e j.castSucc = node P k f l.castSucc)
    (hb : node P k e j.succ = node P k f l.succ) : (e,j) = (f,l) := by
  have h := congrArg (height P k) ha
  obtain rfl : j = l := Fin.ext (by simpa using h)
  suffices he : e = f by rw [he]
  have hj := j.isLt
  have hne : j.val ≠ k := by omega
  by_cases h₀ : j.val = 0
  · by_cases h₁ : j.val+1 = k
    · apply P.edge_inj; apply Prod.ext
      · simpa [node,h₀] using ha
      · simpa [node,h₁,show k ≠ 0 by omega] using hb
    · simpa [node,h₁] using hb
  · simpa [node,h₀,hne] using ha

private lemma raw_inj {P : Pattern} {k : ℕ} {z w : PatchE P k}
    (ha : left P k z = left P k w) (hb : right P k z = right P k w) : z = w := by
  rcases z with u|⟨e,j⟩ <;> rcases w with v|⟨f,l⟩
  · exact congrArg Sum.inl (Sum.inl.inj hb)
  · have := congrArg (height P k) ha; simp only [left,height_node,Fin.val_castSucc] at this; change 0 = _+1 at this; omega
  · have := congrArg (height P k) ha; simp only [left,height_node,Fin.val_castSucc] at this; change _+1 = 0 at this; omega
  · exact congrArg Sum.inr (segment_inj ha hb)

def orientedA (P : Pattern) (k : ℕ) (z : PatchE P k) :=
  if color P k (left P k z) then right P k z else left P k z

def orientedB (P : Pattern) (k : ℕ) (z : PatchE P k) :=
  if color P k (left P k z) then left P k z else right P k z

/-- The unmarked, oriented substitution pattern. -/
def patch (P : Pattern) (k : ℕ) : Pattern where
  V := P.PatchV k
  E := PatchE P k
  a := orientedA P k
  b := orientedB P k
  side := color P k
  side_a z := by cases h : color P k (left P k z) <;> simp [orientedA,h,color_right]
  side_b z := by cases h : color P k (left P k z) <;> simp [orientedB,h,color_right]
  edge_inj := by
    intro z w h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    cases hz : color P k (left P k z) <;> cases hw : color P k (left P k w) <;>
      simp only [orientedA,orientedB,hz,hw,Bool.false_eq_true,if_false,if_true] at ha hb
    · exact raw_inj ha hb
    · exact False.elim ((increasing P k z).not_gt (by rw [ha,hb]; exact increasing P k w))
    · exact False.elim ((increasing P k w).not_gt (by rw [←ha,←hb]; exact increasing P k z))
    · exact raw_inj hb ha

/-- The geographic endpoints span exactly the named edges, irrespective of orientation. -/
lemma patch_adj (P : Pattern) (k : ℕ) {u v : P.PatchV k} : (patch P k).graph.Adj u v ↔
    ∃ z, (u = left P k z ∧ v = right P k z) ∨ (v = left P k z ∧ u = right P k z) := by
  constructor <;> rintro ⟨z,h⟩ <;> refine ⟨z,?_⟩ <;>
    cases hz : color P k (left P k z) <;>
    simp [patch,orientedA,orientedB,hz] at h ⊢ <;> tauto

lemma patch_adj_raw (P : Pattern) (k : ℕ) (z : PatchE P k) :
    (patch P k).graph.Adj (left P k z) (right P k z) :=
  (patch_adj P k).2 ⟨z, Or.inl ⟨rfl,rfl⟩⟩

end E571.Construct
