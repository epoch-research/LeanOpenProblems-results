import Submission.Tile

/-!
# Stretching and anchoring a tile

Replace each edge by a path with `l` internal vertices. For each (original)
side with free vertices add an anchor, rooted, adjacent to all the old free
vertices on that side. In particular this operation is possible even with
`l = 0`.
-/
namespace Erdos571
open SimpleGraph Finset Function
open scoped Classical
noncomputable section

namespace Stretch

variable (P : Tile) (l : ℕ)

abbrev Anchor := {c : Bool // ∃ z, P.side (.inr z) = c}
abbrev Roots := P.R ⊕ Anchor P
abbrev FreeV := P.F ⊕ (P.E × Fin l)
abbrev Vertex := Roots P ⊕ FreeV P l
abbrev Edges := (P.E × Fin (l+1)) ⊕ P.F

def anchor (z : P.F) : Anchor P := ⟨P.side (.inr z),z,rfl⟩

def old : P.R ⊕ P.F → Vertex P l
  | .inl r => .inl (.inl r)
  | .inr z => .inr (.inl z)

def mid (e : P.E) (i : Fin l) : Vertex P l := .inr (.inr (e,i))

def port (e : P.E) (i : ℕ) : Vertex P l :=
  if hz : i = 0 then old P l (P.u e)
  else if hi : i ≤ l then mid P l e ⟨i-1,by omega⟩
  else old P l (P.v e)

@[simp] lemma pzero (e : P.E) : port P l e 0 = old P l (P.u e) := by simp [port]
@[simp] lemma plast (e : P.E) : port P l e (l+1) = old P l (P.v e) := by simp [port]

lemma inside (e : P.E) (i : ℕ) (hi : 0 < i) (hl : i ≤ l) :
    port P l e i = mid P l e ⟨i-1,by omega⟩ := by
  simp [port,hi.ne',hl]

@[simp] lemma pmid (e : P.E) (i : Fin l) : port P l e (i.val+1) = mid P l e i := by
  rw [inside P l e _ (by omega) i.isLt]
  rfl

lemma old_inj : Injective (old P l) := by
  rintro (x|x) (y|y) <;> simp [old]

lemma disjoint (x : P.R ⊕ P.F) (e : P.E) (i : Fin l) : old P l x ≠ mid P l e i := by
  cases x <;> simp [old,mid]

lemma exclusive {e d : P.E} {i j : ℕ} (hi : 0 < i) (hil : i ≤ l) (hjl : j ≤ l+1)
    (h : port P l e i = port P l d j) : e = d ∧ i = j := by
  rw [inside P l e i hi hil] at h
  by_cases hj : j = 0
  · rw [hj, pzero] at h; exact (disjoint P l _ _ _ h.symm).elim
  by_cases he : j = l+1
  · rw [he, plast] at h; exact (disjoint P l _ _ _ h.symm).elim
  rw [inside P l d j (by omega) (by omega)] at h
  have hc := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))
  exact ⟨hc.1,by have : i-1 = j-1 := congrArg Fin.val hc.2; omega⟩

lemma port_inj (e : P.E) {i j : ℕ} (hi : i ≤ l+1) (hj : j ≤ l+1)
    (h : port P l e i = port P l e j) : i = j := by
  by_cases h1 : 0 < i ∧ i ≤ l
  · exact (exclusive P l h1.1 h1.2 hj h).2
  by_cases h2 : 0 < j ∧ j ≤ l
  · exact (exclusive P l h2.1 h2.2 hi h.symm).2.symm
  have hu : old P l (P.u e) ≠ old P l (P.v e) := fun eq =>
    P.cross e (congrArg _ (old_inj P l eq))
  rcases (show i = 0 ∨ i = l+1 by omega) with rfl|rfl <;>
    rcases (show j = 0 ∨ j = l+1 by omega) with rfl|rfl <;> simp_all only [pzero,plast] ; tauto

lemma miss_anchor (e : P.E) (i : ℕ) (c : Anchor P) : port P l e i ≠ .inl (.inr c) := by
  have h (x) : old P l x ≠ .inl (.inr c) := by cases x <;> simp [old]
  unfold port
  split
  · exact h _
  split
  · simp [mid]
  exact h _

def left : Edges P l → Vertex P l
  | .inl (e,i) => port P l e i
  | .inr z => .inl (.inr (anchor P z))

def right : Edges P l → Vertex P l
  | .inl (e,i) => port P l e (i.val+1)
  | .inr z => old P l (.inr z)

lemma along_uniq (e d : P.E) (i j : Fin (l+1))
    (h : Same (port P l e i) (port P l e (i.val+1))
      (port P l d j) (port P l d (j.val+1))) : e = d ∧ i = j := by
  by_cases hz : l = 0
  · subst l
    have i0 : i.val = 0 := by omega
    have j0 : j.val = 0 := by omega
    rw [i0,j0,pzero,pzero,plast,plast] at h
    exact ⟨P.uniq _ _ (Same.of_map (old_inj P 0) h),Fin.ext (i0.trans j0.symm)⟩
  have he : e = d := by
    by_cases iz : 0 < i.val
    · rcases h with ⟨h,_⟩|⟨h,_⟩
      · exact (exclusive P l iz (by omega) (by omega) h).1
      · exact (exclusive P l iz (by omega) (by omega) h).1
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · exact (exclusive P l (by omega) (by omega) (by omega) h).1
    · exact (exclusive P l (by omega) (by omega) (by omega) h).1
  subst d
  refine ⟨rfl,Fin.ext ?_⟩
  rcases h with ⟨h,_⟩|⟨h,h'⟩
  · exact port_inj P l _ (by omega) (by omega) h
  · have e1 := port_inj P l _ (by omega) (by omega) h
    have e2 := port_inj P l _ (by omega) (by omega) h'
    omega

lemma unique (x y : Edges P l) (h : Same (left P l x) (right P l x) (left P l y) (right P l y)) :
    x = y := by
  rcases x with ⟨e,i⟩|x <;> rcases y with ⟨d,j⟩|y
  · exact congrArg Sum.inl (Prod.ext (along_uniq P l e d i j h).1 (along_uniq P l e d i j h).2)
  · rcases h with ⟨h,_⟩|⟨_,h⟩
    · exact (miss_anchor P l e i _ h).elim
    · exact (miss_anchor P l e (i.val+1) _ h).elim
  · rcases h with ⟨h,_⟩|⟨h,_⟩
    · exact (miss_anchor P l d j _ h.symm).elim
    · exact (miss_anchor P l d (j.val+1) _ h.symm).elim
  · simp [Same,left,right,old] at h
    exact congrArg Sum.inr h.2

lemma has_free (x : Edges P l) :
    ∃ z, left P l x = .inr z ∨ right P l x = .inr z := by
  rcases x with ⟨e,i⟩|x
  · change ∃ z, port P l e i.val = .inr z ∨ port P l e (i.val+1) = .inr z
    by_cases iz : 0 < i.val
    · rw [inside P l e _ iz (by omega)]
      exact ⟨_,Or.inl rfl⟩
    rw [show i.val = 0 by omega]
    by_cases hl : l = 0
    · subst l
      rw [pzero,plast]
      obtain ⟨z,h|h⟩ := P.free e
      · rw [h]; exact ⟨.inl z,Or.inl rfl⟩
      · rw [h]; exact ⟨.inl z,Or.inr rfl⟩
    rw [inside P l e (0+1) (by omega) (by omega)]
    exact ⟨_,Or.inr rfl⟩
  · exact ⟨.inl x,Or.inr rfl⟩

/-- Alternate the color every step. The old sides coalesce for even path length. -/
def alt : ℕ → Bool
  | 0 => false
  | n+1 => !alt n

def phase (c : Bool) := c && alt (l+1)

def side : Vertex P l → Bool
  | .inl (.inl r) => phase l (P.side (.inl r))
  | .inl (.inr c) => !phase l c.val
  | .inr (.inl z) => phase l (P.side (.inr z))
  | .inr (.inr (e,i)) => xor (phase l (P.side (P.u e))) (alt (i.val+1))

lemma side_old (x) : side P l (old P l x) = phase l (P.side x) := by cases x <;> rfl

lemma side_port (e : P.E) (i : ℕ) (hi : i ≤ l+1) :
    side P l (port P l e i) = xor (phase l (P.side (P.u e))) (alt i) := by
  by_cases hz : i = 0
  · subst i; simp [side_old,alt]
  by_cases he : i = l+1
  · subst i
    rw [plast,side_old,Bool.eq_not_of_ne (P.cross e)]
    unfold phase
    cases P.side (P.v e) <;> cases alt (l+1) <;> rfl
  rw [inside P l e i (by omega) (by omega)]
  change xor _ (alt (i-1+1)) = _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]

lemma cross (x : Edges P l) : side P l (left P l x) ≠ side P l (right P l x) := by
  rcases x with ⟨e,i⟩|x
  · simp only [left,right]
    rw [side_port _ _ _ _ i.isLt.le,side_port _ _ _ _ (by omega),alt]
    cases phase l (P.side (P.u e)) <;> cases alt i.val <;> decide
  · change (!phase l (P.side (.inr x))) ≠ phase l (P.side (.inr x))
    cases phase l (P.side (.inr x)) <;> decide

lemma rigid (c : Vertex P l → Bool) (hc : ∀ e, c (left P l e) = c (right P l e)) :
    ∀ x y, c x = c y := by
  have along (e : P.E) (i : ℕ) (hi : i ≤ l+1) :
      c (old P l (P.u e)) = c (port P l e i) := by
    induction i with
    | zero => rw [pzero]
    | succ i ih =>
      exact (ih (by omega)).trans (hc (.inl (e,⟨i,hi⟩)))
  have h0 (e : P.E) : (c ∘ old P l) (P.u e) = (c ∘ old P l) (P.v e) := by
    simpa using along e (l+1) le_rfl
  have hub (x) : c (old P l x) = c (old P l (.inl P.root)) :=
    P.rigid _ h0 x (.inl P.root)
  have every (x : Vertex P l) : c x = c (old P l (.inl P.root)) := by
    rcases x with (r | ⟨b,z,hz⟩) | (x | ⟨e,i⟩)
    · exact hub (.inl r)
    · subst b
      exact (hc (.inr z)).trans (hub (.inr z))
    · exact hub (.inr x)
    · have he := along e (i.val+1) (by omega)
      rw [pmid] at he
      exact he.symm.trans (hub (P.u e))
  exact fun x y => (every x).trans (every y).symm

end Stretch

namespace Tile

open Stretch

def stretch (P : Tile) (l : ℕ) : Tile where
  R := Roots P
  F := FreeV P l
  E := Edges P l
  root := .inl P.root
  u := left P l
  v := right P l
  side := Stretch.side P l
  cross := Stretch.cross P l
  free := has_free P l
  uniq := unique P l
  rigid := Stretch.rigid P l

@[simp] theorem a_stretch (P : Tile) (l : ℕ) :
    (P.stretch l).a = P.a + P.b*l := by
  change Fintype.card (P.F ⊕ (P.E × Fin l)) = _
  rw [Fintype.card_sum, Fintype.card_prod,Fintype.card_fin]

@[simp] theorem b_stretch (P : Tile) (l : ℕ) :
    (P.stretch l).b = P.b*(l+1) + P.a := by
  change Fintype.card ((P.E × Fin (l+1)) ⊕ P.F) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

end Tile
end
end Erdos571
