import Submission.Upper.Anchored.Trees

/-! # Quotient/remainder layout of the replacement paths -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths

namespace Blocks

variable {V : Type*} [Fintype V] {J : SimpleGraph V} {c : J.Coloring (Fin 2)}
    {m q ell r : ℕ}

/-- Fixed vertices are the anchors, old vertices, link junctions and remainder
legs. The other vertices are exactly the interiors of the length-`ell` links. -/
def Fixed (q ell : ℕ) : BmVertex J c m → Prop
  | .inl _ => True
  | .inr (.inl (_, i)) => q * ell ≤ i.val + 1 ∨ (i.val + 1) % ell = 0
  | .inr (.inr _) => True

noncomputable def fixed (J : SimpleGraph V) (c : J.Coloring (Fin 2)) (m q ell : ℕ) :
    Finset (BmVertex J c m) := Finset.univ.filter (Fixed q ell)

@[simp] theorem mem_fixed (a : BmVertex J c m) :
    a ∈ fixed J c m q ell ↔ Fixed q ell a := by simp [fixed]

@[simp] theorem old_fixed (v : V) : oldVertex v ∈ fixed J c m q ell := by simp [Fixed]
@[simp] theorem anchor_fixed (a : Fin 2) : anchorVertex a ∈ fixed J c m q ell := by simp [Fixed]

theorem path_fixed_iff (hm : 1 ≤ m) (hql : q * ell ≤ m) (e : OrientedEdge J c)
    (i : Fin ((m - 1) + 2)) :
    pathVertex e i ∈ fixed J c m q ell ↔ q * ell ≤ i.val ∨ i.val % ell = 0 := by
  rw [mem_fixed]
  unfold pathVertex
  split_ifs with h0 hl
  · simp [Fixed, h0]
  · have hm' : m - 1 + 1 = m := by omega
    simp [Fixed, hl, hm', hql]
  · simp only [Fixed]
    have hi : i.val - 1 + 1 = i.val := by omega
    simp only [hi]

/-- The `j`th auxiliary link is the block of positions `j*ell,...,(j+1)*ell`. -/
def link (hm : 1 ≤ m) (hql : q * ell ≤ m)
    (ej : OrientedEdge J c × Fin q) (i : Fin (ell + 1)) : BmVertex J c m :=
  pathVertex ej.1 ⟨ej.2.val * ell + i.val, by
    have hmul := Nat.mul_le_mul_right ell (show ej.2.val + 1 ≤ q by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hmul
    have hi := i.isLt
    omega⟩

theorem link_start_fixed (hm : 1 ≤ m) (hql : q * ell ≤ m)
    (ej : OrientedEdge J c × Fin q) : link hm hql ej 0 ∈ fixed J c m q ell := by
  rw [link, path_fixed_iff hm hql]
  right
  simp

theorem link_finish_fixed (hm : 1 ≤ m) (hql : q * ell ≤ m)
    (ej : OrientedEdge J c × Fin q) : link hm hql ej (Fin.last ell) ∈ fixed J c m q ell := by
  rw [link, path_fixed_iff hm hql]
  right
  simp [Nat.add_mod]

theorem block_unique {j j' a a' : ℕ} (he : 0 < ell) (ha : a < ell) (ha' : a' < ell)
    (h : j * ell + a = j' * ell + a') : j = j' ∧ a = a' := by
  have haa : a = a' := by
    have hh := congrArg (fun n => n % ell) h
    simpa only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt ha'] using hh
  subst a'
  have hjj : j = j' := Nat.eq_of_mul_eq_mul_right he (Nat.add_right_cancel h)
  exact ⟨hjj, rfl⟩

theorem link_interior_not_fixed (hm : 1 ≤ m) (hql : q * ell ≤ m)
    (ej : OrientedEdge J c × Fin q) (i : Fin (ell - 1)) :
    link hm hql ej ⟨i.val + 1, by omega⟩ ∉ fixed J c m q ell := by
  rw [link, path_fixed_iff hm hql]
  have hi : i.val + 1 < ell := by omega
  have hmul := Nat.mul_le_mul_right ell (show ej.2.val + 1 ≤ q by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt hi]
  omega

theorem link_interior_injective (hm : 1 ≤ m) (hql : q * ell ≤ m) (he : 0 < ell) :
    Function.Injective (fun ei : (OrientedEdge J c × Fin q) × Fin (ell - 1) =>
      link hm hql ei.1 ⟨ei.2.val + 1, by omega⟩) := by
  rintro ⟨⟨e, j⟩, i⟩ ⟨⟨e', j'⟩, i'⟩ h
  have hcoord := congrArg pathCoordinate h
  simp only [link, pathCoordinate_pathVertex] at hcoord
  obtain ⟨hjj, hii⟩ := block_unique he (by omega : i.val + 1 < ell)
    (by omega : i'.val + 1 < ell) hcoord
  have hee : e = e' := by
    apply pathVertex_eq_internal_edge (by dsimp; omega) _ h
    have hmul := Nat.mul_le_mul_right ell (show j.val + 1 ≤ q by omega)
    simp only [Nat.add_mul, Nat.one_mul] at hmul
    dsimp
    omega
  have hj : j = j' := Fin.ext hjj
  have hi : i = i' := Fin.ext (by omega)
  subst e'; subst j'; subst i'; rfl

theorem div_lt_q (he : 0 < ell) {k : ℕ} (hk : k < q * ell) : k / ell < q := by
  apply (Nat.div_lt_iff_lt_mul he).mpr
  simpa only [Nat.mul_comm] using hk

theorem link_cover (hm : 1 ≤ m) (hql : q * ell ≤ m) (he : 0 < ell)
    (a : BmVertex J c m) (ha : a ∉ fixed J c m q ell) :
    ∃ (ej : OrientedEdge J c × Fin q) (i : Fin (ell - 1)),
      link hm hql ej ⟨i.val + 1, by omega⟩ = a := by
  rcases a with v | (⟨e, i⟩ | a)
  · exact False.elim (ha (old_fixed v))
  · have h := ha
    simp only [mem_fixed, Fixed, not_or, not_le] at h
    let j : Fin q := ⟨(i.val + 1) / ell, div_lt_q he h.1⟩
    let t : Fin (ell - 1) := ⟨(i.val + 1) % ell - 1, by have := Nat.mod_lt (i.val + 1) he; omega⟩
    refine ⟨(e, j), t, ?_⟩
    have hnum : j.val * ell + (t.val + 1) = i.val + 1 := by
      have hmod := Nat.mod_add_div (i.val + 1) ell
      rw [Nat.mul_comm ell] at hmod
      dsimp [j, t]
      have hmpos : 0 < (i.val + 1) % ell := by omega
      omega
    unfold link
    have hidx : (⟨j.val * ell + (t.val + 1), by
        have hmul := Nat.mul_le_mul_right ell (show j.val + 1 ≤ q by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hmul
        omega⟩ : Fin ((m - 1) + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext hnum
    rw [hidx]
    exact pathVertex_inner e i
  · exact False.elim (ha (anchor_fixed a))

theorem link_edges (hm : 1 ≤ m) (hql : q * ell ≤ m) (he : 0 < ell)
    (a b : BmVertex J c m) (hab : (Bm J c m).Adj a b) :
    (a ∈ fixed J c m q ell ∧ b ∈ fixed J c m q ell) ∨
      ∃ (ej : OrientedEdge J c × Fin q) (i : Fin ell),
        (link hm hql ej i.castSucc = a ∧ link hm hql ej i.succ = b) ∨
        (link hm hql ej i.castSucc = b ∧ link hm hql ej i.succ = a) := by
  have hpath (e : OrientedEdge J c) (i : Fin ((m - 1) + 1)) :
      (pathVertex e i.castSucc ∈ fixed J c m q ell ∧
        pathVertex e i.succ ∈ fixed J c m q ell) ∨
      ∃ (ej : OrientedEdge J c × Fin q) (t : Fin ell),
        link hm hql ej t.castSucc = pathVertex e i.castSucc ∧
        link hm hql ej t.succ = pathVertex e i.succ := by
    by_cases hi : q * ell ≤ i.val
    · left
      constructor <;> rw [path_fixed_iff hm hql] <;> left <;> dsimp <;> omega
    · right
      let j : Fin q := ⟨i.val / ell, div_lt_q he (by omega)⟩
      let t : Fin ell := ⟨i.val % ell, Nat.mod_lt _ he⟩
      have hnum : j.val * ell + t.val = i.val := by
        dsimp [j, t]
        have hh := Nat.mod_add_div i.val ell
        rw [Nat.mul_comm ell] at hh
        omega
      refine ⟨(e, j), t, ?_, ?_⟩
      · unfold link
        congr 1
        exact Fin.ext hnum
      · unfold link
        congr 1
        apply Fin.ext
        dsimp
        omega
  rcases (Bm_adj_iff a b).mp hab with ⟨e, i, h | h⟩ | ⟨v, h | h⟩
  · rcases h with ⟨rfl, rfl⟩
    rcases hpath e i with h | ⟨ej, t, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨ej, t, Or.inl h⟩
  · rcases h with ⟨rfl, rfl⟩
    rcases hpath e i with h | ⟨ej, t, h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨ej, t, Or.inr h⟩
  · rcases h with ⟨rfl, rfl⟩
    exact Or.inl ⟨old_fixed v, anchor_fixed (c v)⟩
  · rcases h with ⟨rfl, rfl⟩
    exact Or.inl ⟨anchor_fixed (c v), old_fixed v⟩

/-- The layout works uniformly for zero and nonzero remainders. -/
noncomputable def layout (hm : 1 ≤ m) (hql : q * ell ≤ m) (he : 0 < ell) :
    LinkLayout (Bm J c m) ell (OrientedEdge J c × Fin q) where
  fixed := fixed J c m q ell
  link := link hm hql
  start_fixed := link_start_fixed hm hql
  finish_fixed := link_finish_fixed hm hql
  interior_not_fixed := link_interior_not_fixed hm hql
  interior_injective := link_interior_injective hm hql he
  cover := link_cover hm hql he
  edges := link_edges hm hql he

end Blocks
end Erdos571Proof.Anchored
