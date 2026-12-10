import Submission.Hexagon.Geometry

/-! The spiral conditions on position indices. -/
set_option autoImplicit true

open EuclideanGeometry Erdos107.Small
namespace Hexshort

/-- The pair of order conditions used by the CNF, on the position indices. -/
structure Normal {n : ℕ} (v : Fin n → ℝ²) : Prop where
  edge : ∀ i j k, i.val+1 = j.val → j < k → 0 < turn (v i) (v j) (v k)
  tr : ∀ i x y z, i < x → i < y → i < z →
    0 < turn (v i) (v x) (v y) → 0 < turn (v i) (v y) (v z) → 0 < turn (v i) (v x) (v z)

private theorem list_normal {α : Type*} {p : α → ℝ²} {L : List α} (h : Spiral p L) :
    Normal (fun i => p (L.get i)) := by
  induction h with
  | nil => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | cons a l edge tr _ ih =>
    constructor
    · intro i j k e hjk
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr (show j ≠ 0 by intro h; subst j; simp at e)
      obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hjk).ne'
      cases i using Fin.cases with
      | zero =>
        cases l with
        | nil => exact j.elim0
        | cons b r =>
          have ej : j = 0 := Fin.ext (by simpa using e.symm)
          subst j
          obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr (Fin.succ_lt_succ_iff.mp hjk).ne'
          exact edge _ (List.get_mem r k)
      | succ i => exact ih.edge i j k (by simpa [Fin.val_succ] using e) (Fin.succ_lt_succ_iff.mp hjk)
    · intro i x y z hx hy hz
      obtain ⟨x,rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hx).ne'
      obtain ⟨y,rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hy).ne'
      obtain ⟨z,rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hz).ne'
      cases i using Fin.cases with
      | zero => exact tr _ (List.get_mem l x) _ (List.get_mem l y) _ (List.get_mem l z)
      | succ i => exact ih.tr i x y z (Fin.succ_lt_succ_iff.mp hx) (Fin.succ_lt_succ_iff.mp hy) (Fin.succ_lt_succ_iff.mp hz)

/-- Position-indexed interface to the spiral. -/
theorem normal_enumerate {N : ℕ} {P : Finset ℝ²} (hc : P.card = N+1) (hg : NonTrilinear (P : Set ℝ²)) :
    ∃ v : Fin (N+1) → ℝ², (∀ i, v i ∈ P) ∧ Normal v ∧
      ∀ a b c, a ≠ b → b ≠ c → a ≠ c → turn (v a) (v b) (v c) ≠ 0 := by
  classical
  obtain ⟨p,L,hm,hz,nd,eq,ord⟩ := spiral_enumerate hc hg
  have len : L.length = N+1 := by rw [← List.toFinset_card_of_nodup nd,eq]; simp
  let e : Fin (N+1) → Fin L.length := Fin.cast len.symm
  let v (i : Fin (N+1)) := p (L.get (e i))
  have inj : Function.Injective (fun i => L.get (e i)) := (List.nodup_iff_injective_get.mp nd).comp (Fin.cast_injective _)
  have g := list_normal ord
  exact ⟨v,fun _ => hm _,⟨fun i j k h hh => g.edge (e i) (e j) (e k) h hh,
    fun i x y z => g.tr (e i) (e x) (e y) (e z)⟩,fun a b c ab bc ac => hz _ _ _ (inj.ne ab) (inj.ne bc) (inj.ne ac)⟩

end Hexshort
