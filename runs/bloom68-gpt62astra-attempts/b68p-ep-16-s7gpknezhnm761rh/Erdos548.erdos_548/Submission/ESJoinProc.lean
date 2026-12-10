import Submission.ESBase

/-! Gluing two processes while forbidding collisions of real labels across them.
`pushSlot` first couples a single slot to a whole process by applying `CellLaw`
recursively. `joinLaw_of_cell` then iterates this over the slots of the other process. -/

namespace ES

variable {V : Type} [Fintype V]

/-- Assemble a process from a root and its continuations. -/
private def withTails (m : ℚ) (d : V → Proc V) : Proc V
  | [] => m
  | x :: xs => d x xs

private theorem entry_le_mass {m : ℚ} {p : V → ℚ} (hp : Cap m p) (x : V) : p x ≤ m :=
  (Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)).trans hp.2.1

/-- In particular, a positive full history must have a positive root. -/
private theorem end_le_root {n : ℕ} {a : Proc V} (ha : Valid n a)
    (xs : List V) (hx : xs.length = n) : a xs ≤ a [] := by
  induction xs generalizing n a with
  | nil => exact le_rfl
  | cons x xs ih =>
    subst n
    exact (ih (a := tail a x) (ha.2 x) rfl).trans (entry_le_mass ha.1 x)

/-- Push one left slot through a right process. The component indexed by `x`
starts with `p x`, and all its surviving full histories avoid `x`. -/
private theorem pushSlot (hc : CellLaw V) (l : ℕ) (b : Proc V) (p : V → ℚ)
    (hb : Valid l b) (hp : Cap (b []) p) :
    ∃ bx : V → Proc V, (∀ x, Valid l (bx x)) ∧ (∀ x, bx x [] = p x) ∧
      (∑ x, p x) + total l b - b [] ≤ ∑ x, total l (bx x) ∧
      ∀ x (ys : List V), ys.length = l → 0 < bx x ys → 0 < b ys ∧ x ∉ ys := by
  classical
  induction l generalizing b p with
  | zero =>
    refine ⟨fun x _ => p x, hp.1, fun _ => rfl, ?_, ?_⟩
    · simp [total]
    · intro x ys hlen hpos
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      exact ⟨hpos.trans_le (entry_le_mass hp x), by simp⟩
  | succ j ih =>
    obtain ⟨J, hrow, hcol, hdiag, hcell⟩ := hc (b []) p (fun y => b [y]) hp hb.1
    choose d hdv hdr hdm hds using fun y => ih (tail b y) (fun x => J x y) (hb.2 y) (hcol y)
    let bx (x : V) : Proc V := withTails (p x) (fun y => d y x)
    refine ⟨bx, ?_, fun _ => rfl, ?_, ?_⟩
    · intro x
      refine ⟨?_, fun y => hdv y x⟩
      change Cap (p x) (fun y => d y x [])
      simpa only [hdr] using hrow x
    · have hj : (∑ x, p x) + (∑ y, tail b y []) - b [] ≤ ∑ y, ∑ x, J x y :=
        hcell.trans_eq Finset.sum_comm
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hdm y)
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
      change (∑ x, p x) + (∑ y, total j (tail b y)) - b [] ≤ ∑ x, ∑ y, total j (d y x)
      rw [Finset.sum_comm (f := fun x y => total j (d y x))]
      linarith only [hj, hsum]
    · intro x ys hlen hpos
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        have hylen : ys.length = j := Nat.succ.inj hlen
        change 0 < d y x ys at hpos
        obtain ⟨hby, havoid⟩ := hds y x ys hylen hpos
        have hJ : 0 < J x y := hdr y x ▸ hpos.trans_le (end_le_root (hdv y x) ys hylen)
        have hne : x ≠ y := by
          rintro rfl
          simp [hdiag] at hJ
        exact ⟨hby, fun hm => (List.mem_cons.mp hm).elim hne havoid⟩

/-- Iterate the one-slot construction from the front of the left process. -/
theorem joinLaw_of_cell {V : Type} [Fintype V] (hc : CellLaw V) : JoinLaw V := by
  classical
  intro n
  induction n with
  | zero =>
    intro l a b _ hb hroot
    rw [Nat.zero_add]
    refine ⟨b, hb, ?_, ?_, ?_⟩
    · intro xs hx
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx)
      exact hroot.symm
    · simp [total]
    · intro xs ys hx hy hpos
      obtain rfl := List.eq_nil_of_length_eq_zero hx
      change 0 < b ys at hpos
      have hbr := hpos.trans_le (end_le_root hb ys hy)
      exact ⟨hbr.trans_eq hroot.symm, hpos, by simp⟩
  | succ n ih =>
    intro l a b ha hb hroot
    rw [Nat.succ_add]
    have hp : Cap (b []) (fun x => a [x]) := hroot ▸ ha.1
    obtain ⟨bx, hbv, hbr, hbm, hbs⟩ := pushSlot hc l b (fun x => a [x]) hb hp
    choose d hdv hdp hdm hds using fun x =>
      ih l (tail a x) (bx x) (ha.2 x) (hbv x) (hbr x).symm
    refine ⟨withTails (a []) d, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, hdv⟩
      change Cap (a []) (fun x => d x [])
      have hr (x : V) : d x [] = a [x] := hdp x [] (by simp)
      simpa only [hr] using ha.1
    · intro xs hx
      cases xs with
      | nil => rfl
      | cons x xs => exact hdp x xs (Nat.le_of_succ_le_succ hx)
    · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hdm x)
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
      change (∑ x, tail a x []) + total l b - b [] ≤ ∑ x, total l (bx x) at hbm
      change (∑ x, total n (tail a x)) + total l b - a [] ≤ ∑ x, total (n + l) (d x)
      linarith only [hsum, hbm, hroot]
    · intro xs ys hx hy hpos
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        obtain ⟨hax, hbx, hdis⟩ := hds x xs ys (Nat.succ.inj hx) hy hpos
        obtain ⟨hby, havoid⟩ := hbs x ys hy hbx
        exact ⟨hax, hby, List.disjoint_cons_left.mpr ⟨havoid, hdis⟩⟩

end ES
