import Submission.Defs

/-! Splitting and rotating labelled cycles. The two arms have the *same* orientation
from their common initial vertex to their common terminal vertex. -/

namespace Erdos571
namespace Resampling

variable {X : Type} {G : SimpleGraph X} {k : ℕ}

/-- A single arm, with its endpoints specified. -/
abbrev Arm (G : SimpleGraph X) (k : ℕ) (ab : X × X) :=
  {w : WalkSeq G (k+1) // w.val 0 = ab.1 ∧ w.val (Fin.last (k+1)) = ab.2}

abbrev ArmPair (G : SimpleGraph X) (k : ℕ) (ab : X × X) := Arm G k ab × Arm G k ab

def front (i : Fin (k+2)) : CycIdx k := ⟨i.val, by have := i.isLt; omega⟩
def back (i : Fin (k+2)) : CycIdx k := - front i

@[simp] theorem front_val (i : Fin (k+2)) : (front i).val = i.val := rfl
@[simp] theorem front_zero : front (0 : Fin (k+2)) = 0 := by apply Fin.ext; rfl
@[simp] theorem back_zero : back (0 : Fin (k+2)) = 0 := by simp [back]

theorem back_val {i : Fin (k+2)} (hi : 0 < i.val) : (back i).val = 2*(k+1)-i.val := by
  rw [back, Fin.val_neg', front_val, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem back_last : back (Fin.last (k+1)) = front (Fin.last (k+1)) := by
  apply Fin.ext
  rw [back_val (by simp), front_val, Fin.val_last]; omega

theorem front_step (j : Fin (k+1)) : front j.castSucc + 1 = front j.succ := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by simp; omega)]; rfl

theorem back_step (j : Fin (k+1)) : back j.succ + 1 = back j.castSucc := by
  rw [back, ← front_step, back]; abel

/-- The directed cyclic edges consist of the forward steps on the front arm and
backward steps on the back arm. -/
theorem edge_cases (i : CycIdx k) :
    (∃ j : Fin (k+1), i = front j.castSucc) ∨ (∃ j : Fin (k+1), i = back j.succ) := by
  by_cases h : i.val < k+1
  · exact Or.inl ⟨⟨i.val,h⟩, Fin.ext rfl⟩
  · have hi := i.isLt
    let j : Fin (k+1) := ⟨2*(k+1)-1-i.val, by omega⟩
    refine Or.inr ⟨j, Fin.ext ?_⟩
    rw [back_val (by simp), Fin.val_succ]
    dsimp [j, CycIdx] at *; omega

/-- Vertex at an interior position of a walk. -/
def mid (i : Fin k) : Fin (k+2) := ⟨i.val+1, by have := i.isLt; omega⟩

theorem front_mid_ne_back_mid (i j : Fin k) : front (mid i) ≠ back (mid j) := by
  intro h
  have hv := congrArg Fin.val h
  rw [front_val, back_val (by simp [mid])] at hv
  dsimp [mid] at hv; have := i.isLt; have := j.isLt; omega

variable {ab : X × X}

private def joinFn (p : ArmPair G k ab) (i : CycIdx k) : X :=
  if h : i.val ≤ k+1 then p.1.val.val ⟨i.val, by omega⟩ else
    p.2.val.val ⟨2*(k+1)-i.val, by omega⟩

private theorem joinFn_front (p : ArmPair G k ab) (j : Fin (k+2)) :
    joinFn p (front j) = p.1.val.val j := by
  rw [joinFn, dif_pos (by have := j.isLt; change j.val ≤ k+1; omega)]
  rfl

private theorem joinFn_back (p : ArmPair G k ab) (j : Fin (k+2)) :
    joinFn p (back j) = p.2.val.val j := by
  by_cases h0 : j = 0
  · subst j
    rw [back_zero, ← front_zero, joinFn_front, p.1.property.1, p.2.property.1]
  by_cases he : j = Fin.last (k+1)
  · subst j
    rw [back_last, joinFn_front, p.1.property.2, p.2.property.2]
  have hj := j.isLt
  have hj0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hje : j.val ≠ k+1 := fun h => he (Fin.ext h)
  have hv := back_val (i := j) (by omega)
  rw [joinFn, dif_neg (by omega)]
  apply congrArg p.2.val.val; apply Fin.ext; dsimp; omega

/-- Join an ordered pair of arms, traversing the second one backwards. -/
def join (p : ArmPair G k ab) : CycSeq G k :=
  ⟨joinFn p, by
    intro i
    rcases edge_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [front_step, joinFn_front, joinFn_front]; exact p.1.val.property j
    · rw [back_step, joinFn_back, joinFn_back]; exact (p.2.val.property j).symm⟩

@[simp] theorem join_front (p : ArmPair G k ab) (i : Fin (k+2)) :
    (join p).val (front i) = p.1.val.val i := joinFn_front ..
@[simp] theorem join_back (p : ArmPair G k ab) (i : Fin (k+2)) :
    (join p).val (back i) = p.2.val.val i := joinFn_back ..

def ends (z : CycSeq G k) : X × X := (z.val 0, z.val (front (Fin.last (k+1))))

@[simp] theorem ends_join (p : ArmPair G k ab) : ends (join p) = ab := by
  apply Prod.ext
  · change (join p).val (front 0) = ab.1
    rw [join_front, p.1.property.1]
  · exact (join_front p _).trans p.1.property.2

private def split (z : CycSeq G k) : ArmPair G k (ends z) :=
  (⟨⟨fun i => z.val (front i), fun j => by simpa only [front_step] using z.property (front j.castSucc)⟩,
    congrArg z.val front_zero, rfl⟩,
   ⟨⟨fun i => z.val (back i), fun j => by simpa only [back_step] using (z.property (back j.succ)).symm⟩,
    congrArg z.val back_zero, congrArg z.val back_last⟩)

/-- Bijection of endpoint-indexed arm pairs with labelled cycles (not cycles modulo rotation). -/
noncomputable def pairEquiv (G : SimpleGraph X) (k : ℕ) :
    (Σ ab : X × X, ArmPair G k ab) ≃ CycSeq G k :=
  Equiv.ofBijective (fun p => join p.2) ⟨by
    rintro ⟨ab,p⟩ ⟨cd,q⟩ (h : join p = join q)
    have he : ab = cd := by simpa only [ends_join] using congrArg ends h
    subst cd
    suffices hp : p = q from congrArg (Sigma.mk ab) hp
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext; funext i
      simpa only [join_front] using congrArg (fun z : CycSeq G k => z.val (front i)) h
    · apply Subtype.ext; apply Subtype.ext; funext i
      simpa only [join_back] using congrArg (fun z : CycSeq G k => z.val (back i)) h,
  by
    intro z
    refine ⟨⟨ends z, split z⟩, Subtype.ext ?_⟩
    funext i
    change (join (split z)).val i = z.val i
    rcases edge_cases i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact join_front (split z) _
    · exact join_back (split z) _⟩

/-- A change of cyclic origin is a permutation. -/
def shift (t : CycIdx k) (z : CycSeq G k) : CycSeq G k :=
  ⟨fun i => z.val (t+i), fun i => by simpa only [← add_assoc] using z.property (t+i)⟩

def rotate (t : CycIdx k) : CycSeq G k ≃ CycSeq G k where
  toFun := shift t
  invFun := shift (-t)
  left_inv z := by apply Subtype.ext; funext i; simp [shift, ← add_assoc]
  right_inv z := by apply Subtype.ext; funext i; simp [shift, ← add_assoc]

def firstMid (hk : 0 < k) : Fin k := ⟨0,hk⟩
def lastMid (hk : 0 < k) : Fin k := ⟨k-1, by omega⟩

/-- After one step of rotation, the opposite vertices are the first interior of the
first arm and last interior of the second arm. -/
theorem ends_rotate_join (hk : 0 < k) (p : ArmPair G k ab) :
    ends (rotate 1 (join p)) =
      (p.1.val.val (mid (firstMid hk)), p.2.val.val (mid (lastMid hk))) := by
  have hf : (1 : CycIdx k) = front (mid (firstMid hk)) := by
    apply Fin.ext; rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]; rfl
  have hb : 1 + front (Fin.last (k+1)) = back (mid (lastMid hk)) := by
    apply Fin.ext
    rw [add_comm (1 : CycIdx k) (front _), Fin.val_add_one_of_lt' (by simp; omega), front_val, Fin.val_last,
      back_val (by simp [mid])]
    dsimp [mid,lastMid]; omega
  change ((join p).val (1+0), (join p).val (1+front (Fin.last (k+1)))) = _
  rw [add_zero]
  exact Prod.ext ((congrArg (join p).val hf).trans (join_front p _))
    ((congrArg (join p).val hb).trans (join_back p _))

open scoped Classical in
/-- Fiberwise counting of any event on labelled cycles. -/
theorem sum_pair_event [Fintype X] (G : SimpleGraph X) (k : ℕ) (P : CycSeq G k → Prop) :
    (∑ ab : X × X, Fintype.card {p : ArmPair G k ab // P (join p)}) =
      Fintype.card {z : CycSeq G k // P z} := by
  let e : (Σ ab : X × X, {p : ArmPair G k ab // P (join p)}) ≃
      {b : Σ ab : X × X, ArmPair G k ab // P (join b.2)} :=
    { toFun := fun ⟨ab, p, hp⟩ => ⟨⟨ab,p⟩,hp⟩
      invFun := fun ⟨⟨ab,p⟩,hp⟩ => ⟨ab,p,hp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (e.trans ((pairEquiv G k).subtypeEquiv (fun _ => Iff.rfl)))

end Resampling

/-- The squared path-count moment counts ordered labelled closed walks. -/
theorem cyc_card_eq_moment {X : Type} [Fintype X] (G : SimpleGraph X) (k : ℕ) :
    Fintype.card (CycSeq G k) = moment G (k+1) := by
  classical
  rw [← Fintype.card_congr (Resampling.pairEquiv G k), Fintype.card_sigma, Fintype.sum_prod_type]
  simp only [Resampling.ArmPair, Fintype.card_prod, moment, numWalk, Resampling.Arm, pow_two]

end Erdos571
