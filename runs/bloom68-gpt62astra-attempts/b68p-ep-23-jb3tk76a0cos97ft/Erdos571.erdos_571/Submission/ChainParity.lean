import Submission.ChainFrame

/-! # Parity choices for a limb and a path of length `3 ≤ j ≤ k`

`start` is allowed to be the observation's end side (path reversal). The
anchor at `a+1` is strictly before the permanent mark `j-b`. There is no
assertion about a two-path with both ends corrected.
-/
namespace E571.Chain
open Piece

def turn (x : Bool) (n : ℕ) := xor x (decide (n%2=1))

@[simp] theorem turn_zero (x : Bool) : turn x 0 = x := by simp [turn]
theorem turn_succ (x : Bool) (d : ℕ) : turn x (d+1) = !(turn x d) := by
  by_cases he : d%2=1
  · simp [turn,he,show (d+1)%2≠1 by omega]
  · simp [turn,he,show (d+1)%2=1 by omega]

theorem PathIn.side_along {S : Piece} {k m : ℕ} (p : PathIn S k m) (b : Bool) (d : ℕ) (hd : d ≤ m) :
    side k b (p.atPos d) = turn (side k b (p.atPos 0)) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [turn_succ,← ih (by omega)]
    have neq : side k b (p.atPos (d+1)) ≠ side k b (p.atPos d) := by
      let x : S.Vertex k := ⟨_,p.present d (by omega)⟩; let y : S.Vertex k := ⟨_,p.present (d+1) hd⟩
      exact (side_adj (x := x) (y := y) b (p.next d hd)).symm
    exact (show ∀ u v : Bool, u ≠ v → u = (!v) by decide) _ _ neq

/-- Actual correction marks and the free even padding. -/
structure Marks (j len : ℕ) (observed core : Bool) where
  start : Bool
  a : ℕ
  b : ℕ
  pad : ℕ
  orient : start = observed ∨ start = turn observed j
  a_le : a ≤ 1
  b_le : b ≤ 1
  distinct : a+1 < j-b
  length_eq : len = j+a+b+2*pad
  active_side : turn start a = core
  mark_side : turn start (j-b) = turn core len

private theorem marks_mk {j len a b : ℕ} {obs core start : Bool}
    (hor : start = obs ∨ start = turn obs j) (ha : a ≤ 1) (hb : b ≤ 1) (hsep : a+1 < j-b)
    (ht : j+a+b ≤ len) (he : (len-(j+a+b))%2=0) (hs : turn start a = core) : Nonempty (Marks j len obs core) := by
  refine ⟨⟨start,a,b,(len-(j+a+b))/2,hor,ha,hb,hsep,by omega,hs,?_⟩⟩
  rw [← hs]; unfold turn
  by_cases e : a%2=1 <;> by_cases f : len%2=1 <;> cases start <;>
    simp only [e,f,decide_false,decide_true,Bool.false_xor,Bool.true_xor,Bool.xor_true,Bool.xor_false] <;> simp <;> omega

/-- For even `k,j` select the candidate on the observed side. For odd `j`
reversal suffices. For odd `k` and even `j` this accepts *either* prescribed
active-core side. Both ordinary and terminal limb lengths are covered. -/
theorem choose_marks {j k len : ℕ} (hj : 3 ≤ j) (hjk : j ≤ k) (hl : len = k ∨ len = k+1)
    (obs core : Bool) (align : k%2=0 → j%2=0 → core=obs) : Nonempty (Marks j len obs core) := by
  by_cases e : core = obs ∨ j%2=1
  · have hor : core = obs ∨ core = turn obs j := by
      rcases e with h|h; exact Or.inl h
      by_cases eqn : core=obs
      · exact Or.inl eqn
      · right; cases core <;> cases obs <;> simp_all [turn]
    exact marks_mk (a := 0) (b := (len-j)%2) hor (by decide) (by omega) (by omega) (by omega) (by omega) (turn_zero _)
  · have je : j%2=0 := by by_contra! hn; exact e (Or.inr (by omega))
    have ke : k%2≠0 := fun h => e (Or.inl (align h je))
    have neq : core ≠ obs := fun h => e (Or.inl h)
    have side : turn obs 1 = core := by cases obs <;> cases core <;> simp_all [turn]
    rcases hl with rfl|rfl
    · exact marks_mk (a := 1) (b := 0) (Or.inl rfl) le_rfl (by decide) (by omega) (by omega) (by omega) side
    · exact marks_mk (a := 1) (b := 1) (Or.inl rfl) le_rfl le_rfl (by omega) (by omega) (by omega) side

theorem Word.Limb.mark_parity {W : Word} (cut : W.Limb) (base : Bool) :
    side W.k base (cut.path.atPos cut.len) = turn (side W.k base (.core cut.center)) cut.len := by
  simpa only [cut.from_core] using cut.path.side_along base cut.len le_rfl

end E571.Chain
