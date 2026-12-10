import Submission.E101.Geometry.RankLocalGrow

/-! # Completing the finite strip sweep

Induct on the number of remaining tile layers, not on a physical radius.
A layer is grown only on a side that still fits in the tested square.
-/
namespace E101.RankLocal
noncomputable section
open RankBill

private def remaining (R S : Rect) :=
  (R.xLo-S.xLo) + (S.xHi-R.xHi) + (R.yLo-S.yLo) + (S.yHi-R.yHi)

private theorem step_or_done {R S : Rect} (hin : Fits R S) (hx : R.xLo < R.xHi) (hy : R.yLo < R.yHi) :
    R = S ∨ ∃ T, Step R T ∧ Fits T S ∧ remaining T S + 1 = remaining R S := by
  rcases R with ⟨l,r,b,t⟩; rcases S with ⟨L,R,B,T⟩; rcases hin with ⟨hl,hr,hb,ht⟩
  dsimp only at hl hr hb ht hx hy
  by_cases el : l = L
  · by_cases er : r = R
    · by_cases eb : b = B
      · by_cases et : t = T
        · left; congr
        · right; cases t with
          | zero => omega
          | succ j => exact ⟨_,Step.north l r b j,⟨hl,hr,hb,by dsimp; omega⟩,by dsimp [remaining]; omega⟩
      · right; cases b with
        | zero => omega
        | succ j => exact ⟨_,Step.south l r j t,⟨hl,hr,by dsimp; omega,ht⟩,by dsimp [remaining]; omega⟩
    · right; cases r with
      | zero => omega
      | succ j => exact ⟨_,Step.east j b t l,⟨hl,by dsimp; omega,hb,ht⟩,by dsimp [remaining]; omega⟩
  · right; cases l with
    | zero => omega
    | succ j => exact ⟨_,Step.west j b t r,⟨by dsimp; omega,hr,hb,ht⟩,by dsimp [remaining]; omega⟩

variable {G : Chart} {W : Window} {F : Finset Addr} {d U V s : ℝ}

private theorem Pass.sweep (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {R : Rect}
    (room : Room R d U) (hin : Fits R W.S) :
    G.span (W.S.scale W.h) ≤ (1+margin V s)^(remaining R W.S) * G.span (R.scale W.h) := by
  generalize eqn : remaining R W.S = n
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases step_or_done hin room.hx room.hy with rfl | ⟨T,hstep,hT,he⟩
    · simp [← eqn,remaining]
    · have hj : remaining T W.S < n := by omega
      calc
        _ ≤ (1+margin V s)^(remaining T W.S) * G.span (T.scale W.h) :=
          ih _ hj (room.mono f.hd.le hstep.fits) hT rfl
        _ ≤ (1+margin V s)^(remaining T W.S) * ((1+margin V s) * G.span (R.scale W.h)) :=
          mul_le_mul_of_nonneg_left (H.step_span f v hstep room hT) (pow_nonneg (by linarith [v.margin_nonneg]) _)
        _ = _ := by rw [← mul_assoc, ← pow_succ, he, eqn]

/-- The square has at most `2q` missing layers (in particular at most `4q`). -/
theorem Pass.span_from_seed (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {p z : Addr}
    (h : Seed G W F d U p z) :
    G.span (W.S.scale W.h) ≤ (1+margin V s)^(2*W.q) * ((G.point z).1 - (G.point p).1) := by
  obtain ⟨R,hin,room,hsub⟩ := h.aligned f
  have nsteps : remaining R W.S ≤ 2*W.q := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hin
    have hx := room.hx; have hy := room.hy
    dsimp only [remaining,Window.S,Rect.center,Rect.square] at h₁ h₂ h₃ h₄ ⊢; omega
  apply (H.sweep f v room hin).trans
  change _ ≤ (1+margin V s)^(2*W.q) * G.span (endpoints p z)
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [v.margin_nonneg]) nsteps) (G.span_le hsub)
    (G.span_nonneg (R := R.scale W.h) (Nat.mul_le_mul_right W.h room.hx.le) (Nat.mul_le_mul_right W.h room.hy.le))
    (pow_nonneg (by linarith [v.margin_nonneg]) _)

end
end E101.RankLocal
