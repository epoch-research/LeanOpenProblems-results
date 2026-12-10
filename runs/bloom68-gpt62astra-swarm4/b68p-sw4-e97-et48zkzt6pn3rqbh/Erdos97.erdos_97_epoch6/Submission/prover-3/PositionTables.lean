import Submission.PositionBall
import Submission.PositionData
import Submission.PositionForm

/-! # Certifying the two prefix tables

All table centers use the common scale `M = 2^600`. A single step of
the cubic recurrence on a box is evaluated exactly at scale `M³`;
we require inclusion in the next stored box lifted to this scale.
Finite induction then gives real enclosures for every prefix. -/

namespace E97.Pos

set_option exponentiation.threshold 1000

def M : ℤ := 2^600

theorem M_pos : 0 < (M : ℝ) := by norm_num [M]

def around (r : ℤ) (c : ℤ × ℤ) : CB := ⟨⟨c.1,r⟩, ⟨c.2,r⟩⟩
def aroundV (r : ℤ) (v : Centers) : VB := ⟨around r v.1, around r v.2.1, around r v.2.2⟩
def table (row : Bool) (i j : Fin 8) : VB :=
  aroundV (2^(12+5*(i.val+j.val))) ((if row then rowCenters else colCenters) i j)

def symBox (f : Fin 4) (j : Fin 8) : CB := around 1 (urNum f j, uiNum f j)

def initBox (row : Bool) : VB := aroundV 0 <| if row then
    ((-M,-2^578), (2*M-2^557,2^579), (-2*M+2^558,-2^580))
  else ((M,0),(0,0),(0,0))

def h0Box : B := ⟨4*M-10*2^360, 0⟩
def h1Box : B := ⟨6*M-20*2^360+16*2^120, 0⟩

private theorem h0_sound : h0Box.Holds M h0 := by
  norm_num [B.Holds, h0Box, M, h0, a, b, rho, eps]
private theorem h1_sound : h1Box.Holds M h1 := by
  norm_num [B.Holds, h1Box, M, h1, a, b, rho, eps]

private theorem init_sound (row : Bool) : (initBox row).Holds M (initial row) := by
  cases row <;>
    norm_num [VB.Holds, CB.Holds, B.Holds, initBox, initial, initialRow, aroundV, around, M,
      ell, ht, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

def shiftBox (row : Bool) (v : VB) : VB :=
  if row then ⟨v.y.up M, v.z.up M,
    (((CB.scale h0Box v.x).add (CB.scale h1Box v.y)).add (CB.scale h0Box v.z)).neg⟩
  else ⟨(CB.scale h0Box v.z).neg, (v.x.up M).sub (CB.scale h1Box v.z),
    (v.y.up M).sub (CB.scale h0Box v.z)⟩

def tick (row : Bool) (u : CB) (v : VB) : VB := (v.up (M*M)).add (VB.smul u (shiftBox row v))

private theorem shift_sound (row : Bool) {v : VB} {w : Vect} (hv : v.Holds M w) :
    (shiftBox row v).Holds ((M:ℝ)*M) (if row then rowShift w else shift w) := by
  cases row
  · refine ⟨?_, ((CB.holds_up M_pos).2 hv.1).sub (CB.holds_scale h1_sound hv.2.2),
      ((CB.holds_up M_pos).2 hv.2.1).sub (CB.holds_scale h0_sound hv.2.2)⟩
    simpa only [shiftBox, Bool.false_eq_true, ↓reduceIte, shift, neg_mul] using
      (CB.holds_scale h0_sound hv.2.2).neg
  · exact ⟨(CB.holds_up M_pos).2 hv.2.1, (CB.holds_up M_pos).2 hv.2.2,
      (((CB.holds_scale h0_sound hv.1).add (CB.holds_scale h1_sound hv.2.1)).add
        (CB.holds_scale h0_sound hv.2.2)).neg⟩

private theorem square_pos : 0 < ((M*M : ℤ) : ℝ) := by
  simpa only [Int.cast_mul] using mul_pos M_pos M_pos

private theorem tick_sound (row : Bool) {u : CB} {c : ℂ} {v : VB} {w : Vect}
    (hu : u.Holds M c) (hv : v.Holds M w) {target : VB}
    (chk : (tick row u v).fits (target.up (M*M)) = true) : target.Holds M (move row c w) := by
  have hv' := (VB.holds_up square_pos).2 hv
  have hg := VB.holds_smul hu (shift_sound row hv)
  rw [← Int.cast_mul] at hg
  exact (VB.holds_up square_pos).1 ((hv'.add hg).fits chk)

private theorem check_base : ∀ row : Bool, (initBox row).fits (table row 0 0) = true := by
  decide +kernel

private theorem check_first : ∀ (row : Bool) (i : Fin 7),
    (tick row (symBox (first row) i.castSucc) (table row i.castSucc 0)).fits
      ((table row i.succ 0).up (M*M)) = true := by
  decide +kernel

private theorem check_second : ∀ (row : Bool) (i : Fin 8) (j : Fin 7),
    (tick row (symBox (second row) j.castSucc) (table row i j.castSucc)).fits
      ((table row i j.succ).up (M*M)) = true := by
  decide +kernel

private theorem walk_next (row : Bool) (u : Fin 8 → ℂ) (w : Vect) (j : Fin 7) :
    walk row u w j.succ.val = move row (u j.castSucc) (walk row u w j.castSucc.val) := by
  change move row (u (Fin.ofNat 8 j.castSucc.val)) _ = _
  rw [Fin.ofNat_val_eq_self]
  rfl

theorem table_sound (U : Fin 4 → Fin 8 → ℂ)
    (hU : ∀ f j, (symBox f j).Holds M (U f j)) (row : Bool) (i j : Fin 8) :
    (table row i j).Holds M (pairVec U row i j) := by
  have hfirst : ∀ k : Fin 8, (table row k 0).Holds M
      (walk row (U (first row)) (initial row) k.val) := by
    refine Fin.induction ((init_sound row).fits (check_base row)) ?_
    intro k ih
    rw [walk_next]
    exact tick_sound row (hU _ _) ih (check_first row k)
  unfold pairVec
  induction j using Fin.induction with
  | zero => exact hfirst i
  | succ j ih =>
    rw [walk_next]
    exact tick_sound row (hU _ _) ih (check_second row i j)

def dot (w v : VB) : CB := ((w.x.mul v.x).add (w.y.mul v.y)).add (w.z.mul v.z)

theorem dot_sound {w v : VB} {r c : Vect} (hr : w.Holds M r) (hc : v.Holds M c) :
    (dot w v).Holds ((M:ℝ)*M) (form r c) :=
  ((hr.1.mul hc.1).add (hr.2.1.mul hc.2.1)).add (hr.2.2.mul hc.2.2)

end E97.Pos
