import Submission.R970.PrimeRect12

/-! # Cell-key replay for the forced block

Freezing the keys freezes no prime representatives. Small error in the recorded
starting height is harmless for closed-span containment. This is block-local;
it does not assume the globally selected first marker survives any change of keys.
-/
namespace Forced12
open Finset Real Flow6
open scoped Classical
noncomputable section

theorem idx_int {η : ℝ} (hη : 0 < η) {p : ℕ} (hp : p.Prime) : (idx η p : ℤ) = ⌊ell p / η⌋ :=
  Int.natCast_floor_eq_floor (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hη.le)

theorem mem_cell_span {η : ℝ} (hη : 0 < η) {j p : ℕ} :
    p ∈ cell η j ↔ p.Prime ∧ left η j ≤ ell p ∧ ell p < left η j+η := by
  rw [mem_cell hη]; refine and_congr_right fun hp => ?_
  have h0 : 0 ≤ ell p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [idx,Nat.floor_eq_iff (div_nonneg h0 hη.le),le_div_iff₀ hη,div_lt_iff₀ hη,add_mul,one_mul,left]

def keys (η : ℝ) (w : List Pair) := w.map fun e => (idx η e.1,idx η e.2)

/-- Replace every coordinate by ANY prime in the same cell. -/
theorem rect_replace {s : ℕ} {η Y : ℝ} (hη : 0 < η) (n i : ℕ) {v w : List Pair}
    (hk : keys η v = keys η w) (hv : ∀ e ∈ v, e.1.Prime ∧ e.2.Prime)
    (hw : w ∈ rect (axis s η Y) n i) : v ∈ rect (axis s η Y) n i := by
  induction n generalizing i v w with
  | zero => simp only [rect,mem_singleton] at hw ⊢; subst w; simpa [keys] using hk
  | succ n ih =>
    cases w with
    | nil => simp [rect] at hw
    | cons f w =>
      cases v with
      | nil => simp [keys] at hk
      | cons e v =>
        simp only [rect,LowerFlow12.cons_mem_consUnion,mem_product] at hw ⊢
        have hkey : (idx η e.1 = idx η f.1 ∧ idx η e.2 = idx η f.2) ∧ keys η v = keys η w := by
          simpa [keys] using hk
        obtain ⟨hp,hq⟩ := hv e (by simp)
        exact ⟨⟨full_cell_subset hη hw.1.1 ((mem_cell hη).2 ⟨hp,hkey.1.1⟩),
          full_cell_subset hη hw.1.2 ((mem_cell hη).2 ⟨hq,hkey.1.2⟩)⟩,
          ih _ hkey.2 (fun g hg => hv g (List.mem_cons_of_mem _ hg)) hw.2⟩

/-- There is a full gap after the predecessor cell (including its right endpoint). -/
theorem predecessor_gap {C η Y t : ℝ} {s p : ℕ} (h : Ready C (width s) η Y)
    (ht : 0 ≤ t) (hreg : 3*t ≤ Y) (hp : p ∈ axis s η Y 0) :
    left η ⌊t/η⌋₊+η < left η (idx η p) := by
  have hf := (le_div_iff₀ h.meshpos).mp (Nat.floor_le (div_nonneg ht h.meshpos.le))
  have hw := h.room.trans (mul_le_mul_of_nonneg_right (width_le s) h.Ypos.le)
  have hb := mul_le_mul_of_nonneg_right (span (s:=s) (i:=0) (by omega)).1 h.Ypos.le
  have hl := ((mem_pool h.meshpos).1 hp).2.2.1
  change bot s 0*Y ≤ _ at hl
  dsimp only [left] at *; linarith only [hf,hw,hb,hl,hreg,h.Ypos]

/-- A closed hull about the true state at halfwidth `2d` is strictly inside the
halfwidth-`4d` hull about a rounded state whenever its cumulative error is at most `dY`.
For short axes `4d=.004/(s+1)`, inside f167's `.01/(s+1)` decoder window. -/
theorem rounded_span {s i p : ℕ} {η Y Yr : ℝ} (hη : 0 < η) (hY : 0 < Y) (hi : i < s+3)
    (hp : p ∈ axis s η Y i) (he : |Yr-Y| ≤ width s * Y) :
    (center s i-4*width s)*Yr < left η (idx η p) ∧
    left η (idx η p)+η < (center s i+4*width s)*Yr := by
  have hmin := (span hi).1
  have hmax := (span hi).2
  dsimp only [bot,top] at hmin hmax
  have hlo : 0 ≤ center s i-4*width s := by linarith only [hmin,width_le s]
  have hup : center s i+4*width s ≤ 1 := by linarith only [hmax,width_le s]
  have hwp := width_pos s
  have hpos := mul_pos hwp hY
  have hab := abs_le.mp he
  have h1 := (mul_le_mul_of_nonneg_left hab.2 hlo).trans
    (mul_le_of_le_one_left hpos.le (by linarith only [hup,hwp]))
  have h2 := (mul_le_mul_of_nonneg_left (show Y-Yr ≤ width s*Y by linarith only [hab.1])
    (show 0 ≤ center s i+4*width s by linarith only [hlo,hwp])).trans (mul_le_of_le_one_left hpos.le hup)
  obtain ⟨_,_,hl,hu⟩ := (mem_pool hη).1 hp
  change (center s i-2*width s)*Y ≤ _ at hl
  change _ ≤ (center s i+2*width s)*Y at hu
  constructor <;> linarith only [h1,h2,hl,hu,hpos]

/-- Actual cardinal gain available to two *full* short axes versus the r-modulus.
The two axes must be distinct for bilinear mixing; this numerical inequality alone
does not require distinctness. -/
theorem two_cell_gain {s i j p q r : ℕ} {η Y : ℝ} (hη : 0 < η) (hY : 0 < Y)
    (hi : i < s) (hj : j < s) (hp : p ∈ axis s η Y i) (hq : q ∈ axis s η Y j)
    (hr : r ∈ axis s η Y s) :
    Real.sqrt ((r:ℝ) / (((cell η (idx η p)).card : ℝ) * ((cell η (idx η q)).card : ℝ))) ≤
      exp (-(8/100)*Y) := by
  have hcard (k a : ℕ) (hk : k < s) (ha : a ∈ axis s η Y k) :
      exp ((87/100)*((39/100)*Y)) ≤ ((cell η (idx η a)).card : ℝ) := by
    obtain ⟨_,hg,hl,_⟩ := (mem_pool hη).1 ha
    apply le_trans (b:=exp ((87/100)*left η (idx η a))) _ hg
    apply Real.exp_le_exp.mpr
    have h := (mul_le_mul_of_nonneg_right ((slot_spans s k).1 hk).1.le hY.le).trans hl
    linarith only [h]
  have hc := mul_le_mul (hcard i p hi hp) (hcard j q hj hq) (exp_pos _).le (by positivity)
  rw [← exp_add] at hc
  have hrc := axis_log hη hr
  have hupper := (mul_lt_mul_of_pos_right ((slot_spans s s).2.1 rfl).2 hY)
  have hreal : (r:ℝ) ≤ exp ((50/100)*Y) := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hrc.1.pos)).1 (hrc.2.2.trans hupper).le
  apply Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,?_⟩
  apply (div_le_iff₀ ((exp_pos _).trans_le hc)).mpr
  apply hreal.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [sq,← exp_add,← exp_add]; apply exp_le_exp.mpr; linarith only [hY]

end
end Forced12
