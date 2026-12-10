import Submission.E773.GramMinorGeom
import Submission.E773.GramMinorReturns

/-! Inverse minor-arc bounds for the actual dense Gram cross and the row mean.
Both use the exact rectangular sums and denominators of `GramDefs`. Only the
sum/linear coefficients have to fit; the mixed carrier is unrestricted. -/
noncomputable section
namespace E773.Gram
open Finset Complex

/-- Explicit polynomial conductor, including the numerical constant (also
valid when `H=D=1`). For `2 ≤ H*D` it is at most `(H*D)^129`. -/
def minorHeight (H D : ℕ) : ℕ := 2^111 * (H*D)^18

namespace Minor
open Major

/-- A rectangle sum of size at least `UV/(4D)` has many significant rows. -/
theorem many_rows {U V D : ℕ} (X : Finset ℤ) (F : ℤ → ℂ)
    (hV : 0 < V) (hcard : X.card ≤ 5*U)
    (hsize : (U:ℝ)*V ≤ 4*(D:ℝ)*‖∑ x ∈ X, F x‖)
    (hb : ∀ x ∈ X, ‖F x‖ ≤ 3*(V:ℝ)) :
    ∃ S ⊆ X, U ≤ 24*D*S.card ∧ ∀ x ∈ S, (V:ℝ) ≤ 40*(D:ℝ)*‖F x‖ := by
  classical
  let good (x : ℤ) := (V:ℝ) ≤ 40*(D:ℝ)*‖F x‖
  let S := X.filter good
  refine ⟨S,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hsum := sum_le_sum (s:=X) (f:=fun x => 40*(D:ℝ)*‖F x‖)
      (g:=fun x => (if good x then 120*(D:ℝ)*V else 0)+(V:ℝ)) (by
    intro x hx; split_ifs with h
    · nlinarith only [mul_le_mul_of_nonneg_left (hb x hx) (Nat.cast_nonneg' D), (show 0 ≤ (V:ℝ) by positivity)]
    · dsimp only [good] at h; linarith)
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  change 40*(D:ℝ)*(∑ x ∈ X, ‖F x‖) ≤ (S.card:ℝ)*(120*(D:ℝ)*V)+(X.card:ℝ)*V at hsum
  have hc : (X.card:ℝ) ≤ 5*(U:ℝ) := by exact_mod_cast hcard
  have hmag := hsize.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
  have hmul : (U:ℝ)*V ≤ (24*(D:ℝ)*S.card)*V := by
    nlinarith only [hsum,hmag,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg' V)]
  exact_mod_cast (le_of_mul_le_mul_right hmul (by exact_mod_cast hV : (0:ℝ) < V))

/-- Common rectangle inverse for a bounded, slowly varying envelope times a
bounded periodic multiplier times `e(t*x*y)`. The loss `4` on the denominator
allows the palette normalization of `dense`, not only that of `rowMean`. -/
theorem maj_of_factored_box {Y H D q M : ℕ} {t : ℝ} (w s : ℤ → ℤ → ℂ)
    (hY : 0 < Y) (hD : 0 < D) (hq : 0 < q) (hqH : q ≤ H^2)
    (hM : 0 < M) (hNM : rootN Y^2 ≤ 4*M)
    (hw : ∀ x y, ‖w x y‖ ≤ 1) (hs : ∀ x y, ‖s x y‖ ≤ 1)
    (hper : ∀ x y z : ℤ, y ≡ z [ZMOD (q:ℤ)] → s x y = s x z)
    (htv : ∀ x ∈ paramBox Y, tv (fun i => w x (boxPoint (rootN Y*Y) i)) (2*(rootN Y*Y)) ≤ 16+320*(H:ℝ))
    (hbig : 1/(D:ℝ) ≤ ‖(∑ x ∈ paramBox Y, ∑ y ∈ bigBox Y, w x y*s x y*e (t*(x:ℝ)*(y:ℝ)))/(M:ℂ)‖) :
    Maj Y (minorHeight H D) 2 t := by
  let U := longU Y
  let V := rootN Y*Y
  let K := 32768*(H*D)^3
  let F (x : ℤ) := ∑ y ∈ bigBox Y, w x y*s x y*e (t*(x:ℝ)*(y:ℝ))
  have hH : 0 < H := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqH; omega
  have hU : 0 < U := pow_pos hY _
  have hV : 0 < V := Nat.mul_pos (pow_pos hY _) hY
  have hN : U*V = rootN Y^2 := by dsimp only [U,V]; rw [show rootN Y=longU Y*Y from rfl]; ring
  have hc : (paramBox Y).card ≤ 5*U := by
    simp only [paramBox,intBox,Int.card_Icc]; change 0 < longU Y at hU; dsimp only [U]; omega
  have hc' : (bigBox Y).card ≤ 3*V := by
    simp only [bigBox,intBox,Int.card_Icc]; dsimp only [V] at hV ⊢; omega
  have hf (x : ℤ) (_ : x ∈ paramBox Y) : ‖F x‖ ≤ 3*(V:ℝ) := by
    apply (norm_sum_le _ _).trans
    apply ((bigBox Y).sum_le_card_nsmul _ (1:ℝ) ?_).trans
    · simpa using (show ((bigBox Y).card:ℝ) ≤ 3*(V:ℝ) by exact_mod_cast hc')
    · intro y _; simp only [norm_mul, Major.e_norm, mul_one]; simpa using mul_le_mul (hw x y) (hs x y) (norm_nonneg _) zero_le_one
  have hsize : (U:ℝ)*V ≤ 4*(D:ℝ)*‖∑ x ∈ paramBox Y, F x‖ := by
    change 1/(D:ℝ) ≤ ‖(∑ x ∈ paramBox Y, F x)/(M:ℂ)‖ at hbig
    rw [norm_div,norm_natCast,div_le_div_iff₀ (by exact_mod_cast hD) (by exact_mod_cast hM)] at hbig
    have hl : (U:ℝ)*V ≤ 4*(M:ℝ) := by exact_mod_cast (hN.le.trans hNM)
    nlinarith only [hl,hbig]
  obtain ⟨S,hS,hd,hr⟩ := many_rows (paramBox Y) F hV hc hsize hf
  have hDH : H ≤ H*D := by simpa using Nat.mul_le_mul_left H (show 1 ≤ D from hD)
  have hDD : D ≤ H*D := by simpa using Nat.mul_le_mul_right D (show 1 ≤ H from hH)
  have hD3 : D ≤ (H*D)^3 := hDD.trans (Nat.le_self_pow (by decide) _)
  have hKden : 24*D ≤ K := by dsimp [K]; omega
  have hqK : q ≤ K := calc
    _ ≤ H^2 := hqH
    _ ≤ (H*D)^2 := Nat.pow_le_pow_left hDH _
    _ ≤ (H*D)^3 := Nat.pow_le_pow_right (Nat.mul_pos hH hD) (by decide)
    _ ≤ _ := by dsimp [K]; omega
  have hKR : 26960*((D:ℝ)*H^3) ≤ (K:ℝ) := by
    have hcube : D*H^3 ≤ (H*D)^3 := by
      rw [mul_pow, mul_comm D]; exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    have h : 26960*(D*H^3) ≤ K := by dsimp [K]; omega
    exact_mod_cast h
  have hret (x : ℤ) (hx : x ∈ S) : intDist ((q:ℝ)*t*x)*V ≤ (K:ℝ) := by
    have ha := box_cancel V q (t*x) (w x) (s x) (hs x) (hper x)
    change ‖F x‖*intDist ((q:ℝ)*(t*x)) ≤ _ at ha
    rw [← mul_assoc (q:ℝ)] at ha
    have htv' := htv x (hS hx)
    have hb : ‖F x‖*intDist ((q:ℝ)*t*x) ≤ 2*(q:ℝ)*(17+320*(H:ℝ)) := by
      exact ha.trans (mul_le_mul_of_nonneg_left (by linarith only [hw x (V:ℤ),htv']) (by positivity))
    have hd0 : 0 ≤ intDist ((q:ℝ)*t*x) := abs_nonneg _
    have hqr : (q:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hqH
    have h317 : 17+320*(H:ℝ) ≤ 337*(H:ℝ) := by linarith only [show (1:ℝ) ≤ H by exact_mod_cast hH]
    have hqB := mul_le_mul hqr h317 (by positivity) (sq_nonneg _)
    apply le_trans _ hKR
    nlinarith only [mul_le_mul_of_nonneg_left (hr x hx) hd0,
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg' D),mul_le_mul_of_nonneg_left hqB (Nat.cast_nonneg' D)]
  have hmaj := maj_of_returns hY hq hqK hS (hd.trans (Nat.mul_le_mul_right _ hKden)) hret
  convert hmaj using 1
  dsimp only [minorHeight,K]; ring

private theorem norm_mul_star {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*star b‖ ≤ 1 := by
  rw [norm_mul,norm_star]; simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one

private theorem arch_cross_tv {Y H m n : ℕ} {b c : Pair} {r s : Rat3}
    (hb : fits Y H b r) (hc : fits Y H c s) (hm : m ∈ palette Y) (hn : n ∈ palette Y) (x : ℤ) :
    tv (fun i => rowArch Y m b r x (boxPoint (rootN Y*Y) i) *
      star (rowArch Y n c s x (boxPoint (rootN Y*Y) i))) (2*(rootN Y*Y)) ≤ 16+320*(H:ℝ) := by
  let V := rootN Y*Y
  let z := boxPoint V
  have h₁ := rowArch_tv hb hm x z (2*V) (boxPoint_mono V) (fun _ hi => boxPoint_mem V hi)
  have h₂ := rowArch_tv hc hn x z (2*V) (boxPoint_mono V) (fun _ hi => boxPoint_mem V hi)
  apply (tv_mul (fun i => rowArch Y m b r x (z i)) (fun i => star (rowArch Y n c s x (z i))) (2*V)
    (fun _ => rowArch_norm ..) (fun i => by rw [norm_star]; apply rowArch_norm)).trans
  rw [tv_star]; linarith only [h₁,h₂]

private theorem cross_split (Y m n : ℕ) (b c : Pair) (r s : Rat3) (x y : ℤ) :
    liftAt Y m b r x y * star (liftAt Y n c s x y) =
      (rowArch Y m b r x y * star (rowArch Y n c s x y)) *
      (rowRat m r x y * star (rowRat n s x y)) * e ((tau b-tau c)*(x:ℝ)*(y:ℝ)) := by
  rw [sub_mul,sub_mul,sub_eq_add_neg,Major.e_add]
  simp only [liftAt_row,star_mul,Major.e_star]; ring

private theorem maj_mono {Y A B j : ℕ} {t : ℝ} (h : Maj Y A j t) (hAB : A ≤ B) : Maj Y B j t := by
  obtain ⟨q,hq,hqA,p,hp⟩ := h
  exact ⟨q,hq,hqA.trans hAB,p,hp.trans (by exact_mod_cast hAB)⟩

end Minor

/-- Large dense Gram cross at **one** pair of palette axes.  No coprimality,
separation of the axes, largeness of `Y`, or BV hypotheses are required. -/
theorem dense_large_major_explicit {Y m n H D : ℕ} {b c : Pair} {r s : Rat3}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hb : fits Y H b r) (hc : fits Y H c s)
    (hD : 0 < D) (hbig : 1/(D:ℝ) ≤ ‖dense Y m n b c r s‖) :
    Maj Y (minorHeight H D) 2 (tau b - tau c) := by
  open Major in
  let w (x y : ℤ) := rowArch Y m b r x y * star (rowArch Y n c s x y)
  open Major in
  let v (x y : ℤ) := rowRat m r x y * star (rowRat n s x y)
  have hmp := (Major.palette_spec hm).1.pos
  have hnp := (Major.palette_spec hn).1.pos
  have hY := hmp.trans_le (Major.palette_spec hm).2.1
  have hU : 0 < longU Y := pow_pos hY _
  apply Minor.maj_of_factored_box (q:=r.q*s.q) (M:=(longU Y)^2*m*n) w v hY hD (Nat.mul_pos r.q_pos s.q_pos)
      (by simpa only [sq] using Nat.mul_le_mul hb.1 hc.1) (by positivity)
  · have hmn := Nat.mul_le_mul (Major.palette_spec hm).2.2 (Major.palette_spec hn).2.2
    have hh := Nat.mul_le_mul_left ((longU Y)^2) hmn
    rw [show rootN Y=longU Y*Y from rfl]; nlinarith only [hh]
  · exact fun _ _ => Minor.norm_mul_star (Major.rowArch_norm ..) (Major.rowArch_norm ..)
  · exact fun _ _ => Minor.norm_mul_star (Major.rowRat_norm ..).le (Major.rowRat_norm ..).le
  · intro x y z he
    have h₁ := he.of_dvd (show (r.q:ℤ) ∣ ((r.q*s.q:ℕ):ℤ) by rw [Nat.cast_mul]; apply dvd_mul_right)
    have h₂ := he.of_dvd (show (s.q:ℤ) ∣ ((r.q*s.q:ℕ):ℤ) by rw [Nat.cast_mul]; apply dvd_mul_left)
    dsimp only [v]; rw [Major.rowRat_congr m r x h₁,Major.rowRat_congr n s x h₂]
  · exact fun x _ => Minor.arch_cross_tv hb hc hm hn x
  · simpa only [dense, Minor.cross_split, w, v, Nat.cast_mul,Nat.cast_pow] using hbig

/-- The corresponding one-row lift inverse, with the exact `N²` denominator. -/
theorem rowMean_large_major_explicit {Y m H D : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hD : 0 < D)
    (hbig : 1/(D:ℝ) ≤ ‖rowMean Y m b r‖) : Maj Y (minorHeight H D) 2 (tau b) := by
  have hY := (Major.palette_spec hm).1.pos.trans_le (Major.palette_spec hm).2.1
  have hN : 0 < rootN Y := pow_pos hY _
  apply Minor.maj_of_factored_box (q:=r.q) (M:=rootN Y^2) (Major.rowArch Y m b r) (Major.rowRat m r)
    hY hD r.q_pos (hb.1.trans (Nat.le_self_pow (by decide) _)) (by positivity) (by omega)
    (Major.rowArch_norm Y m b r) (fun _ _ => (Major.rowRat_norm ..).le) (fun x _ _ h => Major.rowRat_congr m r x h)
  · intro x _
    let V := rootN Y*Y
    have hh := Major.rowArch_tv hb hm x (Major.boxPoint V) (2*V) (Major.boxPoint_mono V) (fun _ hi => Major.boxPoint_mem V hi)
    exact hh.trans (by linarith only [show (0:ℝ) ≤ H by positivity])
  · simpa only [rowMean,Major.liftAt_row,Nat.cast_pow] using hbig

theorem minorHeight_le_pow {H D : ℕ} (hHD : 2 ≤ H*D) : minorHeight H D ≤ (H*D)^129 := by
  unfold minorHeight
  rw [show (129:ℕ)=111+18 by decide, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hHD _)

/-- Pure-power inverse for a single dense cross. -/
theorem dense_large_major {Y m n H D : ℕ} {b c : Pair} {r s : Rat3}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hb : fits Y H b r) (hc : fits Y H c s)
    (hHD : 2 ≤ H*D) (hbig : 1/(D:ℝ) ≤ ‖dense Y m n b c r s‖) :
    Maj Y ((H*D)^129) 2 (tau b - tau c) :=
  Minor.maj_mono (dense_large_major_explicit hm hn hb hc (Nat.pos_of_mul_pos_left (by omega : 0 < H*D)) hbig)
    (minorHeight_le_pow hHD)

/-- Pure-power inverse for the row mean. -/
theorem rowMean_large_major {Y m H D : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hHD : 2 ≤ H*D)
    (hbig : 1/(D:ℝ) ≤ ‖rowMean Y m b r‖) : Maj Y ((H*D)^129) 2 (tau b) :=
  Minor.maj_mono (rowMean_large_major_explicit hm hb (Nat.pos_of_mul_pos_left (by omega : 0 < H*D)) hbig)
    (minorHeight_le_pow hHD)

/-- Nonmajor relative carrier gives strict dense Gram cancellation. -/
theorem dense_minor {Y m n H D : ℕ} {b c : Pair} {r s : Rat3}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hb : fits Y H b r) (hc : fits Y H c s)
    (hHD : 2 ≤ H*D) (hΓ : ¬ Maj Y ((H*D)^129) 2 (tau b - tau c)) : ‖dense Y m n b c r s‖ < 1/(D:ℝ) :=
  lt_of_not_ge (fun h => hΓ (dense_large_major hm hn hb hc hHD h))

/-- Nonmajor single carrier gives strict row-mean cancellation. -/
theorem rowMean_minor {Y m H D : ℕ} {b : Pair} {r : Rat3}
    (hm : m ∈ palette Y) (hb : fits Y H b r) (hHD : 2 ≤ H*D)
    (hτ : ¬ Maj Y ((H*D)^129) 2 (tau b)) : ‖rowMean Y m b r‖ < 1/(D:ℝ) :=
  lt_of_not_ge (fun h => hτ (rowMean_large_major hm hb hHD h))

end E773.Gram
