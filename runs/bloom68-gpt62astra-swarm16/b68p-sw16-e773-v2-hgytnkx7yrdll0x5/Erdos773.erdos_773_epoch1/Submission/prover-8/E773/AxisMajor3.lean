import Submission.E773.Slicing3
import Submission.E773.WeylInv
import Submission.E773.ChirpLinear3

/-!
# A common major-arc denominator on one root chart

The three leading coefficients on horizontal, vertical and diagonal slices
are `A`, `B`, `A+B+C`. Lift their rational approximations to a product
denominator `J`, then subtract to recover `C`. On the two coordinate slices
the fixed-row inverse for the chirp gives `P` and `R` at the *same* denominator
`J*J`. All estimates are for the unnormalized `Slicing3.rootSum`.
-/

namespace E773.AxisMajor3

open Finset Slicing3 Erdos773
open Erdos773.Dirichlet (distToInt distToInt_le_abs)

noncomputable section

private abbrev height (D : ℕ) : ℝ := (2*(D:ℝ))^250

/-- Absorb a fixed monomial loss in the working height. -/
private lemma budget {D k : ℕ} {c : ℝ} (hD : 1 ≤ D) (hc : c ≤ 2^250) (hk : k ≤ 250) :
    c*(D:ℝ)^k ≤ height D := by
  unfold height
  rw [mul_pow]
  exact mul_le_mul hc (pow_le_pow_right₀ (by exact_mod_cast hD) hk) (by positivity) (by positivity)

/-- An actual rational approximation at the specified denominator. Its
unscaled error does not increase on passing to a multiple. -/
private def AtDen (q : ℕ) (x ε : ℝ) : Prop := ∃ k : ℤ, |x-(k:ℝ)/q| ≤ ε

private lemma liftDen {q Q : ℕ} {x ε : ℝ} (hQ : 1 ≤ Q) (hd : q ∣ Q) (hx : AtDen q x ε) :
    AtDen Q x ε := by
  obtain ⟨r,rfl⟩ := hd
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul (by omega : q*r ≠ 0))
  obtain ⟨k,hk⟩ := hx
  exact ⟨k*(r:ℤ), by simpa only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_right _ _ hr] using hk⟩

private lemma subDen {q : ℕ} {x y ε δ : ℝ} (hx : AtDen q x ε) (hy : AtDen q y δ) :
    AtDen q (x-y) (ε+δ) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨i-j, ?_⟩
  rw [Int.cast_sub, sub_div, show x-y-((i:ℝ)/q-j/q) = (x-i/q)-(y-j/q) by ring]
  exact (abs_sub _ _).trans (add_le_add hi hj)

private lemma enlarge {q : ℕ} {x ε ε' : ℝ} (hx : AtDen q x ε) (h : ε ≤ ε') :
    AtDen q x ε' := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k,hk.trans h⟩

/-- Weyl inversion on one of the three bare intervals, still uniform in its
transverse label and its linear twist. -/
private lemma leading {Y D : ℕ} {Ω : Finset (ℤ × ℤ)} {d : Dir} {A B C P R : ℝ}
    (hD : 1 ≤ D) (hU : 0 < longU Y)
    (hs : HasSlice Y Ω d A B C P R ((longU Y:ℝ)/(144*D))) :
    ChirpLinear3.Major 2 (longU Y) (height D) (d.lead A B C) := by
  obtain ⟨t,_,a,L,_,hlen,_,_,hsum⟩ := hs
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hL : (L:ℝ) ≤ 5*(longU Y:ℝ) := by exact_mod_cast (show L ≤ 5*longU Y by omega)
  obtain ⟨q,hq,hq',hα⟩ := WeylInv.inverse_quadratic_exp (a := a) (β := d.tilt B C P R t)
    (C := 5) (E := 144*D) (by norm_num) (by linarith only [hDr]) (by exact_mod_cast hU) hL hsum
  have hsize : 40*(5*(144*(D:ℝ)))^2 ≤ height D := calc
    _ = (40*(5*144)^2)*(D:ℝ)^2 := by ring
    _ ≤ _ := budget hD (by norm_num) (by decide)
  have herr : 5120000*(5:ℝ)^8*(144*D)^10 ≤ height D := calc
    _ = (5120000*5^8*144^10)*(D:ℝ)^10 := by ring
    _ ≤ _ := budget hD (by norm_num) (by decide)
  exact ChirpLinear3.Major.of_distToInt hq (hq'.trans hsize)
    (hα.trans (div_le_div_of_nonneg_right herr (sq_nonneg _)))

/-- Lift before subtracting: no precision is lost to clearing denominators
inside the absolute (unscaled) approximation. -/
private lemma common_quad {A B C H U : ℝ} (hH : 3 ≤ H)
    (h₁ : ChirpLinear3.Major 2 U H A) (h₂ : ChirpLinear3.Major 2 U H B)
    (h₃ : ChirpLinear3.Major 2 U H (A+B+C)) :
    ∃ J : ℕ, 1 ≤ J ∧ (J:ℝ) ≤ H^3 ∧ AtDen J A (H^2/U^2) ∧
      AtDen J B (H^2/U^2) ∧ AtDen J C (H^2/U^2) := by
  obtain ⟨a,ha,ha',hA⟩ := h₁
  obtain ⟨b,hb,hb',hB⟩ := h₂
  obtain ⟨c,hc,hc',hS⟩ := h₃
  let J := a*b*c
  have hJ : 1 ≤ J := Nat.mul_pos (Nat.mul_pos ha hb) hc
  have hA' := liftDen (q := a) hJ ⟨b*c, by dsimp [J]; ring⟩ hA
  have hB' := liftDen (q := b) hJ ⟨a*c, by dsimp [J]; ring⟩ hB
  have hS' := liftDen (q := c) hJ ⟨a*b, by dsimp [J]; ring⟩ hS
  have hC := subDen (subDen hS' hA') hB'
  rw [show A+B+C-A-B = C by ring, show H/U^2+H/U^2+H/U^2 = (3*H)/U^2 by ring] at hC
  have h0 : 0 ≤ H := by linarith only [hH]
  have h3 : 3*H ≤ H^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hH h0
  have h1 : H ≤ H^2 := (by linarith only [h0] : H ≤ 3*H).trans h3
  refine ⟨J,hJ,?_,enlarge hA' (div_le_div_of_nonneg_right h1 (sq_nonneg _)),
    enlarge hB' (div_le_div_of_nonneg_right h1 (sq_nonneg _)),
    enlarge hC (div_le_div_of_nonneg_right h3 (sq_nonneg _))⟩
  calc
    (J:ℝ) = (a:ℝ)*b*c := by simp [J]
    _ ≤ H*H*H := by gcongr
    _ = _ := by ring

private lemma abs_of_mem_box {k : ℕ} {i : ℤ} (hi : i ∈ intBox k) : |(i:ℝ)| ≤ k := by
  exact_mod_cast (abs_le.mpr (mem_Icc.mp hi) : |i| ≤ (k:ℤ))

private lemma row_phase (α δ β : ℝ) (t i : ℤ) :
    chirp α (β+δ*(t:ℝ)) i = Dirichlet.e (α*(i:ℝ)^2 + δ*t*i + β*i) := by
  rw [chirp, E773.e, Dirichlet.e_eq_exp_I_mul, mul_comm Complex.I,
    show α*(i:ℝ)^2+δ*t*i+β*i = α*i^2+(β+δ*t)*i by ring]

/-- Use the mixed inverse on the very interval supplied by the coordinate
slice. Both inputs are already at denominator `J`, so it outputs `J*J`. -/
private lemma on_axis {Y J : ℕ} {a b t : ℤ} {α δ β E M : ℝ}
    (hU : 0 < longU Y) (hE : 1 ≤ E) (hM : 1 ≤ M) (hJ : 1 ≤ J)
    (hα : AtDen J α (M/(longU Y:ℝ)^2)) (hδ : AtDen J δ (M/(longU Y:ℝ)^2))
    (ht : t ∈ intBox (4*longU Y)) (hI : Ico a b ⊆ paramBox Y)
    (hsum : (longU Y:ℝ)/E ≤ ‖∑ i ∈ Ico a b, chirp α (β+δ*(t:ℝ)) i‖) :
    AtDen (J*J) β (2048*4^3*M*E^2/(longU Y:ℝ)) := by
  obtain ⟨k,hk⟩ := hα
  obtain ⟨l,hl⟩ := hδ
  apply ChirpLinear3.inverse_slice_Ico (a := a) (b := b) (m := t) (C := 4)
    (by norm_num) hE hM (by exact_mod_cast hU) hJ hJ hk hl
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using abs_of_mem_box ht
  · intro i hi
    have hb : |(i:ℝ)| ≤ ((2*longU Y:ℕ):ℝ) := abs_of_mem_box (hI hi)
    push_cast at hb
    linarith only [hb, Nat.cast_nonneg (α := ℝ) (longU Y)]
  · simpa only [row_phase] using hsum

private lemma scaled_dist {Q : ℕ} {x N V : ℝ} (hQ : 1 ≤ Q) (h : AtDen Q x (N/V)) :
    distToInt ((Q:ℝ)*x) ≤ (Q:ℝ)*N/V := by
  obtain ⟨k,hk⟩ := h
  have hne : (Q:ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  refine (distToInt_le_abs _ k).trans ?_
  rw [show (Q:ℝ)*x-(k:ℝ) = (Q:ℝ)*(x-(k:ℝ)/Q) by field_simp, abs_mul, Nat.abs_cast,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- A large root-masked sum forces all five coefficients onto major arcs with
one positive denominator. No assumption on the slopes or on the relative
sizes of `longU Y` and `D` is needed. -/
theorem rootSum_major {Y m n D : ℕ} {A B C P R : ℝ} (hD : 1 ≤ D) (hU : 0 < longU Y)
    (hbig : (longU Y:ℝ)^2/D ≤ ‖Slicing3.rootSum Y m n A B C P R‖) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (2*D)^3000 ∧
      distToInt ((q:ℝ)*A) ≤ (((2*D)^3000:ℕ):ℝ)/(longU Y:ℝ)^2 ∧
      distToInt ((q:ℝ)*B) ≤ (((2*D)^3000:ℕ):ℝ)/(longU Y:ℝ)^2 ∧
      distToInt ((q:ℝ)*C) ≤ (((2*D)^3000:ℕ):ℝ)/(longU Y:ℝ)^2 ∧
      distToInt ((q:ℝ)*P) ≤ (((2*D)^3000:ℕ):ℝ)/(longU Y:ℝ) ∧
      distToInt ((q:ℝ)*R) ≤ (((2*D)^3000:ℕ):ℝ)/(longU Y:ℝ) := by
  let H := height D
  let E := 144*(D:ℝ)
  let U : ℝ := longU Y
  have hUr : 0 < U := Nat.cast_pos.mpr hU
  have hDr : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hE : 1 ≤ E := by dsimp only [E]; linarith only [hDr]
  have hH : 3 ≤ H := by
    simpa only [pow_zero, mul_one] using budget (k := 0) (c := 3) hD (by norm_num) (by decide)
  have hH₁ : 1 ≤ H := by linarith only [hH]
  have slice := rootBox_slice_div hU (show 0 < (D:ℝ) by linarith only [hDr]) hbig
  obtain ⟨J,hJ,hJsize,hA,hB,hC⟩ := common_quad (A := A) (B := B) (C := C) hH
    (leading hD hU (slice .hor)) (leading hD hU (slice .ver)) (leading hD hU (slice .diag))
  let Q := J*J
  have hQ : 1 ≤ Q := Nat.mul_pos hJ hJ
  have hQsize : (Q:ℝ) ≤ H^6 := calc
    _ = (J:ℝ)^2 := by simp only [Q, sq, Nat.cast_mul]
    _ ≤ (H^3)^2 := pow_le_pow_left₀ (by positivity) hJsize 2
    _ = H^6 := (pow_mul H 3 2).symm
  have hp : AtDen Q P (2048*4^3*H^2*E^2/U) := by
    obtain ⟨t,ht,a,L,_,_,hI,_,hs⟩ := slice .hor
    exact on_axis hU hE (one_le_pow₀ hH₁) hJ hA hC ht hI hs
  have hr : AtDen Q R (2048*4^3*H^2*E^2/U) := by
    obtain ⟨t,ht,a,L,_,_,hI,_,hs⟩ := slice .ver
    exact on_axis hU hE (one_le_pow₀ hH₁) hJ hB hC ht hI hs
  have hlin : 2048*4^3*H^2*E^2 ≤ H^6 := calc
    _ = ((2048*4^3*144^2)*(D:ℝ)^2)*H^2 := by dsimp only [E]; ring
    _ ≤ H*H^2 := mul_le_mul_of_nonneg_right (budget hD (by norm_num) (by decide)) (sq_nonneg H)
    _ = H^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ hH₁ (by decide)
  have finish {x N V : ℝ} (hx : AtDen Q x (N/V)) (hN : N ≤ H^6) (hV : 0 ≤ V) :
      distToInt ((Q:ℝ)*x) ≤ H^12/V := by
    refine (scaled_dist hQ (enlarge hx (div_le_div_of_nonneg_right hN hV))).trans
      (div_le_div_of_nonneg_right ?_ hV)
    calc (Q:ℝ)*H^6 ≤ H^6*H^6 := mul_le_mul_of_nonneg_right hQsize (by positivity)
         _ = H^12 := by ring
  have quad {x : ℝ} (hx : AtDen J x (H^2/U^2)) :=
    finish (liftDen hQ (show J ∣ Q from ⟨J,rfl⟩) hx) (pow_le_pow_right₀ hH₁ (by decide)) (sq_nonneg U)
  have hcast : (((2*D)^3000:ℕ):ℝ) = H^12 := by
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    exact pow_mul _ 250 12
  have hb : (Q:ℝ) ≤ (((2*D)^3000:ℕ):ℝ) :=
    (hQsize.trans (pow_le_pow_right₀ hH₁ (by decide : 6 ≤ 12))).trans_eq hcast.symm
  refine ⟨Q,hQ,by exact_mod_cast hb,?_⟩
  rw [hcast]
  exact ⟨quad hA, quad hB, quad hC, finish hp hlin hUr.le, finish hr hlin hUr.le⟩

end
end E773.AxisMajor3

namespace E773
export AxisMajor3 (rootSum_major)
end E773
