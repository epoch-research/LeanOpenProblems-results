import Mathlib

/-!
# Five-point determinant for square-divisor witnesses

Independent partial work towards the 1/5+epsilon range. This module does not
import the specification or use its theorems.
-/

namespace Independent208FivePoint

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Five-point matrix with rows `(1, d, d^2, k, d*k)`. -/
def witnessMatrix {R : Type*} [CommRing R] (d k : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  fun i => ![1, d i, (d i)^2, k i, d i * k i]

def vand3 {R : Type*} [CommRing R] (a b c : R) : R :=
  (b-a)*(c-a)*(c-b)

def vand4 {R : Type*} [CommRing R] (a b c d : R) : R :=
  vand3 a b c*(d-a)*(d-b)*(d-c)

def vand5 {R : Type*} [CommRing R] (a b c d e : R) : R :=
  vand4 a b c d*(e-a)*(e-b)*(e-c)*(e-d)

/-- The ten-term Laplace expansion along the last two columns. -/
def pairExpansion {R : Type*} [CommRing R] (a b c d e p q r s t : R) : R :=
    (b-a)*vand3 c d e*p*q - (c-a)*vand3 b d e*p*r
  + (d-a)*vand3 b c e*p*s - (e-a)*vand3 b c d*p*t
  + (c-b)*vand3 a d e*q*r - (d-b)*vand3 a c e*q*s
  + (e-b)*vand3 a c d*q*t + (d-c)*vand3 a b e*r*s
  - (e-c)*vand3 a b d*r*t + (e-d)*vand3 a b c*s*t

/-- The expression above is exactly the ordinary matrix determinant. -/
theorem witnessMatrix_det_expansion {R : Type*} [CommRing R]
    (a b c d e p q r s t : R) :
    (witnessMatrix ![a,b,c,d,e] ![p,q,r,s,t]).det =
      pairExpansion a b c d e p q r s t := by
  simp [witnessMatrix, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three,
    Fin.sum_univ_succ, Fin.succAbove, pairExpansion, vand3]
  <;> ring

/-- The elementary symmetric cubic in four variables. -/
def sym3 {R : Type*} [CommRing R] (a b c d : R) : R :=
  a*b*c + a*b*d + a*c*d + b*c*d

/-- Linear-error coefficient after multiplying by the product of root squares. -/
def linearCoeff {R : Type*} [CommRing R] (z a b c d : R) : R :=
  vand4 a b c d * (z*sym3 a b c d - a*b*c*d)

/-- The quadratic-error term after clearing the five denominators. -/
def errorPairs {R : Type*} [CommRing R] (a b c d e p q r s t : R) : R :=
    (b-a)*vand3 c d e*c^2*d^2*e^2*p*q
  - (c-a)*vand3 b d e*b^2*d^2*e^2*p*r
  + (d-a)*vand3 b c e*b^2*c^2*e^2*p*s
  - (e-a)*vand3 b c d*b^2*c^2*d^2*p*t
  + (c-b)*vand3 a d e*a^2*d^2*e^2*q*r
  - (d-b)*vand3 a c e*a^2*c^2*e^2*q*s
  + (e-b)*vand3 a c d*a^2*c^2*d^2*q*t
  + (d-c)*vand3 a b e*a^2*b^2*e^2*r*s
  - (e-c)*vand3 a b d*a^2*b^2*d^2*r*t
  + (e-d)*vand3 a b c*a^2*b^2*c^2*s*t

/-- Complete algebraic expansion, with no ordering, positivity, or field
assumptions. The five `rᵢ` are arbitrary and encode the residuals. -/
theorem five_point_identity {R : Type*} [CommRing R]
    (a b c d e p q r s t X r₀ r₁ r₂ r₃ r₄ : R)
    (h₀ : a^2*p = X+r₀) (h₁ : b^2*q = X+r₁)
    (h₂ : c^2*r = X+r₂) (h₃ : d^2*s = X+r₃)
    (h₄ : e^2*t = X+r₄) :
    (a^2*b^2*c^2*d^2*e^2) *
      (witnessMatrix ![a,b,c,d,e] ![p,q,r,s,t]).det =
      X^2*vand5 a b c d e + X*(
        -r₀*linearCoeff a b c d e + r₁*linearCoeff b a c d e
        -r₂*linearCoeff c a b d e + r₃*linearCoeff d a b c e
        -r₄*linearCoeff e a b c d) +
      errorPairs a b c d e r₀ r₁ r₂ r₃ r₄ := by
  rw [witnessMatrix_det_expansion]
  have hmain : (a^2*b^2*c^2*d^2*e^2)*pairExpansion a b c d e p q r s t =
      errorPairs a b c d e (a^2*p) (b^2*q) (c^2*r) (d^2*s) (e^2*t) := by
    dsimp [pairExpansion, errorPairs]
    ring
  rw [hmain, h₀, h₁, h₂, h₃, h₄]
  dsimp [errorPairs, linearCoeff, sym3, vand3, vand4, vand5]
  ring

/-- Uniform bound for a three-point Vandermonde from pairwise span bounds. -/
lemma vand3_abs_le (L a b c : ℝ) (hL : 0 ≤ L)
    (h₁ : |b-a| ≤ L) (h₂ : |c-a| ≤ L) (h₃ : |c-b| ≤ L) :
    |vand3 a b c| ≤ L^3 := by
  dsimp [vand3]
  rw [abs_mul, abs_mul]
  calc
    _ ≤ L*L*L := by gcongr
    _ = L^3 := by ring

/-- Uniform bound for a four-point Vandermonde. -/
lemma vand4_abs_le (L a b c d : ℝ) (hL : 0 ≤ L)
    (h₁ : |b-a| ≤ L) (h₂ : |c-a| ≤ L) (h₃ : |c-b| ≤ L)
    (h₄ : |d-a| ≤ L) (h₅ : |d-b| ≤ L) (h₆ : |d-c| ≤ L) :
    |vand4 a b c d| ≤ L^6 := by
  dsimp [vand4]
  rw [abs_mul, abs_mul, abs_mul]
  have hv := vand3_abs_le L a b c hL h₁ h₂ h₃
  calc
    _ ≤ L^3*L*L*L := by gcongr
    _ = L^6 := by ring

/-- Uniform bound for a five-point Vandermonde. -/
lemma vand5_abs_le (L a b c d e : ℝ) (hL : 0 ≤ L)
    (h₁ : |b-a| ≤ L) (h₂ : |c-a| ≤ L) (h₃ : |c-b| ≤ L)
    (h₄ : |d-a| ≤ L) (h₅ : |d-b| ≤ L) (h₆ : |d-c| ≤ L)
    (h₇ : |e-a| ≤ L) (h₈ : |e-b| ≤ L) (h₉ : |e-c| ≤ L)
    (h₁₀ : |e-d| ≤ L) : |vand5 a b c d e| ≤ L^10 := by
  dsimp [vand5]
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  have hv := vand4_abs_le L a b c d hL h₁ h₂ h₃ h₄ h₅ h₆
  calc
    _ ≤ L^6*L*L*L*L := by gcongr
    _ = L^10 := by ring

/-- The linear-error coefficient is bounded uniformly in the roots. -/
lemma linearCoeff_abs_le (D L z a b c d : ℝ)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hz : 0 ≤ z ∧ z ≤ 2*D) (ha : 0 ≤ a ∧ a ≤ 2*D)
    (hb : 0 ≤ b ∧ b ≤ 2*D) (hc : 0 ≤ c ∧ c ≤ 2*D)
    (hd : 0 ≤ d ∧ d ≤ 2*D) (hv : |vand4 a b c d| ≤ L^6) :
    |linearCoeff z a b c d| ≤ 80*L^6*D^4 := by
  rcases hz with ⟨hz0, hz⟩
  rcases ha with ⟨ha0, ha⟩
  rcases hb with ⟨hb0, hb⟩
  rcases hc with ⟨hc0, hc⟩
  rcases hd with ⟨hd0, hd⟩
  have hABC : a*b*c ≤ (2*D)^3 := by
    calc
      _ ≤ (2*D)*(2*D)*(2*D) := by gcongr
      _ = _ := by ring
  have hABD : a*b*d ≤ (2*D)^3 := by
    calc
      _ ≤ (2*D)*(2*D)*(2*D) := by gcongr
      _ = _ := by ring
  have hACD : a*c*d ≤ (2*D)^3 := by
    calc
      _ ≤ (2*D)*(2*D)*(2*D) := by gcongr
      _ = _ := by ring
  have hBCD : b*c*d ≤ (2*D)^3 := by
    calc
      _ ≤ (2*D)*(2*D)*(2*D) := by gcongr
      _ = _ := by ring
  have hsym0 : 0 ≤ sym3 a b c d := by dsimp [sym3]; positivity
  have hsym : sym3 a b c d ≤ 4*(2*D)^3 := by dsimp [sym3]; linarith
  have hprod0 : 0 ≤ a*b*c*d := by positivity
  have hprod : a*b*c*d ≤ (2*D)^4 := by
    calc
      _ ≤ (2*D)*(2*D)*(2*D)*(2*D) := by gcongr
      _ = _ := by ring
  have hZ : z*sym3 a b c d ≤ (2*D)*(4*(2*D)^3) := by gcongr
  have hdiff : |z*sym3 a b c d - a*b*c*d| ≤ 80*D^4 := by
    have hZ0 : 0 ≤ z*sym3 a b c d := by positivity
    have heq1 : (2*D)*(4*(2*D)^3) = 64*D^4 := by ring
    have heq2 : (2*D)^4 = 16*D^4 := by ring
    rw [heq1] at hZ
    rw [heq2] at hprod
    rw [abs_le]
    constructor <;> linarith
  dsimp [linearCoeff]
  rw [abs_mul]
  calc
    _ ≤ L^6*(80*D^4) := by gcongr
    _ = 80*L^6*D^4 := by ring

/-- One quadratic residual term in the cleared five-point determinant. -/
lemma one_error_pair_abs_le (D L H Δ a b c r s : ℝ)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hΔ : |Δ| ≤ L) (hv : |vand3 a b c| ≤ L^3)
    (ha : 0 ≤ a ∧ a ≤ 2*D) (hb : 0 ≤ b ∧ b ≤ 2*D)
    (hc : 0 ≤ c ∧ c ≤ 2*D) (hr : |r| ≤ H) (hs : |s| ≤ H) :
    |Δ*vand3 a b c*a^2*b^2*c^2*r*s| ≤ 64*H^2*L^4*D^6 := by
  rcases ha with ⟨ha0, ha⟩
  rcases hb with ⟨hb0, hb⟩
  rcases hc with ⟨hc0, hc⟩
  have ha2 : a^2 ≤ (2*D)^2 := by gcongr
  have hb2 : b^2 ≤ (2*D)^2 := by gcongr
  have hc2 : c^2 ≤ (2*D)^2 := by gcongr
  simp only [abs_mul, abs_of_nonneg (sq_nonneg a),
    abs_of_nonneg (sq_nonneg b), abs_of_nonneg (sq_nonneg c)]
  calc
    _ ≤ L*(L^3)*(2*D)^2*(2*D)^2*(2*D)^2*H*H := by gcongr
    _ = 64*H^2*L^4*D^6 := by ring

/-- Triangle inequality for the five linear-error terms. -/
lemma abs_linear_five (A B C D E M : ℝ)
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hC : |C| ≤ M)
    (hD : |D| ≤ M) (hE : |E| ≤ M) :
    |-A+B-C+D-E| ≤ 5*M := by
  have h₁ := abs_sub (-A+B-C+D) E
  have h₂ := abs_add_le (-A+B-C) D
  have h₃ := abs_sub (-A+B) C
  have h₄ := abs_add_le (-A) B
  rw [abs_neg] at h₄
  linarith

/-- Triangle inequality for the ten quadratic-error terms. -/
lemma abs_error_ten (A B C D E F G H I J M : ℝ)
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hC : |C| ≤ M)
    (hD : |D| ≤ M) (hE : |E| ≤ M) (hF : |F| ≤ M)
    (hG : |G| ≤ M) (hH : |H| ≤ M) (hI : |I| ≤ M)
    (hJ : |J| ≤ M) :
    |A-B+C-D+E-F+G+H-I+J| ≤ 10*M := by
  have h₁ := abs_add_le (A-B+C-D+E-F+G+H-I) J
  have h₂ := abs_sub (A-B+C-D+E-F+G+H) I
  have h₃ := abs_add_le (A-B+C-D+E-F+G) H
  have h₄ := abs_add_le (A-B+C-D+E-F) G
  have h₅ := abs_sub (A-B+C-D+E) F
  have h₆ := abs_add_le (A-B+C-D) E
  have h₇ := abs_sub (A-B+C) D
  have h₈ := abs_add_le (A-B) C
  have h₉ := abs_sub A B
  linarith

/-- A completely uniform five-point determinant estimate, in cleared-denominator
form. The cofactors can be arbitrary real numbers, and the residuals can have
either sign. All five roots lie in `[D,2D]` and have pairwise span at most L. -/
theorem five_point_cleared_bound (D L X H : ℝ) (d k : Fin 5 → ℝ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hroot : ∀ i, D ≤ d i ∧ d i ≤ 2*D)
    (hspan : ∀ i j, |d i - d j| ≤ L)
    (herr : ∀ i, |(d i)^2*k i-X| ≤ H) :
    |((d 0)^2*(d 1)^2*(d 2)^2*(d 3)^2*(d 4)^2) *
      (witnessMatrix d k).det| ≤
      X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6 := by
  let r : Fin 5 → ℝ := fun i => (d i)^2*k i-X
  have hr (i : Fin 5) : |r i| ≤ H := herr i
  have hrel (i : Fin 5) : (d i)^2*k i = X+r i := by dsimp [r]; ring
  have hbound (i : Fin 5) : 0 ≤ d i ∧ d i ≤ 2*D :=
    ⟨(le_of_lt hD).trans (hroot i).1, (hroot i).2⟩
  have hv3 (i j k : Fin 5) : |vand3 (d i) (d j) (d k)| ≤ L^3 :=
    vand3_abs_le L _ _ _ hL (hspan j i) (hspan k i) (hspan k j)
  have hv4 (i j k l : Fin 5) : |vand4 (d i) (d j) (d k) (d l)| ≤ L^6 :=
    vand4_abs_le L _ _ _ _ hL (hspan j i) (hspan k i) (hspan k j)
      (hspan l i) (hspan l j) (hspan l k)
  have hv5 : |vand5 (d 0) (d 1) (d 2) (d 3) (d 4)| ≤ L^10 :=
    vand5_abs_le L _ _ _ _ _ hL (hspan 1 0) (hspan 2 0) (hspan 2 1)
      (hspan 3 0) (hspan 3 1) (hspan 3 2) (hspan 4 0) (hspan 4 1)
      (hspan 4 2) (hspan 4 3)
  have hlinear (i j k l m : Fin 5) :
      |r i*linearCoeff (d i) (d j) (d k) (d l) (d m)| ≤ 80*H*L^6*D^4 := by
    have hh := linearCoeff_abs_le D L (d i) (d j) (d k) (d l) (d m)
      hD.le hL (hbound i) (hbound j) (hbound k) (hbound l) (hbound m) (hv4 j k l m)
    rw [abs_mul]
    calc
      _ ≤ H*(80*L^6*D^4) := by
        gcongr
        exact hr i
      _ = 80*H*L^6*D^4 := by ring
  have hpair (i j k l m : Fin 5) :
      |(d j-d i)*vand3 (d k) (d l) (d m)*(d k)^2*(d l)^2*(d m)^2*r i*r j|
        ≤ 64*H^2*L^4*D^6 :=
    one_error_pair_abs_le D L H (d j-d i) (d k) (d l) (d m) (r i) (r j)
      hD.le hL hH (hspan j i) (hv3 k l m) (hbound k) (hbound l) (hbound m) (hr i) (hr j)
  have hlin : |-r 0*linearCoeff (d 0) (d 1) (d 2) (d 3) (d 4)
      + r 1*linearCoeff (d 1) (d 0) (d 2) (d 3) (d 4)
      - r 2*linearCoeff (d 2) (d 0) (d 1) (d 3) (d 4)
      + r 3*linearCoeff (d 3) (d 0) (d 1) (d 2) (d 4)
      - r 4*linearCoeff (d 4) (d 0) (d 1) (d 2) (d 3)|
      ≤ 400*H*L^6*D^4 := by
    have hh := abs_linear_five
      (r 0*linearCoeff (d 0) (d 1) (d 2) (d 3) (d 4))
      (r 1*linearCoeff (d 1) (d 0) (d 2) (d 3) (d 4))
      (r 2*linearCoeff (d 2) (d 0) (d 1) (d 3) (d 4))
      (r 3*linearCoeff (d 3) (d 0) (d 1) (d 2) (d 4))
      (r 4*linearCoeff (d 4) (d 0) (d 1) (d 2) (d 3))
      (80*H*L^6*D^4) (hlinear 0 1 2 3 4) (hlinear 1 0 2 3 4)
      (hlinear 2 0 1 3 4) (hlinear 3 0 1 2 4) (hlinear 4 0 1 2 3)
    convert hh using 1 <;> ring
  have hquad : |errorPairs (d 0) (d 1) (d 2) (d 3) (d 4)
      (r 0) (r 1) (r 2) (r 3) (r 4)| ≤ 640*H^2*L^4*D^6 := by
    have hh := abs_error_ten
      ((d 1-d 0)*vand3 (d 2) (d 3) (d 4)*(d 2)^2*(d 3)^2*(d 4)^2*r 0*r 1)
      ((d 2-d 0)*vand3 (d 1) (d 3) (d 4)*(d 1)^2*(d 3)^2*(d 4)^2*r 0*r 2)
      ((d 3-d 0)*vand3 (d 1) (d 2) (d 4)*(d 1)^2*(d 2)^2*(d 4)^2*r 0*r 3)
      ((d 4-d 0)*vand3 (d 1) (d 2) (d 3)*(d 1)^2*(d 2)^2*(d 3)^2*r 0*r 4)
      ((d 2-d 1)*vand3 (d 0) (d 3) (d 4)*(d 0)^2*(d 3)^2*(d 4)^2*r 1*r 2)
      ((d 3-d 1)*vand3 (d 0) (d 2) (d 4)*(d 0)^2*(d 2)^2*(d 4)^2*r 1*r 3)
      ((d 4-d 1)*vand3 (d 0) (d 2) (d 3)*(d 0)^2*(d 2)^2*(d 3)^2*r 1*r 4)
      ((d 3-d 2)*vand3 (d 0) (d 1) (d 4)*(d 0)^2*(d 1)^2*(d 4)^2*r 2*r 3)
      ((d 4-d 2)*vand3 (d 0) (d 1) (d 3)*(d 0)^2*(d 1)^2*(d 3)^2*r 2*r 4)
      ((d 4-d 3)*vand3 (d 0) (d 1) (d 2)*(d 0)^2*(d 1)^2*(d 2)^2*r 3*r 4)
      (64*H^2*L^4*D^6) (hpair 0 1 2 3 4) (hpair 0 2 1 3 4)
      (hpair 0 3 1 2 4) (hpair 0 4 1 2 3) (hpair 1 2 0 3 4)
      (hpair 1 3 0 2 4) (hpair 1 4 0 2 3) (hpair 2 3 0 1 4)
      (hpair 2 4 0 1 3) (hpair 3 4 0 1 2)
    dsimp [errorPairs]
    convert hh using 1 <;> ring
  have hvecd : ![d 0,d 1,d 2,d 3,d 4] = d := by
    funext i; fin_cases i <;> simp
  have hveck : ![k 0,k 1,k 2,k 3,k 4] = k := by
    funext i; fin_cases i <;> simp
  have heq := five_point_identity (d 0) (d 1) (d 2) (d 3) (d 4)
    (k 0) (k 1) (k 2) (k 3) (k 4) X (r 0) (r 1) (r 2) (r 3) (r 4)
    (hrel 0) (hrel 1) (hrel 2) (hrel 3) (hrel 4)
  rw [hvecd, hveck] at heq
  rw [heq]
  have h0 : |X^2*vand5 (d 0) (d 1) (d 2) (d 3) (d 4)| ≤ X^2*L^10 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg X)]
    gcongr
  let S := -r 0*linearCoeff (d 0) (d 1) (d 2) (d 3) (d 4)
      + r 1*linearCoeff (d 1) (d 0) (d 2) (d 3) (d 4)
      - r 2*linearCoeff (d 2) (d 0) (d 1) (d 3) (d 4)
      + r 3*linearCoeff (d 3) (d 0) (d 1) (d 2) (d 4)
      - r 4*linearCoeff (d 4) (d 0) (d 1) (d 2) (d 3)
  have h1 : |X*S| ≤ 400*X*H*L^6*D^4 := by
    rw [abs_mul, abs_of_nonneg hX]
    calc
      _ ≤ X*(400*H*L^6*D^4) := by gcongr
      _ = _ := by ring
  change |X^2*vand5 (d 0) (d 1) (d 2) (d 3) (d 4) + X*S +
    errorPairs (d 0) (d 1) (d 2) (d 3) (d 4) (r 0) (r 1) (r 2) (r 3) (r 4)| ≤ _
  have ht₁ := abs_add_le (X^2*vand5 (d 0) (d 1) (d 2) (d 3) (d 4) + X*S)
    (errorPairs (d 0) (d 1) (d 2) (d 3) (d 4) (r 0) (r 1) (r 2) (r 3) (r 4))
  have ht₂ := abs_add_le (X^2*vand5 (d 0) (d 1) (d 2) (d 3) (d 4)) (X*S)
  linarith

/-- The product of the five root squares is at least `D^10`. -/
lemma roots_product_lower (D : ℝ) (d : Fin 5 → ℝ) (hD : 0 ≤ D)
    (hroot : ∀ i, D ≤ d i) :
    D^10 ≤ (d 0)^2*(d 1)^2*(d 2)^2*(d 3)^2*(d 4)^2 := by
  calc
    D^10 = D^2*D^2*D^2*D^2*D^2 := by ring
    _ ≤ (d 0)^2*(d 1)^2*(d 2)^2*(d 3)^2*(d 4)^2 := by
      gcongr <;> apply hroot

/-- Five-point determinant estimate with the scaling of the 1/5 argument.
The numerical constants are deliberately not optimized. -/
theorem five_point_bound (D L X H : ℝ) (d k : Fin 5 → ℝ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hroot : ∀ i, D ≤ d i ∧ d i ≤ 2*D)
    (hspan : ∀ i j, |d i - d j| ≤ L)
    (herr : ∀ i, |(d i)^2*k i-X| ≤ H) :
    |(witnessMatrix d k).det| ≤
      X^2*L^10/D^10 + 400*X*H*L^6/D^6 + 640*H^2*L^4/D^4 := by
  let P := (d 0)^2*(d 1)^2*(d 2)^2*(d 3)^2*(d 4)^2
  let B := X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6
  have hP : D^10 ≤ P := roots_product_lower D d hD.le (fun i => (hroot i).1)
  have hPpos : 0 < P := (pow_pos hD 10).trans_le hP
  have hcleared := five_point_cleared_bound D L X H d k hD hL hX hH hroot hspan herr
  change |P*(witnessMatrix d k).det| ≤ B at hcleared
  rw [abs_mul, abs_of_pos hPpos] at hcleared
  have hraw : |(witnessMatrix d k).det| ≤ B/D^10 := by
    apply (le_div_iff₀ (pow_pos hD 10)).2
    calc
      _ = D^10*|(witnessMatrix d k).det| := by ring
      _ ≤ P*|(witnessMatrix d k).det| := by gcongr
      _ ≤ B := hcleared
  calc
    |(witnessMatrix d k).det| ≤ B/D^10 := hraw
    _ = X^2*L^10/D^10 + 400*X*H*L^6/D^6 + 640*H^2*L^4/D^4 := by
      dsimp [B]
      field_simp
      <;> ring

/-- The real five-point matrix is the integer matrix viewed over the reals. -/
lemma witnessMatrix_intCast (d k : Fin 5 → ℤ) :
    (witnessMatrix d k).map (fun z : ℤ => (z : ℝ)) =
      witnessMatrix (fun i => (d i : ℝ)) (fun i => (k i : ℝ)) := by
  ext i j
  fin_cases j <;> simp [witnessMatrix]

/-- Integrality turns the quantitative estimate into vanishing. The roots and
cofactors are integers, while D, L, X and H may be arbitrary nonnegative reals.
The residual condition is two-sided; no primality is required. -/
theorem five_point_det_zero_of_small (D L X H : ℝ) (d k : Fin 5 → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H)
    (hroot : ∀ i, D ≤ (d i : ℝ) ∧ (d i : ℝ) ≤ 2*D)
    (hspan : ∀ i j, |(d i : ℝ) - (d j : ℝ)| ≤ L)
    (herr : ∀ i, |(d i : ℝ)^2*(k i : ℝ)-X| ≤ H)
    (hsmall : X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6 < D^10) :
    (witnessMatrix d k).det = 0 := by
  let dR : Fin 5 → ℝ := fun i => d i
  let kR : Fin 5 → ℝ := fun i => k i
  have hb := five_point_cleared_bound D L X H dR kR hD hL hX hH hroot hspan herr
  have hp := roots_product_lower D dR hD.le (fun i => (hroot i).1)
  let P := (dR 0)^2*(dR 1)^2*(dR 2)^2*(dR 3)^2*(dR 4)^2
  have hp' : D^10 ≤ P := hp
  have hp0 : 0 < P := (pow_pos hD 10).trans_le hp'
  change |P*(witnessMatrix dR kR).det| ≤ _ at hb
  rw [abs_mul, abs_of_pos hp0] at hb
  have hlt : |(witnessMatrix dR kR).det| < 1 := by
    by_contra hn
    have hone : 1 ≤ |(witnessMatrix dR kR).det| := le_of_not_gt hn
    have hh : P ≤ P*|(witnessMatrix dR kR).det| := by nlinarith
    linarith
  have hcast : (((witnessMatrix d k).det : ℤ) : ℝ) = (witnessMatrix dR kR).det := by
    rw [Int.cast_det, witnessMatrix_intCast]
  rw [← hcast, ← Int.cast_abs] at hlt
  have hltZ : |(witnessMatrix d k).det| < 1 := by exact_mod_cast hlt
  exact Int.abs_lt_one_iff.mp hltZ

end Independent208FivePoint
