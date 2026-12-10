import Submission.E773.AnchorCS6

/-! Exact finite Fourier expansion of the integer-plane lag in `E773.signedLag6`.
The relation is detected on the whole signed cube, with a single common frequency.
No support or primitivity assumption is needed for this finite Fourier identity. -/

namespace E773
open Finset IntegerBox773
open scoped BigOperators
noncomputable section

/-- The `j`th point of the complete `q`-grid in the additive circle. -/
def gridFrac6 (q j : ℕ) : T := (((j : ℝ) / q : ℝ) : T)

/-- Orthogonality on the grid, including for negative integer frequencies. -/
theorem sum_gridFrac6 {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ∑ j ∈ range q, e (n • gridFrac6 q j) = if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar (x * (n : ZMod q)) := by
      refine sum_nbij' (fun j : ℕ => (j : ZMod q)) ZMod.val (by simp) ?_ ?_ ?_ ?_
      · intro x _; exact mem_range.mpr (ZMod.val_lt x)
      · intro j hj; exact ZMod.val_natCast_of_lt (mem_range.mp hj)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro j _
        change e _ = e (ZMod.toAddCircle ((j : ZMod q) * (n : ZMod q)))
        apply congrArg e
        rw [mul_comm, ← zsmul_eq_mul, map_zsmul, ZMod.toAddCircle_natCast]
        rfl
    _ = _ := by
      simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      split_ifs <;> simp

/-- The integer relation on the three remaining rows (in slot order 3,4,1). -/
def planeError6 (a : Ang) (t : Tr) : ℤ := D a * t.1 - U a * t.2.1 - V a * t.2.2

/-- The no-alias estimate on the *symmetric* box. It also holds for signed frames. -/
theorem abs_planeError6_le (N : ℕ) (a : Ang) {t : Tr} (ht : t ∈ triBox N) :
    |planeError6 a t| ≤ 3 * D a * N := by
  have hD : 0 ≤ D a := by dsimp [D]; positivity
  have hU : |U a| ≤ D a := by
    rw [abs_le]; dsimp [D, U]; constructor <;> nlinarith [sq_nonneg a.1, sq_nonneg a.2]
  have hV : |V a| ≤ D a := by
    rw [abs_le]; dsimp [D, V]; constructor <;> nlinarith [sq_nonneg (a.1+a.2), sq_nonneg (a.1-a.2)]
  have bd {c n : ℤ} (hc : |c| ≤ D a) (hn : n ∈ roots N) : |c*n| ≤ D a * N := by
    rw [abs_mul]; exact mul_le_mul hc (abs_le.mpr (mem_Icc.mp hn)) (abs_nonneg _) hD
  obtain ⟨h₁, h₂₃⟩ := mem_product.mp ht
  obtain ⟨h₂, h₃⟩ := mem_product.mp h₂₃
  dsimp [planeError6]
  linarith [abs_sub (D a*t.1 - U a*t.2.1) (V a*t.2.2), abs_sub (D a*t.1) (U a*t.2.1),
    bd (abs_of_nonneg hD).le h₁, bd hU h₂, bd hV h₃]

/-- On this cube the plane congruence is precisely the integer plane equation. -/
theorem planeCongruence6 {N q : ℕ} (a : Ang) (hsize : 3 * D a * N < (q : ℤ))
    {t : Tr} (ht : t ∈ triBox N) : (q : ℤ) ∣ planeError6 a t ↔ planeError6 a t = 0 :=
  ⟨fun h => Int.eq_zero_of_abs_lt_dvd h ((abs_planeError6_le N a ht).trans_lt hsize),
    fun h => h ▸ dvd_zero _⟩

/-- Full character detector, with the minus sign arising from the convention in `W`. -/
theorem planeDetector6 {N q : ℕ} (hq : 0 < q) (a : Ang) (hsize : 3 * D a * N < (q : ℤ))
    {t : Tr} (ht : t ∈ triBox N) :
    ∑ j ∈ range q, e ((-planeError6 a t) • gridFrac6 q j) =
      if planeError6 a t = 0 then (q : ℂ) else 0 := by
  simp only [sum_gridFrac6 hq, dvd_neg, planeCongruence6 a hsize ht]

/-- A weighted detector for arbitrary complex data on the signed cube; the filter on
its right is the actual `planeSet` of the anchor calculation. -/
theorem sum_planeDetector6 {N q : ℕ} (hq : 0 < q) (a : Ang) (hsize : 3 * D a * N < (q : ℤ))
    (F : Tr → ℂ) :
    ∑ j ∈ range q, ∑ t ∈ triBox N, F t * e ((-planeError6 a t) • gridFrac6 q j) =
      (q : ℂ) * ∑ t ∈ planeSet N a.1 a.2, F t := by
  classical
  rw [sum_comm, planeSet, sum_filter, mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [← mul_sum, planeDetector6 hq a hsize ht]
  change _ = (q : ℂ) * (if planeError6 a t = 0 then F t else 0)
  split_ifs <;> ring

private lemma e_add_lag6 (s t : T) : e (s+t) = e s * e t := by
  simp only [e, AddChar.map_add_eq_mul, Circle.coe_mul]

private lemma phase_lag6 (a : Ang) (x y z : ℤ) (t : T) :
    e ((-x) • (D a • t)) * e ((-y) • ((-U a) • t)) * e ((-z) • ((-V a) • t)) =
      e ((-planeError6 a (x,y,z)) • t) := by
  rw [← e_add_lag6, ← e_add_lag6]
  simp only [← mul_smul, ← add_smul]
  congr 2
  dsimp [planeError6]
  ring

/-- The product at one common circle point, before summing over the grid. -/
private lemma triple_lag6 (N : ℕ) (a : Ang) (k : ℤ) (f₃ f₄ f₁ : RF) (s : T) :
    W N f₃ (D a*k) (D a • s) * W N f₄ (U a*k) ((-U a) • s) *
      W N f₁ (V a*k) ((-V a) • s) =
    (∑ t ∈ triBox N,
      ((dlt f₃ (D a*k) t.1 * dlt f₄ (U a*k) t.2.1 * dlt f₁ (V a*k) t.2.2 : ℝ) : ℂ) *
        e ((-planeError6 a t) • s)) / (N:ℂ)^3 := by
  simp only [W, div_mul_div_comm, show (N:ℂ)^3 = (N:ℂ)*N*N by ring]
  congr 1
  rw [mul_assoc, sum_mul_sum (f := fun n => ((f₄ (n + U a*k)*f₄ n : ℝ) : ℂ) * e ((-n) • ((-U a) • s))),
    sum_mul_sum]
  simp only [triBox, sum_product, mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro z _
  rw [← phase_lag6]
  simp only [dlt, Complex.ofReal_mul]
  ring

/-- The signed, normalized lag Fourier identity (3). A *single* grid index is shared
by all three slots. The base sums on both sides are on `box N`; hence no hypothesis
about support (positive, negative, or symmetric) or about the signs of `a,k` is needed. -/
theorem signedLagFourier6 {N q : ℕ} (hq : 0 < q) (a : Ang) (hsize : 3 * D a * N < (q : ℤ))
    (k : ℤ) (f₃ f₄ f₁ : RF) :
    (signedLag6 N a k f₃ f₄ f₁ : ℂ) = ((D a:ℂ) * N / q) *
      ∑ j ∈ range q,
        W N f₃ (D a*k) (D a • gridFrac6 q j) * W N f₄ (U a*k) ((-U a) • gridFrac6 q j) *
          W N f₁ (V a*k) ((-V a) • gridFrac6 q j) := by
  simp_rw [triple_lag6, ← sum_div]
  rw [sum_planeDetector6 hq a hsize]
  simp only [signedLag6, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_sum]
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp

/-- Unsigned upper bound. Taking absolute values does not decorrelate the three
frequencies, and does not require positivity of the physical summands. -/
theorem absSignedLagFourier6 {N q : ℕ} (hq : 0 < q) (a : Ang) (hsize : 3 * D a * N < (q : ℤ))
    (k : ℤ) (f₃ f₄ f₁ : RF) :
    |signedLag6 N a k f₃ f₄ f₁| ≤ ((D a:ℝ) * N / q) *
      ∑ j ∈ range q,
        ‖W N f₃ (D a*k) (D a • gridFrac6 q j)‖ * ‖W N f₄ (U a*k) ((-U a) • gridFrac6 q j)‖ *
          ‖W N f₁ (V a*k) ((-V a) • gridFrac6 q j)‖ := by
  have hd : (0:ℝ) ≤ D a := by dsimp [D]; push_cast; positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, signedLagFourier6 hq a hsize k,
    norm_mul, norm_div, norm_mul, Complex.norm_intCast, abs_of_nonneg hd, Complex.norm_natCast,
    Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_mul] using norm_sum_le (range q) (fun j =>
    W N f₃ (D a*k) (D a • gridFrac6 q j) * W N f₄ (U a*k) ((-U a) • gridFrac6 q j) *
      W N f₁ (V a*k) ((-V a) • gridFrac6 q j))

/-- Real derivative coefficients allow a simultaneous frequency reflection in any
individual Wigner *norm* (not in the signed complex identity). -/
theorem norm_W_negFreqLag6 (N : ℕ) (f : RF) (h : ℤ) (s : T) :
    ‖W N f h (-s)‖ = ‖W N f h s‖ := by
  have ec (t : T) : e (-t) = (starRingEnd ℂ) (e t) := by
    simp only [e, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hc : W N f h (-s) = (starRingEnd ℂ) (W N f h s) := by
    simp only [W, smul_neg, ec, map_div₀, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_natCast]
  rw [hc, Complex.norm_conj]

/-- Direct triangle adapter for a signed lag, with all three displayed frequency
coordinates using the same sign. This changes only the real-norm bound. -/
theorem signedLagLeFourier6 {N q : ℕ} (hq : 0 < q) (a : Ang) (hsize : 3 * D a * N < (q : ℤ))
    (k : ℤ) (f₃ f₄ f₁ : RF) :
    signedLag6 N a k f₃ f₄ f₁ ≤ ((D a:ℝ) * N / q) *
      ∑ j ∈ range q,
        ‖W N f₃ (D a*k) (D a • gridFrac6 q j)‖ * ‖W N f₄ (U a*k) (U a • gridFrac6 q j)‖ *
          ‖W N f₁ (V a*k) (V a • gridFrac6 q j)‖ := by
  apply (le_abs_self _).trans
  simpa only [neg_smul, norm_W_negFreqLag6] using absSignedLagFourier6 hq a hsize k f₃ f₄ f₁

/-- Reflection of a box-supported input. The phase is retained here because removing
it in a signed sum would be incorrect. The affine index change is `n ↦ -(n+h)`;
zero extension, not cyclic wrapping, justifies it. -/
theorem W_mirrorLag6 {N : ℕ} (f : RF) (hf : supp (box N) f) (h : ℤ) (s : T) :
    W N (fun n => f (-n)) h s = e (h • s) * W N f h (-s) := by
  let R (n : ℤ) := -(n+h)
  let L (n : ℤ) := ((f (R n) * f (-n) : ℝ) : ℂ) * e ((-n) • s)
  let G (m : ℤ) := e (h • s) * (((f (m+h)*f m : ℝ) : ℂ) * e ((-m) • (-s)))
  have inv : Function.Involutive R := by intro n; dsimp [R]; omega
  have eqv (n : ℤ) : L n = G (R n) := by
    have hh : -n = h + R n := by dsimp [R]; omega
    have ht : (-R n) • (-s) = R n • s := by simp
    simp only [L, G, ht, show R n + h = -n by dsimp [R]; omega]
    rw [show e ((-n) • s) = e (h • s) * e (R n • s) by rw [hh, add_smul, e_add_lag6]]
    push_cast
    ring
  have hL (n : ℤ) (hn : L n ≠ 0) : R n ∈ box N := by
    by_contra hnot
    exact hn (by simp [L, hf _ hnot])
  have hG (m : ℤ) (hm : G m ≠ 0) : R m ∈ box N := by
    by_contra hnot
    have hm' : m+h ∉ box N := by
      intro hm'
      obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
      exact hnot (mem_Icc.mpr ⟨by dsimp [R]; omega, by dsimp [R]; omega⟩)
    exact hm (by simp [G, hf _ hm'])
  simp only [W, ← mul_div_assoc, mul_sum]
  congr 1
  change ∑ n ∈ box N, L n = ∑ m ∈ box N, G m
  apply sum_bij_ne_zero (fun n _ _ => R n)
  · intro n _ hn; exact hL n hn
  · intro n _ _ m _ _ he; exact inv.injective he
  · intro m _ hm
    exact ⟨R m, hG m hm, by rwa [eqv, inv m], inv m⟩
  · intro n _ _; exact eqv n

/-- Signed identity for the reflected and swapped spectators, written entirely with
unreflected Wigner inputs. Their two reflection phases multiply to `e ((V²k) • s)`.
This phase disappears only after taking norms. -/
theorem signedLagFourierMirror6 {N q : ℕ} (hq : 0 < q) (a : Ang)
    (hsize : 3 * D a * N < (q : ℤ)) (k : ℤ) (f₃ f₄ f₂ : RF)
    (hf₃ : supp (box N) f₃) (hf₄ : supp (box N) f₄) :
    (signedLag6 N a k (fun n => f₄ (-n)) (fun n => f₃ (-n)) f₂ : ℂ) = ((D a:ℂ) * N / q) *
      ∑ j ∈ range q, e (((V a)^2*k) • gridFrac6 q j) *
        W N f₄ (D a*k) ((-D a) • gridFrac6 q j) * W N f₃ (U a*k) (U a • gridFrac6 q j) *
          W N f₂ (V a*k) ((-V a) • gridFrac6 q j) := by
  rw [signedLagFourier6 hq a hsize]
  congr 1
  apply sum_congr rfl; intro j _
  have heq : (V a)^2*k = (D a*k)*(D a) + (U a*k)*(-U a) := by dsimp [D, U, V]; ring
  rw [W_mirrorLag6 _ hf₄, W_mirrorLag6 _ hf₃, heq, add_smul, e_add_lag6]
  simp only [mul_smul, neg_smul, neg_neg]
  ring

/-- Norm bound in the mirrored `f₂` test: the two spectators are reversed and
swapped on the physical side, but the spectral side uses the *original* functions,
shifts `(Dk,Uk,Vk)`, and the same unsigned common frequency parameter. Only the
two functions that are actually reflected need support in the signed box. -/
theorem absSignedLagFourierMirror6 {N q : ℕ} (hq : 0 < q) (a : Ang)
    (hsize : 3 * D a * N < (q : ℤ)) (k : ℤ) (f₃ f₄ f₂ : RF)
    (hf₃ : supp (box N) f₃) (hf₄ : supp (box N) f₄) :
    |signedLag6 N a k (fun n => f₄ (-n)) (fun n => f₃ (-n)) f₂| ≤ ((D a:ℝ) * N / q) *
      ∑ j ∈ range q,
        ‖W N f₄ (D a*k) (D a • gridFrac6 q j)‖ * ‖W N f₃ (U a*k) (U a • gridFrac6 q j)‖ *
          ‖W N f₂ (V a*k) (V a • gridFrac6 q j)‖ := by
  have en (s : T) : ‖e s‖ = 1 := Circle.norm_coe _
  simpa only [W_mirrorLag6 _ hf₄, W_mirrorLag6 _ hf₃, norm_mul, en, one_mul, neg_smul, neg_neg,
    norm_W_negFreqLag6] using
      absSignedLagFourier6 hq a hsize k (fun n => f₄ (-n)) (fun n => f₃ (-n)) f₂

end
end E773
