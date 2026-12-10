import Submission.E773.GramDefs
import Submission.E773.GramSnap

/-! Major-arc comparison for an ordered pair and its lifted Gram row.
The rational factors are sampled exactly; only residual real phases and the
root cutoffs enter the variation estimate. -/
noncomputable section
namespace E773.Gram
open Finset Complex

namespace Major

theorem e_add (a b : ℝ) : e (a+b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast; ring

theorem e_star (a : ℝ) : star (e a) = e (-a) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat, map_ofNat]; ring

theorem e_norm (a : ℝ) : ‖e a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def ratWave (q : ℕ) (a : ℤ) : ℂ := e ((a : ℝ)/q)

theorem ratWave_congr {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : a ≡ b [ZMOD (q:ℤ)]) :
    ratWave q a = ratWave q b := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hh : (b:ℝ) - a = (q:ℝ)*k := by exact_mod_cast hk
  have hq' : (q:ℝ) ≠ 0 := by positivity
  have eqn : (b:ℝ)/q = a/q + k := by field_simp; linarith
  simp [ratWave, eqn, e_add, e_int]

def ratPoly (r : Rat3) (u w : ℤ) : ℤ := r.A * (u^2+w^2) + r.B*u + r.C*w

theorem ratPoly_congr (r : Rat3) (u : ℤ) {v w : ℤ} (h : v ≡ w [ZMOD (r.q:ℤ)]) :
    ratWave r.q (ratPoly r u v) = ratWave r.q (ratPoly r u w) := by
  apply ratWave_congr r.q_pos
  exact (((((h.pow 2).add_left (u^2)).mul_left r.A).add_right _).add (h.mul_left r.C))

def residual (b : Pair) (r : Rat3) (u v : ℝ) : ℝ :=
  (sig b-r.A/(r.q:ℝ))*(u^2+v^2) + (linP b-r.B/(r.q:ℝ))*u + (linH b-r.C/(r.q:ℝ))*v

def mask (Y : ℕ) (u v : ℝ) : ℂ := cut Y (u+v) * cut Y (u-v)

def rowRat (m : ℕ) (r : Rat3) (x y : ℤ) : ℂ :=
  ratWave r.q (ratPoly r ((m:ℤ)*x) (m.gcdA r.q * y))

theorem liftAt_eq (Y m : ℕ) (b : Pair) (r : Rat3) (x y : ℤ) :
    liftAt Y m b r x y =
      mask Y (m*(x:ℝ)) ((y:ℝ)/m) * e (residual b r (m*(x:ℝ)) ((y:ℝ)/m)) *
      rowRat m r x y * e (tau b*(x:ℝ)*(y:ℝ)) := by
  unfold liftAt residual mask rowRat ratWave ratPoly
  push_cast; congr 3; ring

/-- Even when the carrier is irrational, the lift agrees exactly on `m ℤ`. -/
theorem liftAt_mul (Y m : ℕ) (b : Pair) (r : Rat3) (x z : ℤ)
    (hm : 0 < m) (hc : m.Coprime r.q) :
    liftAt Y m b r x ((m:ℤ)*z) = val Y b.1 ((m:ℤ)*x+z) * val Y b.2 ((m:ℤ)*x-z) := by
  have hh : (m:ℤ)*m.gcdA r.q ≡ 1 [ZMOD (r.q:ℤ)] := by
    simpa [hc.gcd_eq_one] using Int.gcd_a_modEq m r.q
  have hv : m.gcdA r.q*((m:ℤ)*z) ≡ z [ZMOD (r.q:ℤ)] := by
    simpa [mul_left_comm, mul_assoc] using hh.mul_right z
  rw [liftAt_eq, rowRat, ratPoly_congr r _ hv]
  unfold mask val chirp residual ratWave ratPoly
  push_cast
  have hmr : (m:ℝ) ≠ 0 := by positivity
  simp only [mul_div_cancel_left₀ _ hmr]
  rw [show ∀ a b c d : ℂ, a*b*(c*d)=a*c*(b*d) by intros; ring]
  simp only [mul_assoc, ← e_add]
  congr 3; unfold sig linP linH tau; ring

end Major

/-- Exact sampling at the common product coordinate. -/
theorem liftAt_sample {Y m n : ℕ} {b : Pair} {r : Rat3} (hm : 0 < m)
    (hc : m.Coprime r.q) (x v : ℤ) :
    liftAt Y m b r x ((m:ℤ)*n*v) = pairAt Y m n b x v := by
  rw [mul_assoc, Major.liftAt_mul _ _ _ _ _ _ hm hc]; rfl

namespace Major

theorem palette_spec {Y m : ℕ} (hm : m ∈ palette Y) : m.Prime ∧ m ≤ Y ∧ Y ≤ 2*m := by
  simpa [palette, and_assoc, and_left_comm, and_comm] using hm

theorem palette_coprime {Y m q : ℕ} (hm : m ∈ palette Y) (hq : 0 < q) (h : 2*q < Y) :
    m.Coprime q := by
  obtain ⟨hp, -, hr⟩ := palette_spec hm
  exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hq hd; omega)

private theorem val_bound {Y : ℕ} {a : Atom} {z : ℤ} (h : val Y a z ≠ 0) :
    |z| ≤ (rootN Y : ℤ) := by
  have hcut := left_ne_zero_of_mul h
  simp only [cut, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hcut
  exact_mod_cast hcut.2

theorem pairAt_bound {Y m n : ℕ} {b : Pair} {x v : ℤ} (h : pairAt Y m n b x v ≠ 0) :
    |(n:ℤ)*v| ≤ (rootN Y : ℤ) := by
  have ha := abs_le.mp (val_bound (left_ne_zero_of_mul h))
  have hb := abs_le.mp (val_bound (right_ne_zero_of_mul h))
  unfold L1 at ha; unfold L2 at hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two root cutoffs force a sample into the big box, without assuming an
artificial cutoff on the original parameter. -/
theorem sample_mem_bigBox {Y m n : ℕ} {b : Pair} {x v : ℤ}
    (hm : m ≤ Y) (h : pairAt Y m n b x v ≠ 0) : (m:ℤ)*n*v ∈ bigBox Y := by
  have h' := pairAt_bound h
  have h'' : |(m:ℤ)*n*v| ≤ (rootN Y:ℤ)*Y := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (Int.natCast_nonneg m), mul_comm (rootN Y:ℤ)]
    exact mul_le_mul (by exact_mod_cast hm) h' (abs_nonneg _) (Int.natCast_nonneg _)
  simpa [bigBox, intBox] using abs_le.mp h''

theorem sample_mem_paramBox {Y m n : ℕ} {b : Pair} {x v : ℤ}
    (hn : n ∈ palette Y) (h : pairAt Y m n b x v ≠ 0) : v ∈ paramBox Y := by
  obtain ⟨hp,-, hYn⟩ := palette_spec hn
  have hn' : (0:ℤ) < n := by exact_mod_cast hp.pos
  have h' := pairAt_bound h
  rw [abs_mul, abs_of_nonneg hn'.le] at h'
  have hN : rootN Y = longU Y * Y := by rfl
  have h'' : (rootN Y:ℤ) ≤ n * ((2:ℤ)*longU Y) := by
    rw [hN, Nat.cast_mul]; have hh : (Y:ℤ) ≤ 2*(n:ℤ) := by exact_mod_cast hYn
    nlinarith [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg (longU Y))]
  simpa [paramBox, intBox] using abs_le.mp ((le_of_mul_le_mul_left (h'.trans h'') hn') : |v| ≤ _)

def cross (Y m n : ℕ) (b c : Pair) (r s : Rat3) (x y : ℤ) : ℂ :=
  liftAt Y m b r x y * star (liftAt Y n c s x y)

theorem sample_sum {Y m n : ℕ} {b c : Pair} {r s : Rat3}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hr : m.Coprime r.q) (hs : n.Coprime s.q)
    (x : ℤ) :
    (∑ v ∈ paramBox Y, pairAt Y m n b x v * star (pairAt Y n m c x v)) =
    ∑ y ∈ bigBox Y, if ((m*n:ℕ):ℤ) ∣ y then cross Y m n b c r s x y else 0 := by
  have hp := (palette_spec hm).1.pos
  have hn' := (palette_spec hn).1.pos
  have ht : ((m*n:ℕ):ℤ) ≠ 0 := by positivity
  have eqf (v : ℤ) : cross Y m n b c r s x (((m*n:ℕ):ℤ)*v) =
      pairAt Y m n b x v * star (pairAt Y n m c x v) := by
    rw [cross, Nat.cast_mul, liftAt_sample hp hr, mul_comm (m:ℤ) n, liftAt_sample hn' hs]
  apply sum_bij_ne_zero (fun v _ _ => ((m*n:ℕ):ℤ)*v)
  · intro v _ hv
    simpa only [Nat.cast_mul] using sample_mem_bigBox (palette_spec hm).2.1 (left_ne_zero_of_mul hv)
  · intro v _ _ w _ _ h
    exact mul_left_cancel₀ ht h
  · intro y _ hy
    split_ifs at hy with hd
    · obtain ⟨v,rfl⟩ := hd
      rw [eqf] at hy
      exact ⟨v,sample_mem_paramBox hn (left_ne_zero_of_mul hy),hy,rfl⟩
    · contradiction
  · intro v _ _
    rw [if_pos (dvd_mul_right _ _), eqf]



def tv (f : ℕ → ℂ) (L : ℕ) : ℝ := ∑ i ∈ range L, ‖f (i+1)-f i‖

theorem tv_sub (f g : ℕ → ℂ) (L : ℕ) :
    tv (fun i => f i-g i) L ≤ tv f L + tv g L := by
  unfold tv; rw [← sum_add_distrib]; apply sum_le_sum; intro i _
  calc
    _ = ‖(f (i+1)-f i)-(g (i+1)-g i)‖ := by congr 1; ring
    _ ≤ _ := norm_sub_le _ _

theorem tv_add (f g : ℕ → ℂ) (L : ℕ) :
    tv (fun i => f i+g i) L ≤ tv f L + tv g L := by
  unfold tv; rw [← sum_add_distrib]; apply sum_le_sum; intro i _
  calc
    _ = ‖(f (i+1)-f i)+(g (i+1)-g i)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _

theorem tv_mul (f g : ℕ → ℂ) (L : ℕ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    tv (fun i => f i*g i) L ≤ tv f L + tv g L := by
  unfold tv; rw [← sum_add_distrib]; apply sum_le_sum; intro i _
  calc
    _ = ‖(f (i+1)-f i)*g (i+1)+ f i*(g (i+1)-g i)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul]; apply add_le_add
      · simpa using mul_le_mul_of_nonneg_left (hg (i+1)) (norm_nonneg (f (i+1)-f i))
      · simpa using mul_le_mul_of_nonneg_right (hf i) (norm_nonneg (g (i+1)-g i))

theorem tv_star (f : ℕ → ℂ) (L : ℕ) : tv (fun i => star (f i)) L = tv f L := by
  simp only [tv, ← star_sub, norm_star]

theorem tv_mono_real (f : ℕ → ℝ) (L : ℕ) (hf : Monotone f) :
    tv (fun i => (f i : ℂ)) L = f L - f 0 := by
  unfold tv; convert sum_range_sub f L using 1
  apply sum_congr rfl; intro i _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _)))]

private def gate (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

private theorem gate_tv (P : ℕ → Prop) [DecidablePred P] (hP : ∀ i j, i ≤ j → P i → P j) (L : ℕ) :
    tv (fun i => (gate (P i) : ℂ)) L ≤ 1 := by
  rw [tv_mono_real]
  · unfold gate; split_ifs <;> norm_num
  · intro i j hij; by_cases h : P i
    · simp [gate, h, hP _ _ hij h]
    · simp [gate, h]; split_ifs <;> norm_num

theorem cut_norm (Y : ℕ) (u : ℝ) : ‖cut Y u‖ ≤ 1 := by
  unfold cut; split_ifs <;> simp

theorem cut_star (Y : ℕ) (u : ℝ) : star (cut Y u) = cut Y u := by
  unfold cut; split_ifs <;> simp

theorem cut_neg (Y : ℕ) (u : ℝ) : cut Y (-u) = cut Y u := by simp [cut]

private theorem cut_gates (Y : ℕ) (z : ℝ) : cut Y z =
    ((gate (-(rootN Y:ℝ) ≤ z) : ℂ) - (gate (0 ≤ z) : ℂ)) +
      ((gate (0 < z) : ℂ) - (gate ((rootN Y:ℝ) < z) : ℂ)) := by
  have hN : (0:ℝ) ≤ rootN Y := by positivity
  unfold cut gate
  split_ifs <;> norm_num at * <;> simp_all [abs_le] <;> grind

/-- A cut along a monotone path costs at most four jumps: the two endpoints
and both sides of the single deleted value zero. -/
theorem cut_tv (Y : ℕ) (z : ℕ → ℝ) (L : ℕ) (hz : Monotone z) : tv (fun i => cut Y (z i)) L ≤ 4 := by
  simp_rw [cut_gates]; apply (tv_add _ _ L).trans
  apply (add_le_add (tv_sub _ _ L) (tv_sub _ _ L)).trans
  have h₁ := gate_tv (fun i => -(rootN Y:ℝ) ≤ z i) (fun _ _ h h' => h'.trans (hz h)) L
  have h₂ := gate_tv (fun i => (0:ℝ) ≤ z i) (fun _ _ h h' => h'.trans (hz h)) L
  have h₃ := gate_tv (fun i => (0:ℝ) < z i) (fun _ _ h h' => h'.trans_le (hz h)) L
  have h₄ := gate_tv (fun i => (rootN Y:ℝ) < z i) (fun _ _ h h' => h'.trans_le (hz h)) L
  linarith

theorem mask_norm (Y : ℕ) (u v : ℝ) : ‖mask Y u v‖ ≤ 1 := by
  simpa [mask, norm_mul] using mul_le_mul (cut_norm Y (u+v)) (cut_norm Y (u-v)) (norm_nonneg _) zero_le_one

theorem mask_star (Y : ℕ) (u v : ℝ) : star (mask Y u v) = mask Y u v := by
  simp only [mask, star_mul, cut_star]; ring

theorem mask_tv (Y : ℕ) (u : ℝ) (v : ℕ → ℝ) (L : ℕ) (hv : Monotone v) :
    tv (fun i => mask Y u (v i)) L ≤ 8 := by
  unfold mask; apply (tv_mul _ _ L (fun _ => cut_norm _ _) (fun _ => cut_norm _ _)).trans
  have h := cut_tv Y (fun i => u + v i) L (fun i j h => add_le_add (le_refl u) (hv h))
  have h' := cut_tv Y (fun i => v i - u) L (fun i j h => sub_le_sub_right (hv h) u)
  have eqn (i : ℕ) : cut Y (u-v i) = cut Y (v i-u) := by rw [← cut_neg Y (v i-u), neg_sub]
  simp only [eqn]; linarith

/-- Lipschitz bound for the normalized exponential. -/
theorem e_lip (a b : ℝ) : ‖e a - e b‖ ≤ 8 * |a-b| := by
  have hh : e a - e b = (e (a-b) - 1)*e b := by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel]
  rw [hh,norm_mul,e_norm,mul_one]
  have he := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(a-b))
  calc
    _ ≤ ‖2*Real.pi*(a-b)‖ := by simpa only [e, mul_comm I] using he
    _ ≤ _ := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

/-- An accumulated Lipschitz estimate on a monotone path, with exact telescoping. -/
theorem e_tv_of_lip (v F : ℕ → ℝ) (L : ℕ) (K : ℝ)
    (h : ∀ i < L, |F (i+1)-F i| ≤ K*(v (i+1)-v i)) :
    tv (fun i => e (F i)) L ≤ (8*K)*(v L - v 0) := by
  calc
    _ ≤ ∑ i ∈ range L, 8 * (K*(v (i+1)-v i)) := by
          apply sum_le_sum; intro i hi
          exact (e_lip _ _).trans (mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (by norm_num))
    _ = _ := by simp_rw [← mul_assoc, ← mul_sum]; rw [sum_range_sub]

/-- Variation of the small residual, uniform in the short coordinate `u`.
Only the quadratic sum and linear difference of the two atoms affect it. -/
theorem residual_tv {Y H : ℕ} {b : Pair} {r : Rat3} (hb : fits Y H b r)
    (u : ℝ) (v : ℕ → ℝ) (L : ℕ) (hv : Monotone v)
    (hbound : ∀ i ≤ L, |v i| ≤ 2*(rootN Y:ℝ)) :
    tv (fun i => e (residual b r u (v i))) L ≤ 160 * (H:ℝ) := by
  let N : ℝ := rootN Y
  let A := sig b - r.A/(r.q:ℝ)
  let B := linH b - r.C/(r.q:ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hA : |A| * N^2 ≤ H := hb.2.1
  have hB : |B| * N ≤ H := hb.2.2.2
  have hh : ∀ i < L, |residual b r u (v (i+1))-residual b r u (v i)| ≤
      (|A| * (4*N) + |B|) * (v (i+1)-v i) := by
    intro i hi
    have hd : 0 ≤ v (i+1)-v i := sub_nonneg.mpr (hv (Nat.le_succ i))
    have hs : |v (i+1)+v i| ≤ 4*N :=
      (abs_add_le ..).trans (by linarith [hbound (i+1) hi, hbound i hi.le])
    rw [show residual b r u (v (i+1))-residual b r u (v i) =
      (A*(v (i+1)+v i)+B)*(v (i+1)-v i) by dsimp [A,B,residual]; ring, abs_mul, abs_of_nonneg hd]
    apply mul_le_mul_of_nonneg_right _ hd
    apply (abs_add_le ..).trans; rw [abs_mul]
    gcongr
  apply (e_tv_of_lip v _ L _ hh).trans
  have hL := abs_le.mp (hbound L le_rfl)
  have h0 := abs_le.mp (hbound 0 (Nat.zero_le _))
  have hv' : v L - v 0 ≤ 4*N := by linarith
  calc
    _ ≤ (8*(|A| * (4*N)+|B|))*(4*N) := mul_le_mul_of_nonneg_left hv' (by positivity)
    _ ≤ _ := by nlinarith only [hA,hB]


def rowArch (Y m : ℕ) (b : Pair) (r : Rat3) (x y : ℤ) : ℂ :=
  mask Y (m*(x:ℝ)) ((y:ℝ)/m) * e (residual b r (m*(x:ℝ)) ((y:ℝ)/m))

theorem liftAt_row (Y m : ℕ) (b : Pair) (r : Rat3) (x y : ℤ) :
    liftAt Y m b r x y = rowArch Y m b r x y * rowRat m r x y * e (tau b*(x:ℝ)*(y:ℝ)) :=
  liftAt_eq ..

def crossRat (m n q : ℕ) (r s : Rat3) (a x y : ℤ) : ℂ :=
  rowRat m r x y * star (rowRat n s x y) * ratWave q (a*x*y)

def crossArch (Y m n : ℕ) (b c : Pair) (r s : Rat3) (θ : ℝ) (x y : ℤ) : ℂ :=
  rowArch Y m b r x y * star (rowArch Y n c s x y) * e (θ*(x:ℝ)*(y:ℝ))

theorem cross_factor (Y m n q : ℕ) (b c : Pair) (r s : Rat3) (a x y : ℤ) :
    cross Y m n b c r s x y = crossArch Y m n b c r s (tau b-tau c-a/(q:ℝ)) x y *
      crossRat m n q r s a x y := by
  have hh : e (tau b*(x:ℝ)*(y:ℝ)) * star (e (tau c*(x:ℝ)*(y:ℝ))) =
      e ((tau b-tau c-a/(q:ℝ))*(x:ℝ)*(y:ℝ)) * ratWave q (a*x*y) := by
    rw [e_star, ← e_add, ratWave, ← e_add]; congr 1; push_cast; ring
  simp only [cross, liftAt_row, star_mul, crossArch, crossRat]
  linear_combination (rowArch Y m b r x y * star (rowArch Y n c s x y) * rowRat m r x y *
    star (rowRat n s x y)) * hh

theorem rowRat_norm (m : ℕ) (r : Rat3) (x y : ℤ) : ‖rowRat m r x y‖ = 1 := e_norm _

theorem crossRat_norm (m n q : ℕ) (r s : Rat3) (a x y : ℤ) : ‖crossRat m n q r s a x y‖ = 1 := by
  simp only [crossRat,norm_mul,norm_star,rowRat_norm,ratWave,e_norm,mul_one]

theorem rowRat_congr (m : ℕ) (r : Rat3) (x : ℤ) {y z : ℤ} (h : y ≡ z [ZMOD (r.q:ℤ)]) :
    rowRat m r x y = rowRat m r x z := ratPoly_congr r _ (h.mul_left _)

theorem crossRat_congr (m n q : ℕ) (hq : 0 < q) (r s : Rat3) (a x : ℤ) {y z : ℤ}
    (h : y ≡ z [ZMOD ((r.q*s.q*q:ℕ):ℤ)]) :
    crossRat m n q r s a x y = crossRat m n q r s a x z := by
  have h₁ := h.of_dvd (show (r.q:ℤ) ∣ ((r.q*s.q*q:ℕ):ℤ) by push_cast; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h₂ := h.of_dvd (show (s.q:ℤ) ∣ ((r.q*s.q*q:ℕ):ℤ) by push_cast; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h₃ := h.of_dvd (show (q:ℤ) ∣ ((r.q*s.q*q:ℕ):ℤ) by push_cast; exact dvd_mul_left _ _)
  rw [crossRat, crossRat, rowRat_congr m r x h₁, rowRat_congr n s x h₂, ratWave_congr hq (h₃.mul_left (a*x))]

theorem abs_intBox {K : ℕ} {y : ℤ} (h : y ∈ intBox K) : |(y:ℝ)| ≤ (K:ℝ) := by
  exact_mod_cast abs_le.mpr (show -(K:ℤ) ≤ y ∧ y ≤ K from mem_Icc.mp h)

theorem rowArch_norm (Y m : ℕ) (b : Pair) (r : Rat3) (x y : ℤ) : ‖rowArch Y m b r x y‖ ≤ 1 := by
  simpa only [rowArch, norm_mul, e_norm, mul_one] using mask_norm Y (m*(x:ℝ)) ((y:ℝ)/m)

theorem rowArch_tv {Y H m : ℕ} {b : Pair} {r : Rat3} (hb : fits Y H b r)
    (hm : m ∈ palette Y) (x : ℤ) (z : ℕ → ℤ) (L : ℕ)
    (hz : Monotone z) (hbox : ∀ i ≤ L, z i ∈ bigBox Y) :
    tv (fun i => rowArch Y m b r x (z i)) L ≤ 8 + 160*(H:ℝ) := by
  let v : ℕ → ℝ := fun i => (z i:ℝ)/m
  let u : ℝ := m*(x:ℝ)
  have hm' : (0:ℝ) < m := by exact_mod_cast (palette_spec hm).1.pos
  have hm'' : (Y:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (palette_spec hm).2.2
  have hv : Monotone v := fun i j h => div_le_div_of_nonneg_right (by exact_mod_cast hz h) hm'.le
  have hv' : ∀ i ≤ L, |v i| ≤ 2*(rootN Y:ℝ) := by
    intro i hi
    have hy := abs_intBox (hbox i hi); rw [Nat.cast_mul] at hy
    rw [show v i = (z i:ℝ)/m from rfl, abs_div, abs_of_pos hm', div_le_iff₀ hm']
    nlinarith [mul_le_mul_of_nonneg_left hm'' (Nat.cast_nonneg (α:=ℝ) (rootN Y))]
  change tv (fun i => mask Y u (v i) * e (residual b r u (v i))) L ≤ _
  exact (tv_mul _ _ L (fun _ => mask_norm _ _ _) (fun _ => (e_norm _).le)).trans
    (add_le_add (mask_tv Y u v L hv) (residual_tv hb u v L hv hv'))

theorem gamma_tv {Y H : ℕ} {θ : ℝ} (hθ : |θ| * (rootN Y:ℝ)^2 ≤ H)
    {x : ℤ} (hx : x ∈ paramBox Y) (z : ℕ → ℤ) (L : ℕ)
    (hz : Monotone z) (hbox : ∀ i ≤ L, z i ∈ bigBox Y) :
    tv (fun i => e (θ*(x:ℝ)*(z i:ℝ))) L ≤ 32*(H:ℝ) := by
  have hx' := abs_intBox hx; rw [Nat.cast_mul, Nat.cast_ofNat] at hx'
  have hN : (longU Y:ℝ)*Y = (rootN Y:ℝ) := by exact_mod_cast (rfl : longU Y*Y = rootN Y)
  have h0 := abs_le.mp (abs_intBox (hbox 0 (Nat.zero_le _)))
  have hL := abs_le.mp (abs_intBox (hbox L le_rfl))
  have hs : (z L:ℝ) - z 0 ≤ 2*((rootN Y:ℝ)*Y) := by push_cast at hL h0; linarith
  apply (e_tv_of_lip (fun i => (z i:ℝ)) _ L |θ*(x:ℝ)| ?_).trans
  · calc
      _ ≤ (8*(|θ| * (2*(longU Y:ℝ)))) * (2*((rootN Y:ℝ)*Y)) := by
        rw [abs_mul]; gcongr
        exact sub_nonneg.mpr (by exact_mod_cast hz (Nat.zero_le L))
      _ = 32*(|θ| * (rootN Y:ℝ)^2) := by rw [← hN]; ring
      _ ≤ _ := by linarith only [hθ]
  · intro i _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hz (Nat.le_succ i) : (z i:ℝ) ≤ z (i+1)))]

theorem crossArch_norm (Y m n : ℕ) (b c : Pair) (r s : Rat3) (θ : ℝ) (x y : ℤ) :
    ‖crossArch Y m n b c r s θ x y‖ ≤ 1 := by
  simpa only [crossArch,norm_mul,norm_star,e_norm,mul_one,one_mul] using
    mul_le_mul (rowArch_norm Y m b r x y) (rowArch_norm Y n c s x y) (norm_nonneg _) zero_le_one

theorem crossArch_tv {Y H H' m n : ℕ} {b c : Pair} {r s : Rat3} {θ : ℝ}
    (hb : fits Y H b r) (hc : fits Y H c s) (hm : m ∈ palette Y) (hn : n ∈ palette Y)
    (hθ : |θ| * (rootN Y:ℝ)^2 ≤ H') {x : ℤ} (hx : x ∈ paramBox Y)
    (z : ℕ → ℤ) (L : ℕ) (hz : Monotone z) (hbox : ∀ i ≤ L, z i ∈ bigBox Y) :
    tv (fun i => crossArch Y m n b c r s θ x (z i)) L ≤ 16+320*(H:ℝ)+32*(H':ℝ) := by
  have hb' (i : ℕ) := rowArch_norm Y m b r x (z i)
  have hc' (i : ℕ) : ‖star (rowArch Y n c s x (z i))‖ ≤ 1 := by rw [norm_star]; apply rowArch_norm
  have hd (i : ℕ) := mul_le_mul (hb' i) (hc' i) (norm_nonneg _) zero_le_one
  unfold crossArch
  apply (tv_mul _ _ L (fun i => by rw [norm_mul]; simpa using hd i) (fun _ => (e_norm _).le)).trans
  apply (add_le_add (tv_mul _ _ L hb' hc') (gamma_tv hθ hx z L hz hbox)).trans
  rw [tv_star]; linarith only [rowArch_tv hb hm x z L hz hbox, rowArch_tv hc hn x z L hz hbox]


def boxPoint (K i : ℕ) : ℤ := -(K:ℤ)+i

theorem boxPoint_mono (K : ℕ) : Monotone (boxPoint K) := by
  intro i j hij; unfold boxPoint; omega

theorem boxPoint_mem (K : ℕ) {i : ℕ} (hi : i ≤ 2*K) : boxPoint K i ∈ intBox K := by
  apply mem_Icc.mpr; unfold boxPoint; omega

@[simp] theorem boxPoint_last (K : ℕ) : boxPoint K (2*K) = (K:ℤ) := by unfold boxPoint; omega

theorem sum_intBox {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℤ → M) :
    (∑ y ∈ intBox K, f y) = ∑ i ∈ range (2*K+1), f (boxPoint K i) := by
  simp only [intBox, Int.Icc_eq_finset_map, sum_map, Function.Embedding.trans_apply,
    addLeftEmbedding_apply, Nat.castEmbedding_apply, boxPoint]
  have h : ((K:ℤ)+1-(-(K:ℤ))).toNat = 2*K+1 := by omega
  rw [h]

/-- SNAP for a centered integer box, an arbitrary residue `a` (possibly negative),
and an integer-indexed rational multiplier. -/
theorem box_unthin (K q t : ℕ) (hq : 0 < q) (ht : 0 < t) (hcop : q.Coprime t)
    (a : ℤ) (s w : ℤ → ℂ) (hs : ∀ y, ‖s y‖ ≤ 1)
    (hper : ∀ y z : ℤ, y ≡ z [ZMOD (q:ℤ)] → s y = s z) :
    ‖(t:ℂ) * (∑ y ∈ intBox K, if y ≡ a [ZMOD (t:ℤ)] then w y * s y else 0) -
        ∑ y ∈ intBox K, w y * s y‖ ≤
      (q:ℝ)*t*((t:ℝ)+1)*(‖w (K:ℤ)‖ + tv (fun i => w (boxPoint K i)) (2*K)) := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero t := ⟨ht.ne'⟩
  let F : ZMod q → ℂ := fun z => s (boxPoint K z.val)
  have heq (i : ℕ) : F (i:ZMod q) = s (boxPoint K i) := by
    apply hper; unfold boxPoint; apply Int.ModEq.add_left
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp
  let R : ZMod t := (a:ZMod t)+(K:ZMod t)
  have hsel (i : ℕ) : ((i:ZMod t) = R) ↔ boxPoint K i ≡ a [ZMOD (t:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]; unfold boxPoint R; push_cast
    constructor <;> intro h <;> linear_combination h
  have h := MixedGram.grid_unthin q t hcop F (fun z => hs _) R (fun i => w (boxPoint K i)) (2*K+1)
  rw [mul_sum, ← sum_sub_distrib, sum_intBox]
  convert h using 1
  · congr 1; apply sum_congr rfl; intro i _
    simp only [heq, ← hsel]; split_ifs <;> ring
  · simp [tv]

/-- A normalized-error numerator estimate for one frozen short-coordinate row. -/
theorem row_compare {Y m n H H' q : ℕ} {b c : Pair} {r s : Rat3} {a : ℤ}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hb : fits Y H b r) (hc : fits Y H c s)
    (hq : 0 < q) (hH : 2*H < Y) (hQ : 2*q < Y)
    (hγ : |tau b - tau c - a/(q:ℝ)| * (rootN Y:ℝ)^2 ≤ H') {x : ℤ} (hx : x ∈ paramBox Y) :
    ‖((m*n:ℕ):ℂ) * (∑ v ∈ paramBox Y, pairAt Y m n b x v * star (pairAt Y n m c x v)) -
        ∑ y ∈ bigBox Y, cross Y m n b c r s x y‖ ≤
      ((r.q*s.q*q:ℕ):ℝ)*((m*n:ℕ):ℝ)*(((m*n:ℕ):ℝ)+1)*(17+320*(H:ℝ)+32*(H':ℝ)) := by
  let K := rootN Y*Y
  let Q := r.q*s.q*q
  let t := m*n
  let θ : ℝ := tau b-tau c-a/(q:ℝ)
  have hu (p : ℕ) (hp : p ∈ palette Y) : Q.Coprime p := by
    exact (((palette_coprime hp r.q_pos (by have := hb.1; omega)).symm.mul_left
      (palette_coprime hp s.q_pos (by have := hc.1; omega)).symm).mul_left
      (palette_coprime hp hq hQ).symm) -- factors in the small modulus
  have hr := palette_coprime hm r.q_pos (by have := hb.1; omega)
  have hs := palette_coprime hn s.q_pos (by have := hc.1; omega)
  have hQt := (hu m hm).mul_right (hu n hn)
  have ht : 0 < t := Nat.mul_pos (palette_spec hm).1.pos (palette_spec hn).1.pos
  have hqQ : 0 < Q := Nat.mul_pos (Nat.mul_pos r.q_pos s.q_pos) hq
  have h := box_unthin K Q t hqQ ht hQt 0 (crossRat m n q r s a x) (crossArch Y m n b c r s θ x)
      (fun y => (crossRat_norm ..).le) (fun _ _ h => crossRat_congr m n q hq r s a x h)
  rw [sample_sum hm hn hr hs x]
  apply le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (crossArch_norm Y m n b c r s θ x (K:ℤ))
      (crossArch_tv hb hc hm hn hγ hx (boxPoint K) (2*K) (boxPoint_mono K) (fun _ hi => boxPoint_mem K hi)))
    (by positivity : 0 ≤ (Q:ℝ)*(t:ℝ)*((t:ℝ)+1))) |>.trans ?_
  · simpa only [Int.modEq_zero_iff_dvd, bigBox, θ, ← cross_factor] using h
  · dsimp only [Q,t]; ring_nf; rfl


private theorem normalize_rows {ι : Type*} (I : Finset ι) (f g : ι → ℂ)
    (U t : ℕ) (A : ℝ) (hU : 0 < U) (ht : 0 < t)
    (h : ∀ i ∈ I, ‖(t:ℂ)*f i-g i‖ ≤ (t:ℝ)*A) :
    ‖(∑ i ∈ I, f i)/(U:ℂ)^2 - (∑ i ∈ I, g i)/((U:ℂ)^2*t)‖ ≤
      (I.card:ℝ)*A/(U:ℝ)^2 := by
  have hu' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have ht'' : (t:ℝ) ≠ 0 := by positivity
  calc
    _ = ‖(∑ i ∈ I, ((t:ℂ)*f i-g i))/((U:ℂ)^2*t)‖ := by
      congr 1; rw [sum_sub_distrib, ← mul_sum]; field_simp
    _ = ‖∑ i ∈ I, ((t:ℂ)*f i-g i)‖ / ((U:ℝ)^2*t) := by simp [norm_pow]
    _ ≤ (I.card:ℝ)*((t:ℝ)*A)/((U:ℝ)^2*t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (norm_sum_le _ _).trans
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h
    _ = _ := by field_simp

end Major

/-- **Major Gram comparison.** For each pair of palette axes (even if they
coincide), two kept ordered pairs with a major relative carrier agree on the
thin and dense grids up to a polynomial conductor loss times `Y⁻⁹⁷`.
Only the individual denominator bounds, not their product, must be < `Y/2`. -/
theorem thin_dense_major_strong {Y m n H H' : ℕ} {b c : Pair} {r s : Rat3}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hb : fits Y H b r) (hc : fits Y H c s)
    (hγ : Maj Y H' 2 (tau b - tau c)) (hH : 2*H < Y) (hH' : 2*H' < Y) :
    ‖thin Y m n b c - dense Y m n b c r s‖ ≤
      3200 * ((H:ℝ)+(H':ℝ)+1)^4 / (Y:ℝ)^97 := by
  obtain ⟨q,hq,hqH,a,hγ⟩ := hγ
  let D : ℝ := (H:ℝ)+(H':ℝ)+1
  let B : ℝ := 17+320*(H:ℝ)+32*(H':ℝ)
  let Q := r.q*s.q*q
  let t := m*n
  let f (x : ℤ) := ∑ v ∈ paramBox Y, pairAt Y m n b x v * star (pairAt Y n m c x v)
  let g (x : ℤ) := ∑ y ∈ bigBox Y, Major.cross Y m n b c r s x y
  have hY : 0 < Y := by omega
  have hU : 0 < longU Y := pow_pos hY _
  have ht : 0 < t := Nat.mul_pos (Major.palette_spec hm).1.pos (Major.palette_spec hn).1.pos
  have hrow (x : ℤ) (hx : x ∈ paramBox Y) := Major.row_compare hm hn hb hc hq hH (by omega) hγ hx
  have hmain := Major.normalize_rows (paramBox Y) f g (longU Y) t ((Q:ℝ)*((t:ℝ)+1)*B) hU ht (by
    intro x hx
    calc
      _ ≤ (Q:ℝ)*(t:ℝ)*((t:ℝ)+1)*B := hrow x hx
      _ = _ := by ring)
  have hcbox : (paramBox Y).card ≤ 5*longU Y := by
    simp only [paramBox,intBox,Int.card_Icc]; omega
  have hcard : ((paramBox Y).card:ℝ) ≤ 5*(longU Y:ℝ) := by exact_mod_cast hcbox
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQ : (Q:ℝ) ≤ D^3 := by
    have hrq : (r.q:ℝ) ≤ H := by exact_mod_cast hb.1
    have hsq : (s.q:ℝ) ≤ H := by exact_mod_cast hc.1
    have hqq : (q:ℝ) ≤ H' := by exact_mod_cast hqH
    dsimp only [Q]; push_cast
    rw [pow_succ, sq]
    gcongr <;> dsimp [D] <;> linarith
  have hYY : (1:ℝ) ≤ (Y:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hY : 1 ≤ (Y:ℝ))
  have htY : (t:ℝ)+1 ≤ 2*(Y:ℝ)^2 := by
    have hmn : t ≤ Y*Y := Nat.mul_le_mul (Major.palette_spec hm).2.1 (Major.palette_spec hn).2.1
    have hh : (t:ℝ) ≤ (Y:ℝ)*(Y:ℝ) := by exact_mod_cast hmn
    nlinarith only [hh,hYY]
  have hBD : B ≤ 320*D := by dsimp [B,D]; linarith
  calc
    _ ≤ ((paramBox Y).card:ℝ)*((Q:ℝ)*((t:ℝ)+1)*B)/(longU Y:ℝ)^2 := by
      simpa only [f,g,thin,dense,Major.cross,t,Nat.cast_mul,mul_assoc] using hmain
    _ ≤ (5*(longU Y:ℝ))*(D^3*(2*(Y:ℝ)^2)*(320*D))/(longU Y:ℝ)^2 := by gcongr
    _ = _ := by
      change 5*((Y^99:ℕ):ℝ)*(D^3*(2*(Y:ℝ)^2)*(320*D))/((Y^99:ℕ):ℝ)^2 = 3200*D^4/(Y:ℝ)^97
      push_cast
      field_simp; ring

/-- Convenient version with a single power saving in the palette scale. -/
theorem thin_dense_major {Y m n H H' : ℕ} {b c : Pair} {r s : Rat3}
    (hm : m ∈ palette Y) (hn : n ∈ palette Y) (hb : fits Y H b r) (hc : fits Y H c s)
    (hγ : Maj Y H' 2 (tau b - tau c)) (hH : 2*H < Y) (hH' : 2*H' < Y) :
    ‖thin Y m n b c - dense Y m n b c r s‖ ≤
      3200 * ((H:ℝ)+(H':ℝ)+1)^4 / (Y:ℝ) := by
  apply (thin_dense_major_strong hm hn hb hc hγ hH hH').trans
  have hy : 1 ≤ Y := by omega
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < Y))
  simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast hy : 1 ≤ (Y:ℝ)) (by decide : 1 ≤ 97)

end E773.Gram
