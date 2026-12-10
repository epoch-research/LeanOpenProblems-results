import Submission.E773.GramDefs
import Submission.E773.GramSnap

/-! Integer-box snapping and basic phase estimates for the parity-row comparison.

The box and cutoff lemmas use the same proofs as the standalone `GramMajor`
comparison.  They live in a distinct namespace so either module can be installed
independently of the other.  No analytic inverse estimate is imported.
-/
noncomputable section
namespace E773.Gram.MeanGrid
open Finset Complex
theorem e_add (a b : ℝ) : e (a+b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast; ring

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

theorem palette_spec {Y m : ℕ} (hm : m ∈ palette Y) : m.Prime ∧ m ≤ Y ∧ Y ≤ 2*m := by
  simpa [palette, and_assoc, and_left_comm, and_comm] using hm

theorem palette_coprime {Y m q : ℕ} (hm : m ∈ palette Y) (hq : 0 < q) (h : 2*q < Y) :
    m.Coprime q := by
  obtain ⟨hp, -, hr⟩ := palette_spec hm
  exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hq hd; omega)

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


theorem abs_intBox {K : ℕ} {y : ℤ} (h : y ∈ intBox K) : |(y:ℝ)| ≤ (K:ℝ) := by
  exact_mod_cast abs_le.mpr (show -(K:ℤ) ≤ y ∧ y ≤ K from mem_Icc.mp h)

/-- Uniform total variation of an archimedean quadratic along a monotone path.
There is no bound on the constant term or on the number or lengths of the steps. -/
theorem quadratic_tv (A B C R : ℝ) (v : ℕ → ℝ) (L : ℕ) (hv : Monotone v)
    (hb : ∀ i ≤ L, |v i| ≤ R) :
    tv (fun i => e (A*(v i)^2 + B*v i + C)) L ≤ 16 * (2*|A| *R^2 + |B| *R) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hL : v L-v 0 ≤ 2*R := by
    have h₁ := abs_le.mp (hb L le_rfl)
    have h₂ := abs_le.mp (hb 0 (Nat.zero_le _))
    linarith
  calc
    _ ≤ (8*(|A| *(2*R)+|B|))*(v L-v 0) := by
      apply e_tv_of_lip v
      intro i hi
      have hd := sub_nonneg.mpr (hv (Nat.le_succ i))
      have hs : |v (i+1)+v i| ≤ 2*R := (abs_add_le ..).trans (by linarith [hb (i+1) hi, hb i hi.le])
      rw [show A*(v (i+1))^2+B*v (i+1)+C-(A*(v i)^2+B*v i+C) =
        (A*(v (i+1)+v i)+B)*(v (i+1)-v i) by ring, abs_mul, abs_of_nonneg hd]
      apply mul_le_mul_of_nonneg_right _ hd
      apply (abs_add_le ..).trans; rw [abs_mul]; gcongr
    _ ≤ (8*(|A| *(2*R)+|B|))*(2*R) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by ring

end E773.Gram.MeanGrid
