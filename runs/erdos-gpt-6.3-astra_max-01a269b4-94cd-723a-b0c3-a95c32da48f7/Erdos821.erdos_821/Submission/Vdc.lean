import Submission.Basic

/-!
# Van der Corput for logarithmic phases on progressions

We difference with widely spaced shifts, all multiples of the modulus. Thus every
nonzero difference has a useful lower bound on its step. The first derivative
estimate uses telescoping with the variable geometric denominator, and applies
directly to the residue-class indicator.
-/

noncomputable section
namespace E821
open Finset Real Filter
open scoped ComplexConjugate

namespace Vdc

lemma telescope {R : Type*} [AddCommGroup R] (z : ℕ → R) {A B : ℕ} (h : A ≤ B) (r : ℕ) :
    ∑ n ∈ Ico A B, (z (n + r) - z n) = ∑ i ∈ range r, (z (B+i) - z (A+i)) := by
  rw [sum_sub_distrib, sum_Ico_add', sum_Ico_eq_sub _ (Nat.add_le_add_right h r),
    sum_Ico_eq_sub _ h, sum_range_add, sum_range_add, sum_sub_distrib]
  abel

lemma boundary (z : ℕ → ℂ) {A B r : ℕ} (h : A ≤ B) {M : ℝ}
    (hz : ∀ n ∈ Ico A (B+r), ‖z n‖ ≤ M) :
    ‖∑ n ∈ Ico A B, (z (n+r) - z n)‖ ≤ r * (2*M) := by
  rw [telescope z h]
  calc
    _ ≤ ∑ _ ∈ range r, 2*M := by
      refine norm_sum_le_of_le _ fun i hi => (norm_sub_le _ _).trans ?_
      rw [two_mul]
      rw [mem_range] at hi
      exact add_le_add (hz _ (mem_Ico.mpr (by omega))) (hz _ (mem_Ico.mpr (by omega)))
    _ = _ := by simp

lemma chord {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) : x ≤ ‖e x - 1‖ := by
  have hs := Real.le_sin_mul (x := 2*x) (by linarith) (by linarith)
  rw [show π / 2 * (2*x) = π * x by ring] at hs
  rw [e, fourierChar_apply, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * π * x / 2 = π * x by ring, Real.norm_eq_abs]
  exact le_trans (by linarith) (le_abs_self _)

lemma chord_sub {x y : ℝ} (h : y ≤ x) : ‖e x - e y‖ ≤ 8 * (x-y) := by
  have he : e x - e y = (e (x-y) - 1) * e y := by
    rw [sub_mul, ← e_add, sub_add_cancel, one_mul]
  rw [he, norm_mul, norm_e, mul_one, e, fourierChar_apply, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by have : 0 ≤ x-y := sub_nonneg.mpr h; positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (sub_nonneg.mpr h)

def geom (x : ℝ) := (e x - 1)⁻¹

lemma geom_sub {x y : ℝ} (hy : 0 < y) (h : y ≤ x) (hx : x ≤ 1/2) :
    ‖geom y - geom x‖ ≤ 8 * (1/y - 1/x) := by
  have hx₀ := hy.trans_le h
  have cx := chord hx₀ hx
  have cy := chord hy (h.trans hx)
  rw [geom, geom, inv_sub_inv (norm_pos_iff.mp (hy.trans_le cy))
    (norm_pos_iff.mp (hx₀.trans_le cx)), sub_sub_sub_cancel_right, norm_div, norm_mul]
  calc
    _ ≤ 8 * (x-y) / (y*x) := by
      gcongr
      exact chord_sub h
    _ = _ := by field_simp

/-- A discrete first derivative test. `δ` is the increment on stepping by `q`.
The error made by shifting the geometric denominator telescopes in `1/δ`. -/
lemma first_test (z : ℕ → ℂ) (δ : ℕ → ℝ) {A B q : ℕ} (hab : A ≤ B)
    (hz : ∀ n, ‖z n‖ ≤ 1) (hstep : ∀ n, z (n+q) = z n * e (δ n))
    {l : ℝ} (hl : 0 < l) (hd : ∀ n ∈ Ico A (B+q), l ≤ δ n ∧ δ n ≤ 1/2)
    (hm : ∀ n ∈ Ico A B, δ (n+q) ≤ δ n) :
    ‖∑ n ∈ Ico A B, z n‖ ≤ 10 * q / l := by
  let v (n : ℕ) := z n * geom (δ n)
  have hv : ∀ n ∈ Ico A (B+q), ‖v n‖ ≤ 1/l := by
    intro n hn
    obtain ⟨lo,up⟩ := hd n hn
    unfold v
    rw [norm_mul, geom, norm_inv, ← one_div]
    exact (mul_le_of_le_one_left (by positivity) (hz n)).trans
      (one_div_le_one_div_of_le hl (lo.trans (chord (hl.trans_le lo) up)))
  have herr (n : ℕ) (hn : n ∈ Ico A B) :
      ‖v (n+q) - v n - z n‖ ≤ 8 * (1/δ (n+q) - 1/δ n) := by
    have h₀ := hm n hn
    rw [mem_Ico] at hn
    have hy := hl.trans_le (hd (n+q) (mem_Ico.mpr (by omega))).1
    have hx := (hd n (mem_Ico.mpr (by omega))).2
    have hnz := norm_pos_iff.mp ((hy.trans_le h₀).trans_le (chord (hy.trans_le h₀) hx))
    have htel : (z (n+q) - z n) * geom (δ n) = z n := by
      rw [hstep, ← mul_sub_one, geom, mul_inv_cancel_right₀ hnz]
    have h : v (n+q) - v n - z n = z (n+q) * (geom (δ (n+q)) - geom (δ n)) := by
      dsimp [v]
      linear_combination htel
    rw [h, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz _)).trans (geom_sub hy h₀ hx)
  have hvar : (∑ n ∈ Ico A B, (1/δ (n+q) - 1/δ n)) ≤ q * (1/l) := by
    rw [telescope (fun i => 1/δ i) hab q]
    calc
      _ ≤ ∑ _ ∈ range q, 1/l := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have ha := hl.trans_le (hd (A+i) (mem_Ico.mpr (by omega))).1
        exact (sub_le_self _ (by positivity)).trans
          (one_div_le_one_div_of_le hl (hd _ (mem_Ico.mpr (by omega))).1)
      _ = _ := by simp
  refine (norm_le_norm_sub_add _ (∑ n ∈ Ico A B, (v (n+q) - v n))).trans ?_
  rw [norm_sub_rev, ← sum_sub_distrib]
  refine (add_le_add (norm_sum_le_of_le _ herr) (boundary v hab hv)).trans ?_
  rw [← mul_sum]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hvar (by norm_num : (0:ℝ) ≤ 8)) _).trans_eq (by ring)

/-- The signed derivatives `D j = (-1)^j f^(j+1)` are positive. We allow room
for all the remaining shifts and for two steps of the first derivative test. -/
structure Control (m H A B : ℕ) (C U : ℝ) (f : ℝ → ℝ) (D : ℕ → ℝ → ℝ) : Prop where
  df : ∀ x : ℝ, 0 < x → HasDerivAt f (D 0 x) x
  dD : ∀ j (x : ℝ), 0 < x → HasDerivAt (D j) (-D (j+1) x) x
  bounds : ∀ j ≤ m+1, ∀ x : ℝ, A ≤ x → x ≤ B + ((m:ℝ)+2)*H →
    U / C / (H:ℝ)^(j+1) ≤ D j x ∧ D j x ≤ C * U / (H:ℝ)^(j+1)

lemma increment {f d : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (d x) x)
    {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ x+s ∧ f (x+s) - f x = d y * s := by
  obtain ⟨y, hy, h⟩ := exists_hasDerivAt_eq_slope f d (lt_add_of_pos_right x hs)
    (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hx.trans hz.1))
  rw [add_sub_cancel_left, eq_div_iff hs.ne'] at h
  exact ⟨y, hy.1.le, hy.2.le, h.symm⟩

def diff (s : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x - f (x+s)

variable {m H A B : ℕ} {C U : ℝ} {f : ℝ → ℝ} {D : ℕ → ℝ → ℝ}

lemma Control.inc (hf : Control m H A B C U f D) (j : ℕ) {x s : ℝ}
    (hx : 0 < x) (hs : 0 < s) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ x+s ∧ diff s (D j) x = D (j+1) y * s := by
  obtain ⟨y,hy,hy',e⟩ := increment (d := fun z => -D (j+1) z) (hf.dD j) hx hs
  exact ⟨y,hy,hy', by unfold diff; linarith⟩

/-- Differencing with shift `s` changes the size parameter from `U` to `U*s/H`. -/
lemma Control.shift (hf : Control (m+1) H A B C U f D) (ha : 0 < A)
    {p s : ℕ} (hs : 0 < s) (hp : p+s ≤ H) :
    Control m H (A+p) (B+p) C (U*s/H) (diff s f) (fun j => diff s (D j)) where
  df x hx := (hf.df x hx).fun_sub ((hf.df (x+s) (by positivity)).comp_add_const x s)
  dD j x hx := by
    unfold diff
    rw [neg_sub, ← neg_sub_neg]
    exact (hf.dD j x hx).fun_sub ((hf.dD j (x+s) (by positivity)).comp_add_const x s)
  bounds j hj x hx hx' := by
    push_cast at hx hx'
    obtain ⟨y,hy,hy',e⟩ := hf.inc j (x := x) (s := s)
      (by linarith [(Nat.cast_pos.mpr ha : (0:ℝ) < A), (Nat.cast_nonneg p : (0:ℝ) ≤ p)])
      (by positivity)
    have hps : (p:ℝ) + s ≤ H := by exact_mod_cast hp
    obtain ⟨l,r⟩ := hf.bounds (j+1) (by omega) y (by linarith) (by push_cast; linarith)
    rw [e]
    constructor
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right l (Nat.cast_nonneg s))
      rw [pow_succ (H:ℝ) (j+1)]
      exact le_of_eq (by ring)
    · refine (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg s)).trans_eq ?_
      rw [pow_succ (H:ℝ) (j+1)]
      ring

def logD (U : ℝ) (j : ℕ) (x : ℝ) := j.factorial * U / x^(j+1)

lemma log_control (hH : 0 < H) (ha : H ≤ A) (hb : B ≤ 2*H)
    (hu : 0 < U) (hc : ((m:ℝ)+4)^(m+2) ≤ C) (hc' : ((m+1).factorial:ℝ) ≤ C) :
    Control m H A B C U (fun x => U * log x) (logD U) where
  df x hx := by
    simpa [logD, div_eq_mul_inv] using (hasDerivAt_log hx.ne').const_mul U
  dD j x hx := by
    unfold logD
    convert! (hasDerivAt_const x ((j.factorial:ℝ) * U)).fun_div
      ((hasDerivAt_id' x).fun_pow (j+1)) (pow_ne_zero _ hx.ne') using 1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    rw [pow_succ, pow_succ, pow_succ]
    field_simp
    ring
  bounds j hj x hx hx' := by
    have hlow : (H:ℝ) ≤ x := (Nat.cast_le.mpr ha).trans hx
    have hpos : 0 < x := (Nat.cast_pos.mpr hH).trans_le hlow
    have hhigh : x ≤ ((m:ℝ)+4)*H := by
      have hh : (B:ℝ) ≤ 2*H := by exact_mod_cast hb
      linarith
    have hfac : (1:ℝ) ≤ j.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
    unfold logD
    constructor
    · rw [div_div]
      have hpow : x^(j+1) ≤ C * (H:ℝ)^(j+1) := by
        refine (pow_le_pow_left₀ hpos.le hhigh _).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by linarith : 1 ≤ (m:ℝ)+4)
          (by omega : j+1 ≤ m+2)).trans hc) (by positivity)
      exact (div_le_div_of_nonneg_left hu.le (by positivity) hpow).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_left hu.le hfac) (by positivity))
    · have hfj : (j.factorial:ℝ) ≤ C := (Nat.cast_le.mpr (Nat.factorial_le hj)).trans hc'
      have hcpos := hfac.trans hfj
      gcongr

def term (q b : ℕ) (f : ℝ → ℝ) (n : ℕ) : ℂ :=
  if n % q = b % q then e (f n) else 0

lemma norm_term (q b : ℕ) (f : ℝ → ℝ) (n : ℕ) : ‖term q b f n‖ ≤ 1 := by
  unfold term
  split <;> simp

lemma term_step (q b : ℕ) (f : ℝ → ℝ) (n : ℕ) :
    term q b f (n+q) = term q b f n * e (f (n+q:ℕ) - f n) := by
  simp only [term, Nat.add_mod_right]
  split
  · rw [← e_add, add_sub_cancel]
  · rw [zero_mul]

lemma term_corr (q b : ℕ) (f : ℝ → ℝ) (n : ℕ) {s : ℕ} (hs : q ∣ s) :
    term q b f n * conj (term q b f (n+s)) = term q b (diff s f) n := by
  have he : (n+s) % q = n % q := by
    rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hs, add_zero, Nat.mod_mod]
  simp only [term, he, Nat.cast_add, diff, e_sub]
  split <;> simp

lemma Control.first (hf : Control m H A B C U f D)
    (ha : 0 < A) (hab : A ≤ B) (hu : 0 < U) (hc : 0 < C)
    {q : ℕ} (hq : 0 < q) (hqH : q ≤ H) (b : ℕ) (hsmall : C * U / H * q ≤ 1/2) :
    ‖∑ n ∈ Ico A B, term q b f n‖ ≤ 10 * C * H / U := by
  have hh : 0 < H := hq.trans_le hqH
  have hq' : (0:ℝ) < q := by positivity
  have hqH' : (q:ℝ) ≤ H := by exact_mod_cast hqH
  have hm : (0:ℝ) ≤ (m:ℝ) * H := by positivity
  have hr (n : ℕ) (hn : n ∈ Ico A (B+q)) :
      0 < (n:ℝ) ∧ (A:ℝ) ≤ n ∧ (n:ℝ) + q ≤ B + ((m:ℝ)+2)*H := by
    obtain ⟨hn,hn'⟩ := mem_Ico.mp hn
    have hnb : (n:ℝ) < (B:ℝ) + q := by exact_mod_cast hn'
    exact ⟨Nat.cast_pos.mpr (ha.trans_le hn), Nat.cast_le.mpr hn, by linarith⟩
  refine (first_test _ (fun n => f (n+q:ℕ) - f n) hab (norm_term q b f) (term_step q b f)
    (l := U / C / H * q) (by positivity) ?_ ?_).trans_eq (by field_simp)
  · intro n hn
    obtain ⟨hn₀,hn₁,hn₂⟩ := hr n hn
    obtain ⟨y,hy,hy',ey⟩ := increment hf.df hn₀ hq'
    obtain ⟨l,r⟩ := hf.bounds 0 (by omega) y (hn₁.trans hy) (hy'.trans hn₂)
    simp only [zero_add, pow_one] at l r
    rw [Nat.cast_add, ey]
    exact ⟨mul_le_mul_of_nonneg_right l hq'.le, (mul_le_mul_of_nonneg_right r hq'.le).trans hsmall⟩
  · intro n hn
    rw [mem_Ico] at hn
    obtain ⟨hn₀,hn₁,_⟩ := hr n (mem_Ico.mpr (by omega))
    have hn₂ := (hr (n+q) (mem_Ico.mpr (by omega))).2.2
    rw [Nat.cast_add] at hn₂
    have hdiff : ∀ x : ℝ, 0 < x → HasDerivAt (diff q f) (diff q (D 0) x) x :=
      fun x hx => (hf.df x hx).fun_sub ((hf.df (x+q) (by positivity)).comp_add_const x q)
    obtain ⟨y,hy,hy',ey⟩ := increment hdiff hn₀ hq'
    obtain ⟨z,hz,hz',ez⟩ := hf.inc 0 (hn₀.trans_le hy) hq'
    have hpos := (hf.bounds 1 (by omega) z (by linarith) (by linarith)).1
    have hz₀ : 0 ≤ D 1 z := le_trans (by positivity) hpos
    rw [ez] at ey
    have hnn : 0 ≤ diff q f (n+q) - diff q f n := by rw [ey]; positivity
    simp only [diff] at hnn
    push_cast
    linarith

/-- The squared norm of the sum over shifts, expanded into correlations. -/
lemma moment (s : Finset ℕ) {K : ℕ} (z : ℕ → ℕ → ℂ) (hsize : s.card ≤ H)
    (hz : ∀ i n, ‖z i n‖ ≤ 1) {R : ℝ} (hr : 0 ≤ R)
    (hcorr : ∀ i j, i < j → j < K → ‖∑ n ∈ s, z i n * conj (z j n)‖ ≤ R) :
    ∑ n ∈ s, ‖∑ i ∈ range K, z i n‖^2 ≤ K * (H + (K:ℝ) * R) := by
  have expand (n : ℕ) : ‖∑ i ∈ range K, z i n‖^2 =
      ∑ i ∈ range K, ∑ j ∈ range K, (z i n * conj (z j n)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, sum_mul_sum]
    simp only [Complex.re_sum]
  have bound (i : ℕ) (hi : i ∈ range K) (j : ℕ) (hj : j ∈ range K) :
      ∑ n ∈ s, (z i n * conj (z j n)).re ≤ (if i = j then (H:ℝ) else 0) + R := by
    rw [← Complex.re_sum]
    refine (Complex.re_le_norm _).trans ?_
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      calc
        _ ≤ ∑ _ ∈ s, (1:ℝ) := by
          refine norm_sum_le_of_le _ fun n _ => ?_
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_one₀ (hz i n) (norm_nonneg _) (hz i n)
        _ ≤ (H:ℝ) := by simpa using (Nat.cast_le.mpr hsize : (s.card:ℝ) ≤ H)
        _ ≤ _ := le_add_of_nonneg_right hr
    rw [if_neg he, zero_add]
    rcases lt_or_gt_of_ne he with h | h
    · exact hcorr i j h (mem_range.mp hj)
    · rw [← Complex.norm_conj, map_sum]
      simpa only [map_mul, starRingEnd_self_apply, mul_comm] using hcorr j i h (mem_range.mp hi)
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range K, ((H:ℝ) + K * R) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine (sum_le_sum (bound i hi)).trans_eq ?_
      rw [sum_add_distrib, sum_ite_eq, if_pos hi, sum_const, card_range, nsmul_eq_mul]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- A finite van der Corput step with `K` shifts separated by `S`. The
length is at most `H`, and the required saving factor is `G`. -/
lemma step (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) (hab : A ≤ B) (hlen : B-A ≤ H)
    {G L : ℝ} (hg : 0 < G) (hl : 6 ≤ L) {K S : ℕ} (hk : G^2 ≤ K)
    (hs : (K:ℝ) * S ≤ H/G)
    (hcorr : ∀ i j, i < j → j < K →
      ‖∑ n ∈ Ico A B, z (n+i*S) * conj (z (n+j*S))‖ ≤ L * H / G^2) :
    ‖∑ n ∈ Ico A B, z n‖ ≤ L * H / G := by
  have hl₀ : 0 ≤ L := by linarith
  have hl₂ : 0 ≤ L-2 := by linarith
  have hk₀ : 0 < (K:ℝ) := lt_of_lt_of_le (by positivity) hk
  let w (n : ℕ) := ∑ i ∈ range K, z (n+i*S)
  have size : (Ico A B).card ≤ H := by rwa [Nat.card_Ico]
  have main : ‖∑ n ∈ Ico A B, w n‖ ≤ K * ((L-2)*H/G) := by
    refine le_of_sq_le_sq ((cs_card (Ico A B) w).trans ?_) (by positivity)
    have hm := moment (Ico A B) (fun i n => z (n+i*S)) size (fun i n => hz _)
      (R := L*H/G^2) (by positivity) hcorr
    refine (mul_le_mul (Nat.cast_le.mpr size) hm (by positivity) (by positivity)).trans ?_
    have hdiag : (H:ℝ) ≤ K * (H / G^2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
      gcongr
    calc
      _ ≤ (H:ℝ) * (K * (K * (H / G^2) + K * (L * H / G^2))) := by gcongr
      _ = (1+L) * ((K:ℝ)*H/G)^2 := by ring
      _ ≤ (L-2)^2 * ((K:ℝ)*H/G)^2 := by gcongr; nlinarith
      _ = _ := by ring
  have err : ‖(∑ n ∈ Ico A B, w n) - (K:ℂ) * ∑ n ∈ Ico A B, z n‖ ≤
      K * (2*(H/G)) := by
    have id : (K:ℂ) * (∑ n ∈ Ico A B, z n) = ∑ _ ∈ range K, ∑ n ∈ Ico A B, z n := by simp
    unfold w
    rw [sum_comm, id, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _ ∈ range K, 2*(H/G) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        rw [← sum_sub_distrib]
        refine (boundary z hab (fun n _ => hz n)).trans ?_
        have hi' : (i:ℝ) ≤ K := Nat.cast_le.mpr (mem_range.mp hi).le
        rw [Nat.cast_mul, mul_one, mul_comm _ (2:ℝ)]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg S)).trans hs)
          (by norm_num)
      _ = _ := by simp
  apply le_of_mul_le_mul_left _ hk₀
  rw [← Complex.norm_natCast, ← norm_mul, Complex.norm_natCast]
  refine (norm_le_norm_sub_add _ (∑ n ∈ Ico A B, w n)).trans ?_
  rw [norm_sub_rev]
  exact (add_le_add err main).trans_eq (by ring)

/-- With `H = X^8`, choose at least `X` shifts with spacing at least `X^3`
and total span at most `X^6`. -/
lemma spacing {X : ℝ} (hx : 4 ≤ X) {q : ℕ} (hq : 0 < q) (hqx : (q:ℝ) ≤ X) :
    ∃ K S : ℕ, X ≤ K ∧ q ∣ S ∧ X^3 ≤ S ∧ (K:ℝ) * S ≤ X^6 := by
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hq₁ : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hc (y : ℝ) (hy : 1 ≤ y) : (⌈y⌉₊:ℝ) ≤ 2*y := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ y by linarith)]
  refine ⟨⌈X⌉₊, ⌈X^3⌉₊ * q, Nat.le_ceil _, dvd_mul_left _ _, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (by positivity) hq₁)
  · rw [Nat.cast_mul]
    calc
      _ ≤ (2*X) * (2*X^3 * X) :=
        mul_le_mul (hc _ hx₁) (mul_le_mul (hc _ (one_le_pow₀ hx₁)) hqx
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = 4 * X^5 := by ring
      _ ≤ X * X^5 := by gcongr
      _ = _ := by ring

lemma Control.small {X G : ℝ} (hf : Control m H A B C U f D)
    (hx : 4 ≤ X) (hH : (H:ℝ) = X^8) (hc : 1 ≤ C) (hcx : 2*C ≤ X)
    {q : ℕ} (hq : 0 < q) (hqx : (q:ℝ) ≤ X) (b : ℕ) (ha : 0 < A) (hab : A ≤ B)
    (hg : 1 ≤ G) (hgu : G ≤ U) (hu : U ≤ X^6) :
    ‖∑ n ∈ Ico A B, term q b f n‖ ≤ 10*C * H / G := by
  have hx₁ : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hg₀ : 0 < G := by linarith
  have hc₀ : 0 < C := by linarith
  have hu₀ := hg₀.trans_le hgu
  have hqH : q ≤ H := Nat.cast_le.mp (hqx.trans ((le_self_pow₀ hx₁ (by decide : 8 ≠ 0)).trans_eq hH.symm))
  refine (hf.first ha hab hu₀ hc₀ hq hqH b ?_).trans
    (div_le_div_of_nonneg_left (by positivity) hg₀ hgu)
  rw [hH]
  calc
    _ ≤ (X/2) * X^6 / X^8 * X := by gcongr; linarith
    _ = _ := by field_simp

/-- Induct on the number of available differencings. Each step replaces `G`
by `G²`; all the frequencies produced are between `X` and `U/X`. -/
lemma Control.iter {X G : ℝ} (hf : Control m H A B C U f D)
    (hx : 4 ≤ X) (hH : (H:ℝ) = X^8) (hc : 1 ≤ C) (hcx : 2*C ≤ X)
    {q : ℕ} (hq : 0 < q) (hqx : (q:ℝ) ≤ X) (b : ℕ)
    (ha : 0 < A) (hab : A ≤ B) (hlen : B-A ≤ H)
    (hg : 1 ≤ G) (hgx : G^(2^m) ≤ X) (hgu : G^(2^m) ≤ U) (hu : U ≤ X^(m+6)) :
    ‖∑ n ∈ Ico A B, term q b f n‖ ≤ 10*C * H / G := by
  induction m generalizing A B f D G U with
  | zero =>
    simp only [pow_zero, pow_one] at hgu
    exact hf.small hx hH hc hcx hq hqx b ha hab hg hgu hu
  | succ m ih =>
    by_cases h : U ≤ X^6
    · exact hf.small hx hH hc hcx hq hqx b ha hab hg
        ((le_self_pow₀ hg (by positivity)).trans hgu) h
    have hx₁ : 1 ≤ X := by linarith
    have hx₀ : 0 < X := by linarith
    have he : (0:ℝ) < H := hH.symm ▸ (by positivity : 0 < X^8)
    have hg₀ : 0 < G := by linarith
    have hG : G ≤ X := (le_self_pow₀ hg (by positivity)).trans hgx
    rw [pow_succ' 2, pow_mul] at hgx
    obtain ⟨K,S,hk,hd,hS,hKS⟩ := spacing hx hq hqx
    have hk' : G^2 ≤ (K:ℝ) := ((le_self_pow₀ (one_le_pow₀ hg) (by positivity)).trans hgx).trans hk
    have hs' : (K:ℝ) * S ≤ H / G := by
      rw [le_div_iff₀ hg₀, hH]
      calc
        _ ≤ X^6 * X := by gcongr
        _ = X^7 := by ring
        _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)
    have hkh : K*S ≤ H := by
      exact_mod_cast hs'.trans (div_le_self (by positivity) hg)
    refine step _ (norm_term _ _ _) hab hlen hg₀ (by linarith) hk' hs' ?_
    intro i j hij hj
    let p := i*S
    let s := (j-i)*S
    have hp : p+s = j*S := by
      dsimp [p,s]
      rw [← add_mul, Nat.add_sub_of_le hij.le]
    have hps : p+s ≤ K*S := hp.le.trans (Nat.mul_le_mul_right S hj.le)
    have hlo : X^3 ≤ (s:ℝ) := hS.trans (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left S (Nat.sub_pos_of_lt hij)))
    have hhi : (s:ℝ) ≤ X^6 := le_trans (by exact_mod_cast (Nat.le_add_left s p).trans hps) hKS
    have hs : 0 < s := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo)
    have hdvd : q ∣ s := dvd_mul_of_dvd_right hd _
    have eq (n : ℕ) : term q b f (n+i*S) * conj (term q b f (n+j*S)) =
        term q b (diff s f) (n+p) := by
      rw [← hp, ← add_assoc]
      exact term_corr _ _ _ _ hdvd
    simp_rw [eq]
    rw [sum_Ico_add']
    refine ih (hf.shift ha hs (hps.trans hkh)) (by omega) (by omega) (by omega)
      (one_le_pow₀ hg) hgx (hgx.trans ?_) ?_
    · rw [le_div_iff₀ he, hH]
      calc
        _ = X^6 * X^3 := by ring
        _ ≤ U * s := mul_le_mul (le_of_not_ge h) hlo (by positivity) (by linarith [pow_pos hx₀ 6])
    · rw [div_le_iff₀ he, hH]
      calc
        _ ≤ X^(m+1+6) * X^6 := mul_le_mul hu hhi (by positivity) (by positivity)
        _ ≤ X^(m+6) * X^8 := by
          rw [← pow_add, ← pow_add]
          exact pow_le_pow_right₀ hx₁ (by omega)

lemma log_sum {d : ℕ} (hd : 2 ≤ d) (hm : m = 8*d)
    (hc : ((m:ℝ)+4)^(m+2) ≤ C) (hc' : ((m+1).factorial:ℝ) ≤ C)
    {g : ℝ} (hg : 10*C ≤ g) (hH : (H:ℝ) = (((g^2)^(2^m))^d)^8)
    (ha : H ≤ A) (hab : A ≤ B) (hb : B ≤ 2*H) {q : ℕ} (b : ℕ)
    (hq : 1 ≤ q) (hqH : (q:ℝ)^(4*d) ≤ H) (t : ℝ) (ht : (H:ℝ) ≤ |t|^d)
    (ht' : |t| ≤ (H:ℝ)^d) :
    ‖∑ n ∈ Ico A B with n % q = b % q, e (t * log n)‖ ≤ H / g := by
  let G := g^2
  let X := (G^(2^m))^d
  change (H:ℝ) = X^8 at hH
  have hc₁ : 1 ≤ C := (Nat.one_le_cast.mpr (Nat.factorial_pos _)).trans hc'
  have hg₁ : 1 ≤ g := by linarith
  have hg₀ : 0 < g := by linarith
  have hG₁ : 1 ≤ G := one_le_pow₀ hg₁
  have hgG : g ≤ G := le_self_pow₀ hg₁ (by decide)
  have hGG : G ≤ G^(2^m) := le_self_pow₀ hG₁ (by positivity)
  have hGX : G^(2^m) ≤ X := le_self_pow₀ (one_le_pow₀ hG₁) (by omega)
  have hx : 4 ≤ X := by linarith
  have hx₁ : 1 ≤ X := by linarith
  have hXH : X ≤ H := (le_self_pow₀ hx₁ (by decide : 8 ≠ 0)).trans_eq hH.symm
  have hh : 0 < H := Nat.cast_pos.mp (by linarith : (0:ℝ) < H)
  have hqx : (q:ℝ) ≤ X := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by linarith) (by decide : 8 ≠ 0)).mp
    exact (pow_le_pow_right₀ (Nat.one_le_cast.mpr hq) (by omega : 8 ≤ 4*d)).trans
      (hqH.trans_eq hH)
  have hgu : G^(2^m) ≤ |t| :=
    (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg t) (by omega : d ≠ 0)).mp (hXH.trans ht)
  have hu : 0 < |t| := (hg₀.trans_le hgG).trans_le (hGG.trans hgu)
  have hub : |t| ≤ X^(m+6) := by
    refine ht'.trans ?_
    rw [hH, ← pow_mul]
    exact pow_le_pow_right₀ hx₁ (by omega)
  have hf := log_control hh ha hb hu hc hc'
  calc
    _ = ‖∑ n ∈ Ico A B with n % q = b % q, e (|t| * log n)‖ := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
      · simp only [abs_of_nonpos h, neg_mul, e_neg, ← map_sum, Complex.norm_conj]
    _ ≤ 10*C * H / G := by
      rw [sum_filter]
      exact hf.iter hx hH hc₁ (by linarith) hq hqx b (hh.trans_le ha) hab (by omega)
        hG₁ hGX hgu hub
    _ ≤ g * H / g^2 := by gcongr
    _ = _ := by field_simp

end Vdc

/-- Uniform power saving for logarithmic exponential sums on a residue class,
for frequencies between `H^(1/d)` and `H^d`. The exponent and the threshold for
`H` depend only on `d`, not on the subinterval, progression, or frequency. -/
theorem vdc_log (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℕ in atTop, ∀ A B q b : ℕ,
      H ≤ A → A ≤ B → B ≤ 2*H → 1 ≤ q → (q:ℝ)^(4*d) ≤ H →
      ∀ t : ℝ, (H:ℝ) ≤ |t|^d → |t| ≤ (H:ℝ)^d →
        ‖∑ n ∈ Ico A B with n % q = b % q, e (t * Real.log n)‖ ≤ (H:ℝ)^(1-c) := by
  let m := 8*d
  let C := max (((m:ℝ)+4)^(m+2)) ((m+1).factorial:ℝ)
  let N := 2 * (2^m * (d * 8))
  have hd' : 0 < d := by omega
  have hN : 0 < N := by unfold N; positivity
  let c := (N:ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  have htend : Tendsto (fun H : ℕ => (H:ℝ)^c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (eventually_ge_atTop (10*C)), eventually_ge_atTop 1] with H hg hH
  intro A B q b ha hab hb hq hqH t ht ht'
  rw [rpow_sub (Nat.cast_pos.mpr hH), rpow_one]
  refine Vdc.log_sum hd (m := m) rfl (le_max_left _ _) (le_max_right _ _) hg ?_
    ha hab hb b hq hqH t ht ht'
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  exact (Real.rpow_inv_natCast_pow (Nat.cast_nonneg H) hN.ne').symm

end E821
