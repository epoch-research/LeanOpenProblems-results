import Submission.Plane

/-! Bilinear bounds for product strips with the dyadic shift weight. -/
noncomputable section
namespace E821.Frame
open Finset
open scoped Classical

private lemma tie_index {R h n k : ℕ} (hh : 0 < h)
    (e : n ≡ k [MOD h] ∧ k+h*R ≤ n ∧ n < k+h*(2*R)) :
    (n-k)/h ∈ dy R ∧ n = k+h*((n-k)/h) := by
  have hk : k ≤ n := by omega
  have he : n = k+h*((n-k)/h) := by
    rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hk).mp e.1.symm), Nat.add_sub_of_le hk]
  refine ⟨mem_Ico.mpr ⟨(Nat.mul_le_mul_left_iff hh).mp ?_, (Nat.mul_lt_mul_left hh).mp ?_⟩, he⟩
    <;> omega

theorem tie_sum (R h n k : ℕ) (hh : 0 < h) : tie R h n k =
    ∑ r ∈ dy R, if n = k+h*r then (r:ℝ) else 0 := by
  unfold tie
  split
  · rename_i e
    obtain ⟨hr, he⟩ := tie_index hh e
    rw [sum_eq_single_of_mem _ hr, if_pos he]
    intro r _ hn
    refine if_neg fun eq => hn ?_
    rw [eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hh]
  · rename_i e
    symm
    refine sum_eq_zero fun r hr => if_neg ?_
    rintro rfl
    obtain ⟨hl, hu⟩ := mem_Ico.mp hr
    exact e ⟨(Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl k)).symm,
      Nat.add_le_add_left (Nat.mul_le_mul_left h hl) _,
      Nat.add_lt_add_left ((Nat.mul_lt_mul_left hh).mpr hu) _⟩

/-- Count one layer for each positive index up to the actual shift. -/
private lemma tie_layers (R h n k : ℕ) (hh : 0 < h) (z : ℂ) :
    (tie R h n k : ℂ) * z = ∑ b ∈ range h, ∑ i ∈ Icc 1 (2*R),
      if n%h = b ∧ k%h = b then
        if k+h*max R i ≤ n ∧ n < k+h*(2*R) then z else 0
      else 0 := by
  rw [sum_eq_single_of_mem (k%h) (mem_range.mpr (Nat.mod_lt k hh))]
  · simp only [and_true, ← ite_and, tie]
    split
    · rename_i e
      have heq : n%h = k%h := e.1
      obtain ⟨hr, he⟩ := tie_index hh e
      obtain ⟨hl, hu⟩ := mem_Ico.mp hr
      have hm (i : ℕ) : k+h*max R i ≤ n ↔ i ≤ (n-k)/h := by
        conv_lhs => rhs; rw [he]
        rw [Nat.add_le_add_iff_left, Nat.mul_le_mul_left_iff hh, max_le_iff, and_iff_right hl]
      have hf : (Icc 1 (2*R)).filter (fun i => i ≤ (n-k)/h) = Icc 1 ((n-k)/h) := by
        ext i; simp only [mem_filter, mem_Icc]; omega
      simp only [heq, e.2.2, hm, true_and, and_true, ← sum_filter, hf]
      simp [nsmul_eq_mul]
    · rename_i e
      rw [Complex.ofReal_zero, zero_mul]
      symm
      refine sum_eq_zero fun i _ => if_neg ?_
      rintro ⟨hm, hl, hu⟩
      exact e ⟨hm, (Nat.add_le_add_left (Nat.mul_le_mul_left h (le_max_left R i)) k).trans hl, hu⟩
  · intro b _ hb; simp [Ne.symm hb]

variable {a : Frame} {N M R H c : ℕ} {S : Finset ℕ} {E : ℝ} {F : ℕ → ℕ → ℂ}

private lemma bil_flip (hf : Bil S S F E) : Bil S S (fun k n => F n k) E := by
  intro f g h₁ h₂
  rw [sum_comm]
  simpa only [mul_comm (g _) (f _)] using hf g f h₂ h₁

private lemma bil_sum (I : Finset ℕ) (G : ℕ → ℕ → ℕ → ℂ) (hg : ∀ i, Bil S S (G i) E) :
    Bil S S (fun n k => ∑ i ∈ I, G i n k) (#I * E) := by
  induction I using Finset.induction_on with
  | empty => simp [Bil]
  | @insert i I hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm _ E]
    exact (hg i).add ih

/-- Clipping both thresholds above the pool preserves the interval test.
The reversal of arguments allows a second interval test in the opposite direction. -/
private lemma bil_interval (hN : 2*N < 2^a.K) (hf : Bil (a.pool N) (a.pool N) F E)
    (l u : ℕ → ℕ) : Bil (a.pool N) (a.pool N)
      (fun k n => if l n ≤ k ∧ k < u n then F n k else 0)
      ((a.K:ℝ)^2 * ((a.K:ℝ)^2 * E)) := by
  have ht (k) (hk : k ∈ a.pool N) : k < 2*N := (mem_Ico.mp (a.pool_dy N hk)).2
  have hp (k) (hk : k ∈ a.pool N) : id k < 2^a.K := (ht k hk).trans hN
  let clip (g : ℕ → ℕ) (n : ℕ) := min (g n) (2*N)
  have hc g (n) (_ : n ∈ a.pool N) : clip g n < 2^a.K := (min_le_right _ _).trans_lt hN
  have h₁ := hf.cut a.K a.kbig (clip l) id (hc l) hp
  have h₂ := (bil_flip h₁).cut_lt a.K a.kbig id (clip u) hp (hc u)
  refine h₂.congr fun k hk n _ => ?_
  by_cases e : l n ≤ k <;> simp [clip, ht k hk, (ht k hk).not_ge, e]

private lemma bil_product (hN : 2*N < 2^a.K) (hf : Bil (a.pool N) (a.pool N) F E)
    (A B j : ℕ) (hj : 0 < j) : Bil (a.pool N) (a.pool N)
      (fun k n => if j*n*k ∈ Ico A B then F n k else 0)
      ((a.K:ℝ)^2 * ((a.K:ℝ)^2 * E)) := by
  refine (bil_interval hN hf (fun n => A ⌈/⌉ (j*n)) (fun n => B ⌈/⌉ (j*n))).congr
    fun k _ n hn => ?_
  have hp := Nat.mul_pos hj (a.pool_rough hn).1
  simp only [mem_Ico, lt_iff_not_ge, ceilDiv_le_iff_le_mul hp]

private lemma bil_tied (hN : 2*N < 2^a.K) (hf : Bil (a.pool N) (a.pool N) F E)
    (A B R h j : ℕ) (hh : 0 < h) (hj : 0 < j) : Bil (a.pool N) (a.pool N)
      (fun n k => (tie R h n k : ℂ) * (if j*n*k ∈ Ico A B then F n k else 0))
      ((h:ℝ) * ((2*R:ℝ) * (a.K^2 * (a.K^2 * (a.K^2 * (a.K^2 * E)))))) := by
  have hp := bil_product hN hf A B j hj
  have hw (i) := bil_interval hN hp (fun k => k+h*max R i) (fun k => k+h*(2*R))
  have hr (b i : ℕ) := (hw i).rect (fun n => n%h = b) (fun k => k%h = b)
  have hi (b) := bil_sum (Icc 1 (2*R)) _ (hr b)
  have hs := bil_sum (range h) _ hi
  rw [card_range, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat] at hs
  exact hs.congr fun n _ k _ => (tie_layers R h n k hh _).symm

private lemma re_tied (R h : ℕ) (α V : ℕ → ℝ) (p : ℂ) (n k x y : ℕ) :
    ((tie R h n k : ℂ) * diff α V p h x y n k).re =
      ∑ u ∈ Ico x y, discrepancy R h α V p.re n k u := by
  simp only [diff, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [model, ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast k, ← Complex.ofReal_mul (n:ℝ) k]
  simp only [discrepancy, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofReal_re, zero_mul, sub_zero, Complex.mul_im, mul_zero, add_zero]

theorem local_strip (s : a.Span N M R H c) (α V : ℕ → ℝ) (h : ℕ) (hh : h ∈ Icc 1 H)
    (p : ℂ) (j : ℕ) (hj : j ∈ Icc 1 (4*c))
    (hb : ∀ x y, c*N^2 ≤ x → x ≤ y → y ≤ 16*(c*N^2) →
      Bil (a.pool N) (a.pool N) (diff α V p h x y) (((c:ℝ)*N^2)/a.K^99990)) :
    Strips (a.pool N ×ˢ a.pool N) (c*N^2) (16*(c*N^2)) (fun t => j*t.1*t.2)
      (fun t u => discrepancy R h α V p.re t.1 t.2 u) ((R:ℝ)*(c*N^2:ℝ)/a.K^80000) := by
  intro A B x y hx hxy hy
  have hN : 2*N < 2^a.K := by
    have hx' : 3 ≤ a.X := le_trans (by decide) (a.kbig.trans a.kx)
    exact (show 2*N < a.X^2 by nlinarith [s.nx]).trans_le
      ((Nat.pow_le_pow_right a.xpos (by decide : 2 ≤ 8)).trans a.logSize)
  have hp : 0 < h := (mem_Icc.mp hh).1
  have ht := bil_tied hN (hb x y hx hxy hy) A B R h j hp (mem_Icc.mp hj).1
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  simp only [one_mul] at ht
  refine (le_of_eq ?_).trans ((Complex.abs_re_le_norm _).trans (ht.trans ?_))
  · congr 1
    rw [sum_filter, sum_product]
    simp only [Complex.re_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
    by_cases hm : j*n*k ∈ Ico A B
    · simp only [if_pos hm, re_tied]
    · simp [hm]
  · have hk := a.kr
    have hr := s.rp
    have hn := s.np
    have hc := s.cp
    have hu : (h:ℝ) ≤ (a.K:ℝ)^12000 := by exact_mod_cast (mem_Icc.mp hh).2.trans s.hhi
    grow [hu, a.k2]

end E821.Frame
