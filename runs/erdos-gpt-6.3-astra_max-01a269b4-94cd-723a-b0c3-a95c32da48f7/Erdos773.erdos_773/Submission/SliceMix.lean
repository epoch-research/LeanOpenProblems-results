import Submission.WaveData
import Submission.Weyl

/-! # The mixed coefficient of a slice with many large rows

On each row we use blocks of length `N / R^60` in the span of the active
weights. The quadratic inverse theorem gives major arcs for `μ j + ν`;
after fixing the denominator we need only the slope from affine inversion.
-/

noncomputable section
open Filter Finset
namespace E773.LS

/-! ## Passing from weighted rows to ordinary blocks -/

/-- Sum the complete block estimates from the left, paying for one final
incomplete block by the pointwise bound. -/
private theorem blocks_estimate {f : ℤ → ℂ} {x : ℕ} {k A : ℝ} {a b : ℤ}
    (hx : 0 < x) (hk : 0 ≤ k) (hA : 0 ≤ A) (hab : a ≤ b)
    (hf : ∀ t, ‖f t‖ ≤ k)
    (hblock : ∀ t, a ≤ t → t + x ≤ b →
      A * ‖∑ u ∈ Ico t (t + x), f u‖ ≤ (x:ℝ) * (2*k)) :
    A * ‖∑ u ∈ Ico a b, f u‖ ≤ ((b:ℝ) - a) * (2*k) + A*x*k := by
  generalize he : (b-a).toNat = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : a + x ≤ b
    · have htail := ih (b-(a+x)).toNat (by omega) h
        (fun t ht => hblock t (by omega)) rfl
      rw [← Ico_union_Ico_eq_Ico (by omega : a ≤ a+x) h,
        sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hA).trans ?_
      rw [mul_add]
      refine (add_le_add (hblock a le_rfl h) htail).trans_eq ?_
      push_cast; ring
    · have hcard : ((Ico a b).card : ℝ) ≤ x := by
        exact_mod_cast (show (Ico a b).card ≤ x by rw [Int.card_Ico]; omega)
      have hp : (a:ℝ) ≤ b := by exact_mod_cast hab
      refine le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hp) (by positivity)) ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hA
      refine (norm_sum_le _ _).trans ((sum_le_sum fun t _ => hf t).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hk

/-- Freeze the weight at the start of a block. -/
private theorem freeze_estimate {f w : ℤ → ℂ} {x : ℕ} {k A : ℝ} {a : ℤ}
    (hA : 0 ≤ A) (hf : ∀ t, ‖f t‖ = 1) (hw : ‖w a‖ ≤ k)
    (hvar : ∀ t ∈ Ico a (a+x), A * ‖w t - w a‖ ≤ k)
    (hsmall : A * ‖∑ t ∈ Ico a (a+x), f t‖ ≤ x) :
    A * ‖∑ t ∈ Ico a (a+x), f t * w t‖ ≤ (x:ℝ) * (2*k) := by
  have he : (∑ t ∈ Ico a (a+x), f t * w t) =
      (∑ t ∈ Ico a (a+x), f t) * w a + ∑ t ∈ Ico a (a+x), f t * (w t - w a) := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hA).trans ?_
  rw [mul_add, norm_mul, ← mul_assoc, two_mul, mul_add]
  refine add_le_add (mul_le_mul hsmall hw (norm_nonneg _) (Nat.cast_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hA).trans ?_
  rw [mul_sum]
  have h : ∀ t ∈ Ico a (a+x), A * ‖f t * (w t - w a)‖ ≤ k := by
    intro t ht
    rw [norm_mul, hf, one_mul]
    exact hvar t ht
  simpa [nsmul_eq_mul] using sum_le_sum h

/-- The active interval has length at most `k*m + 1`. Thus if every complete
block had a small exponential sum, the weighted row could not be large. -/
private theorem ordinary_block {f w : ℤ → ℂ} {n m x : ℕ} {k L A : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hk : 0 ≤ k) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hcost : L * ((k+1)*(2*k) + k) < A) (hxm : A*x ≤ m)
    (hf : ∀ t, ‖f t‖ = 1) (hw : ∀ t, ‖w t‖ ≤ k)
    (hvar : ∀ a t : ℤ, t ∈ Ico a (a+x) → A * ‖w t - w a‖ ≤ k)
    (hspan : ∀ t t', w t ≠ 0 → w t' ≠ 0 → |(t:ℝ)-t'| ≤ k*m)
    (hrow : (m:ℝ) ≤ L * ‖∑ t ∈ bs n, f t * w t‖) :
    ∃ a ∈ bs n, (x:ℝ) ≤ A * ‖∑ t ∈ Ico a (a+x), f t‖ := by
  classical
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : ∑ t ∈ bs n, f t * w t ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hrow
    linarith
  let S := (bs n).filter fun t => w t ≠ 0
  have hne : S.Nonempty := by
    obtain ⟨t, ht, hn⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact ⟨t, mem_filter.mpr ⟨ht, right_ne_zero_of_mul hn⟩⟩
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ bs n ∧ w a ≠ 0 := mem_filter.mp (S.min'_mem hne)
  have hb : b ∈ bs n ∧ w b ≠ 0 := mem_filter.mp (S.max'_mem hne)
  have hab : a ≤ b := S.min'_le _ (S.max'_mem hne)
  have hi : Ico a (b+1) ⊆ bs n := by
    intro t ht
    have := mem_Ico.mp ht
    have := mem_bs_bounds.mp ha.1
    have := mem_bs_bounds.mp hb.1
    rw [mem_bs_bounds]; omega
  have he : (∑ t ∈ Ico a (b+1), f t * w t) = ∑ t ∈ bs n, f t * w t := by
    apply sum_subset hi
    intro t ht hout
    by_cases h : w t = 0
    · rw [h, mul_zero]
    have ht' : t ∈ S := mem_filter.mpr ⟨ht, h⟩
    have htb : t ≤ b := S.le_max' _ ht'
    exact (hout (mem_Ico.mpr ⟨S.min'_le _ ht', by omega⟩)).elim
  have hlen : ((↑(b+1:ℤ)):ℝ) - a ≤ (k+1)*(m:ℝ) := by
    push_cast
    linarith [(le_abs_self _).trans (hspan b a hb.2 ha.2)]
  by_contra! hsmall
  have hblock (t : ℤ) (ht : a ≤ t) (htb : t+x ≤ b+1) :
      A * ‖∑ u ∈ Ico t (t+x), f u * w u‖ ≤ (x:ℝ)*(2*k) :=
    freeze_estimate hA hf (hw t) (hvar t) (hsmall t (hi (mem_Ico.mpr ⟨ht, by omega⟩))).le
  have hbound : A * ‖∑ t ∈ bs n, f t * w t‖ ≤ ((k+1)*(2*k) + k)*m := by
    rw [← he]
    refine (blocks_estimate hx hk hA (by omega : a ≤ b+1)
      (fun t => by rw [norm_mul, hf, one_mul]; exact hw t) hblock).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 2*k))
      (mul_le_mul_of_nonneg_right hxm hk)).trans_eq ?_
    ring
  apply (mul_lt_mul_of_pos_right hcost (by positivity : 0 < (m:ℝ))).not_ge
  refine (mul_le_mul_of_nonneg_left hrow hA).trans ?_
  rw [mul_left_comm, mul_assoc L]
  exact mul_le_mul_of_nonneg_left hbound hL

/-! ## Major arcs on one row -/

/-- Converting the Weyl estimate back to the global scale costs two powers
of `N / x` because the origin of the block can be as far as `1000*N`. -/
private theorem block_rational {α β A : ℝ} {r n x : ℕ} {a : ℤ}
    (hr : 1 ≤ (r:ℝ)) (hn : 0 < n) (hx : 0 < x) (hnx : (n:ℝ) = (r:ℝ)^60*x)
    (hA : 2 ≤ A) (hc : 2001 * A^32 ≤ r) (ha : a ∈ bs (1000*n))
    (hbig : (x:ℝ) ≤ A * ‖∑ t ∈ Ico a (a+x), e (α*(t:ℝ)^2 + β*t)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ A^32 ∧ ∃ z : ℤ,
      |(q:ℝ)*β - z| ≤ (r:ℝ)^121/n := by
  obtain ⟨q, hq, hu, _, z, _, hz⟩ := Weyl.quadratic_inverse_uncentered
    (α := α) (β := β) (γ := 0) (h := a) hA hx (by simpa only [add_zero] using hbig)
  refine ⟨q, hq, hu, z, ?_⟩
  have ha' : |(a:ℝ)| ≤ 1000*n := by exact_mod_cast mem_bs_abs.mp ha
  have hxn : (x:ℝ) ≤ n := by
    rw [hnx]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr)
  have ht : (x:ℝ) + 2*|(a:ℝ)| ≤ 2001*n := by linarith
  have hsq : (n:ℝ)^2 = (r:ℝ)^120 * (x:ℝ)^2 := by rw [hnx, mul_pow, ← pow_mul]
  have hn' : 0 < (n:ℝ) := by positivity
  rw [le_div_iff₀ hn']
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ = |(q:ℝ)*β - z| * (x:ℝ)^2 * (r:ℝ)^120 := by
      rw [mul_assoc, ← sq, hsq, mul_comm ((r:ℝ)^120), ← mul_assoc]
    _ ≤ A^32 * (2001*n) * (r:ℝ)^120 := mul_le_mul_of_nonneg_right
      (hz.trans (mul_le_mul_of_nonneg_left ht (by positivity))) (by positivity)
    _ = (2001*A^32) * (r:ℝ)^120 * n := by ring
    _ ≤ (r:ℝ) * (r:ℝ)^120 * n := by gcongr
    _ = _ := by rw [← pow_succ']

private theorem row_rational {s : Slice} {k L A : ℝ} {r n m x : ℕ} {j : ℤ}
    (hr : 0 < r) (hx : 0 < x) (hnx : n = r^60*x) (hmx : r*x ≤ m)
    (hL : 0 ≤ L) (hcost : L * ((k+1)*(2*k) + k) < A)
    (hA : 2 ≤ A) (hAr : A ≤ r) (hc : 2001 * A^32 ≤ r) (hs : s.Ok r n m k)
    (hrow : (m:ℝ) ≤ L * ‖s.row n j‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ A^32 ∧ ∃ z : ℤ,
      |(q:ℝ)*(s.μ*j + s.ν) - z| ≤ (r:ℝ)^121/n := by
  obtain ⟨hk, _, _, hw, hlip, hspan⟩ := hs
  have hk0 : 0 ≤ k := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hm : 0 < m := (Nat.mul_pos hr hx).trans_le hmx
  have hn : 0 < n := by rw [hnx]; positivity
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hnx' : (n:ℝ) = (r:ℝ)^60*x := by exact_mod_cast hnx
  have hxm : A*x ≤ m := (mul_le_mul_of_nonneg_right hAr (Nat.cast_nonneg x)).trans
    (by exact_mod_cast hmx)
  have hshort : A*((r:ℝ)^45*x) ≤ n := calc
    _ ≤ (r:ℝ) * ((r:ℝ)^45*x) := mul_le_mul_of_nonneg_right hAr (by positivity)
    _ = (r:ℝ)^46*x := by rw [← mul_assoc, ← pow_succ']
    _ ≤ (r:ℝ)^60*x := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hr' (by decide)) (by positivity)
    _ = _ := hnx'.symm
  let w (t : ℤ) := s.env ((j:ℝ)/n) ((t:ℝ)/n)
  have hvar (a t : ℤ) (ht : t ∈ Ico a (a+x)) : A * ‖w t - w a‖ ≤ k := by
    have hta : (a:ℝ) ≤ t := by exact_mod_cast (mem_Ico.mp ht).1
    have htx : (t:ℝ)-a ≤ x := by
      have : (t:ℝ) < a + (x:ℝ) := by exact_mod_cast (mem_Ico.mp ht).2
      linarith
    have hl := hlip ((j:ℝ)/n) ((j:ℝ)/n) ((t:ℝ)/n) ((a:ℝ)/n)
    rw [sub_self, abs_zero, zero_add, ← sub_div, abs_div,
      abs_of_nonneg (sub_nonneg.mpr hta), abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))] at hl
    refine (mul_le_mul_of_nonneg_left hl hA0).trans ?_
    calc
      _ ≤ A * (k * (r:ℝ)^45 * ((x:ℝ)/n)) := by gcongr
      _ = k * ((A*((r:ℝ)^45*x))/n) := by ring
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hshort) hk0
      _ = k := mul_one _
  obtain ⟨a, ha, hb⟩ := ordinary_block (n := 1000*n) (w := w)
    (f := fun t => e (s.lam * (t:ℝ)^2 + (s.μ * j + s.ν) * t))
    hx hm hk0 hL hA0 hcost hxm (fun _ => norm_e _) (fun _ => hw _ _) hvar
    (hspan _) hrow
  exact block_rational hr' hn hx hnx' hA hc ha hb

/-! ## A single denominator and a second inversion -/

/-- Keep the largest fibre of the row denominator. -/
private theorem common_denominator {S : Finset ℤ} {B : ℝ} {P : ℤ → ℕ → Prop}
    (hne : S.Nonempty)
    (h : ∀ j ∈ S, ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ B ∧ P j u) :
    ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ B ∧ ∃ T ⊆ S,
      (S.card:ℝ) ≤ B * T.card ∧ ∀ j ∈ T, P j u := by
  choose! f hf0 hfB hfP using h
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image f hne
  let V := Icc 1 (f j)
  let T (u : ℕ) := S.filter fun i => f i = u
  have hV (i : ℤ) (hi : i ∈ S) : f i ∈ V := mem_Icc.mpr ⟨hf0 i hi, hmax i hi⟩
  obtain ⟨u, hu, htop⟩ := V.exists_max_image (fun v => (T v).card) ⟨_, hV j hj⟩
  have hu' : (u:ℝ) ≤ B := (Nat.cast_le.mpr (mem_Icc.mp hu).2).trans (hfB j hj)
  refine ⟨u, (mem_Icc.mp hu).1, hu', T u, filter_subset _ _, ?_, ?_⟩
  · have hc : S.card ≤ V.card * (T u).card := calc
      _ = ∑ v ∈ V, (T v).card := card_eq_sum_card_fiberwise (f := f) hV
      _ ≤ ∑ _v ∈ V, (T u).card := sum_le_sum htop
      _ = _ := by rw [sum_const, smul_eq_mul]
    have hv : (V.card:ℝ) ≤ B := by simpa [V] using hfB j hj
    exact (show (S.card:ℝ) ≤ V.card * ((T u).card:ℝ) by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))
  · intro i hi
    obtain ⟨his, he⟩ := mem_filter.mp hi
    rw [← he]
    exact hfP i his

/-- The common denominator turns the row information into many near-integral
values of one affine function. Only its slope is needed. -/
private theorem slope_of_many {S : Finset ℤ} {r n : ℕ} {μ ν d B C : ℝ}
    (hr : 0 < r) (hnr : r^122 ≤ n) (hd : 0 ≤ d) (hsize : (n:ℝ) ≤ d * S.card)
    (hC : 2 ≤ C) (hcost : 3*d*B ≤ C) (hCr : 2*C ≤ r) (hC8 : C^8 ≤ r)
    (hs : S ⊆ bs n)
    (hnear : ∀ j ∈ S, ∃ u : ℕ, 0 < u ∧ (u:ℝ) ≤ B ∧ ∃ z : ℤ,
      |(u:ℝ)*(μ*j + ν) - z| ≤ (r:ℝ)^121/n) :
    ∃ (q : ℕ) (z : ℤ), 0 < q ∧ (q:ℝ) ≤ C^8*B ∧
      |(q:ℝ)*μ - z| * (n:ℝ)^2 ≤ (r:ℝ)^180 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hn : 0 < n := (pow_pos hr _).trans_le hnr
  have hn' : 0 < (n:ℝ) := by positivity
  have hne : S.Nonempty := by
    by_contra! he
    rw [he, card_empty, Nat.cast_zero, mul_zero] at hsize
    exact hn'.not_ge hsize
  obtain ⟨u, hu, huB, T, hT, hcard, hval⟩ := common_denominator hne hnear
  let X := 3*n
  have hXn : (n:ℝ) ≤ X := by exact_mod_cast (show n ≤ X by unfold X; omega)
  have hX : 2*C ≤ X := calc
    _ ≤ (r:ℝ)^1 := by simpa only [pow_one] using hCr
    _ ≤ (r:ℝ)^122 := pow_le_pow_right₀ hr' (by decide)
    _ ≤ (n:ℝ) := by exact_mod_cast hnr
    _ ≤ _ := hXn
  have hsub : T ⊆ Ico (-(n:ℤ)) (-(n:ℤ)+X) := by
    intro t ht
    have := mem_bs_bounds.mp (hs (hT ht))
    rw [mem_Ico]; unfold X; omega
  have hden : (X:ℝ) ≤ C*T.card := calc
    _ = 3 * (n:ℝ) := by simp [X]
    _ ≤ 3 * (d * (B*T.card)) := mul_le_mul_of_nonneg_left
      (hsize.trans (mul_le_mul_of_nonneg_left hcard hd)) (by norm_num)
    _ = 3*d*B*T.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)
  have hpow : (r:ℝ)^121 * C^8 ≤ (r:ℝ)^122 := by
    rw [pow_succ _ 121]
    exact mul_le_mul_of_nonneg_left hC8 (by positivity)
  have htiny : (r:ℝ)^121 / n * C^8 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hn']
    exact hpow.trans (by exact_mod_cast hnr)
  have haff : ∀ j ∈ T, ∃ z : ℤ,
      |(u:ℝ)*μ*j + u*ν - z| ≤ (r:ℝ)^121/n := by
    intro j hj
    simpa only [mul_add, ← mul_assoc] using hval j hj
  obtain ⟨p, hp, hpC, z, _, hz, _⟩ := Weyl.affine_inverse_uncentered hC hX
    (by positivity) htiny hsub hden haff
  refine ⟨p*u, z, Nat.mul_pos hp hu, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul hpC huB (Nat.cast_nonneg _) (by positivity)
  rw [Nat.cast_mul, mul_assoc (p:ℝ), sq (n:ℝ), ← mul_assoc]
  calc
    _ ≤ C^8 * ((r:ℝ)^121/n) * n := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hXn (abs_nonneg _)).trans hz) (Nat.cast_nonneg _)
    _ = (r:ℝ)^121 * C^8 := by rw [mul_assoc, div_mul_cancel₀ _ hn'.ne', mul_comm]
    _ ≤ _ := hpow.trans (pow_le_pow_right₀ hr' (by decide))

private theorem block_scales [Scale] (i : ℕ) (hr : 0 < R i) :
    R i ^ 122 ≤ N i ∧ ∃ x : ℕ, 0 < x ∧ N i = R i ^ 60 * x ∧ R i * x ≤ M i := by
  have := D_big
  unfold N M Q
  rw [← pow_mul, ← pow_mul]
  refine ⟨Nat.pow_le_pow_right hr (by omega), R i ^ (2*D-60), pow_pos hr _, ?_, ?_⟩
  · rw [← pow_add, show 60 + (2*D-60) = 2*D by omega]
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right hr (by omega)

/-- A dense family of large rows forces the mixed coefficient onto a major arc. -/
theorem rows_mix [Scale] {s : ℕ → Slice} (hs : Nice s) (hr : Rows s) : Mix s := by
  obtain ⟨k, hk, hnice⟩ := hs
  obtain ⟨S, l, hdens, hl, hrows⟩ := hr
  obtain ⟨D₀, hd, hd0, hsize⟩ := hdens.bound
  obtain ⟨d, rfl⟩ : ∃ d, val d = D₀ := Quot.exists_rep _
  rw [abs_of_pos nH_pos, abs_of_nonneg (sz_nonneg _)] at hsize
  -- A is the loss in extracting an ordinary sum, B bounds the first
  -- denominator, and C is the density loss after fixing that denominator.
  let A (i : ℕ) := 2 + |l i| * ((k i+1)*(2*k i) + k i)
  let B (i : ℕ) := A i ^ 32
  let C (i : ℕ) := 2 + 3*d i*B i
  have hA : Mild (val A) := (mild_num 2).add
    (hl.abs.mul (((hk.add mild_one).mul ((mild_num 2).mul hk)).add hk))
  have hB : Mild (val B) := hA.pow 32
  have hC : Mild (val C) := (mild_num 2).add (((mild_num 3).mul hd).mul hB)
  have hBr : 2001 * val B ≤ rH := ((mild_num 2001).mul hB).lt_rH.le
  have hCr : 2 * val C ≤ rH := ((mild_num 2).mul hC).lt_rH.le
  have hev : ∀ᶠ i in U, ∃ (q : ℕ) (z : ℤ), 0 < q ∧ (q:ℝ) ≤ C i ^ 8 * B i ∧
      |(q:ℝ)*(s i).μ - z| * (N i:ℝ)^2 ≤ (R i:ℝ)^180 := by
    filter_upwards [R_pos, hnice, hrows, vle.mp hd0, vle.mp hsize, vle.mp hA.lt_rH.le,
      vle.mp hBr, vle.mp hCr, vle.mp (hC.pow 8).lt_rH.le] with
      i hir hsi hri hdi hsize' hAr hBr' hCr' hC8
    obtain ⟨hnr, x, hx, hn, hm⟩ := block_scales i hir
    have hk' : 1 ≤ k i := hsi.1
    have hA2 : 2 ≤ A i := le_add_of_nonneg_right (by positivity)
    have hC2 : 2 ≤ C i := le_add_of_nonneg_right (by unfold B; positivity)
    refine slope_of_many (ν := (s i).ν) hir hnr hdi hsize' hC2
      (le_add_of_nonneg_left (by norm_num)) hCr' hC8 (fun j hj => (hri j hj).1) ?_
    intro j hj
    have hcost : |l i| * ((k i+1)*(2*k i) + k i) < A i := lt_add_of_pos_left _ (by norm_num)
    exact row_rational hir hx hn hm (abs_nonneg _) hcost hA2 hAr hBr' hsi
      ((hri j hj).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  obtain ⟨q, hq⟩ := ev_ex.mp hev
  obtain ⟨z, hz⟩ := ev_ex.mp hq
  refine ⟨q, z, ((hC.pow 8).mul hB).mono (vn_nonneg q)
    (vle.mpr (hz.mono fun _ h => h.2.1)), hz.mono (fun _ h => h.1), ?_⟩
  apply SLe.of_abs_le
  rw [abs_of_pos (pow_pos rH_pos 180)]
  to_ev
  filter_upwards [hz] with i hi
  rw [abs_mul, abs_of_nonneg (sq_nonneg (N i : ℝ))]
  exact hi.2.2

end E773.LS
