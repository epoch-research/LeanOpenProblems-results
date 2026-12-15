import Submission.Data

/-! # Finite inverse bounds for Weyl sums in one variable

Angles are in cycles. All losses are polynomial in the reciprocal density `K`;
we center the coefficient estimates at the left endpoint of the interval.
-/

noncomputable section
open Finset
namespace E773.Weyl

private theorem e_exp (x : ℝ) : e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  rw [e, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; ring

private theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_exp, Complex.norm_exp_I_mul_ofReal]

private theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem e_sub (x y : ℝ) : e (x - y) = e x * star (e y) := by
  rw [sub_eq_add_neg, e_add]
  simp [e, ← Complex.exp_conj, map_ofNat]

private theorem e_int (n : ℤ) : e n = 1 := by
  rw [e, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

private theorem norm_e_upper (x : ℝ) : ‖e x - 1‖ ≤ 8 * |x| := by
  rw [e_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

/-- A lower bound from Jordan's inequality, including near negative integers. -/
private theorem norm_e_lower (x : ℝ) : 2 * |x - round x| ≤ ‖e x - 1‖ := by
  have he : e x = e (x - round x) := by rw [e_sub, e_int, star_one, mul_one]
  rw [he, e_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  set u := x - round x
  rw [show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  have h : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
  have hl := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hl
  linarith [abs_nonneg u]

private theorem norm_sum_bound {s : Finset ℤ} {f : ℤ → ℂ} {C : ℝ}
    (hf : ∀ n ∈ s, ‖f n‖ ≤ C) : ‖∑ n ∈ s, f n‖ ≤ (s.card : ℝ) * C := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul]

private theorem split_sum (f : ℤ → ℂ) {h k l : ℤ} (hk : h ≤ k) (kl : k ≤ l) :
    (∑ n ∈ Ico h k, f n) + (∑ n ∈ Ico k l, f n) = ∑ n ∈ Ico h l, f n := by
  rw [← sum_union (Ico_disjoint_Ico_consecutive h k l), Ico_union_Ico_eq_Ico hk kl]

/-- The cost of translating an interval by `q` is at most the two boundary sums. -/
private theorem shift_bound (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (h k : ℤ) (q : ℕ) :
    ‖(∑ n ∈ Ico h k, f (n + q)) - ∑ n ∈ Ico h k, f n‖ ≤ 2 * q := by
  by_cases hk : h ≤ k
  · have small (j : ℤ) : ‖∑ n ∈ Ico j (j + q), f n‖ ≤ (q:ℝ) := by
      simpa using norm_sum_bound (s := Ico j (j + q)) (f := f) (fun n _ => hf n)
    have eq : (∑ n ∈ Ico h k, f (n + q)) - (∑ n ∈ Ico h k, f n) =
        (∑ n ∈ Ico k (k + q), f n) - (∑ n ∈ Ico h (h + q), f n) := by
      rw [sum_Ico_add', sub_eq_sub_iff_add_eq_add, add_comm, split_sum f (by omega) (by omega),
        add_comm (∑ n ∈ Ico k (k + q), f n), split_sum f hk (by omega)]
    rw [eq, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (small k) (small h))
  · rw [Ico_eq_empty_of_le (by omega : k ≤ h), sum_empty, sum_empty, sub_zero, norm_zero]
    positivity

/-- If translation nearly rotates a phase sum by a constant, that rotation is
controlled by the two boundary sums and the pointwise error. -/
private theorem rotation_bound (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (h k : ℤ)
    (q : ℕ) (u err : ℝ) (hu : ∀ n ∈ Ico h k, ‖e u * f n - f (n + q)‖ ≤ err) :
    ‖∑ n ∈ Ico h k, f n‖ * (2 * |u - round u|) ≤
      ((Ico h k).card : ℝ) * err + 2 * q := by
  set A := ∑ n ∈ Ico h k, f n
  set B := ∑ n ∈ Ico h k, f (n + q)
  have he : ‖e u * A - B‖ ≤ ((Ico h k).card : ℝ) * err := by
    unfold A B
    rw [mul_sum, ← sum_sub_distrib]
    exact norm_sum_bound hu
  refine (mul_le_mul_of_nonneg_left (norm_e_lower u) (norm_nonneg A)).trans ?_
  rw [mul_comm, ← norm_mul, sub_mul, one_mul, ← sub_add_sub_cancel (e u * A) B A]
  exact (norm_add_le _ _).trans (add_le_add he (shift_bound f hf h k q))

/-- Geometric sum inverse, with no restriction on the endpoints. -/
theorem linear_inverse (α β : ℝ) (h k : ℤ) :
    ‖∑ n ∈ Ico h k, e (α * (n:ℝ) + β)‖ * |α - round α| ≤ 1 := by
  have aux := rotation_bound (fun n => e (α * (n:ℝ) + β)) (fun n => (norm_e _).le)
    h k 1 α 0 (by
      intro n _
      push_cast
      rw [← e_add, show α + (α * n + β) = α * (n + 1) + β by ring, sub_self, norm_zero])
  push_cast at aux
  linarith

/-! ## Elementary spacing -/

private theorem card_gap (s : Finset ℤ) (d : ℝ) (hs : s.Nonempty)
    (hgap : ∀ m ∈ s, ∀ n ∈ s, m < n → d ≤ (n:ℝ) - m) :
    ∃ m ∈ s, ∃ n ∈ s, (s.card:ℝ) * d ≤ (n:ℝ) - m + d := by
  induction s using Finset.induction_on_min with
  | empty => simp at hs
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, a, by simp, by simp⟩
    obtain ⟨m, hm, n, hnn, hl⟩ := ih hne fun i hi j hj =>
      hgap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    refine ⟨a, mem_insert_self .., n, mem_insert_of_mem hnn, ?_⟩
    linarith [hgap a (mem_insert_self ..) m (mem_insert_of_mem hm) (ha m hm)]

private theorem card_of_span (s : Finset ℤ) {w D : ℝ} (hw : 0 ≤ w) (hD : 0 ≤ D)
    (h : ∀ m ∈ s, ∀ n ∈ s, w * |(n:ℝ) - m| ≤ D) : (s.card:ℝ) * w ≤ D + w := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; positivity
  obtain ⟨m, hm, n, hn, hl⟩ := card_gap s 1 hs (by
    intro a _ b _ hab
    exact_mod_cast (show (1:ℤ) ≤ b - a by omega))
  have he := (mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans (h m hm n hn)
  linarith [mul_le_mul_of_nonneg_right hl hw]

/-- Two points at small positive distance in any dense set. -/
theorem close_pair {X : ℕ} {h : ℤ} {K : ℝ} {S : Finset ℤ} (hK : 0 < K)
    (hX : 2 * K ≤ (X:ℝ)) (hs : S ⊆ Ico h (h + X)) (hd : (X:ℝ) ≤ K * S.card) :
    ∃ m ∈ S, ∃ n ∈ S, m < n ∧ (n:ℝ) - m ≤ 2 * K := by
  have hne : S.Nonempty := by
    by_contra! he
    rw [he, card_empty, Nat.cast_zero, mul_zero] at hd
    linarith
  by_contra! bad
  obtain ⟨m, hm, n, hn, hl⟩ := card_gap S (2 * K) hne fun a ha b hb hab =>
    (bad a ha b hb hab).le
  have ht : (n:ℝ) - m < X := by
    obtain ⟨_, hn'⟩ := mem_Ico.mp (hs hn)
    obtain ⟨hm', _⟩ := mem_Ico.mp (hs hm)
    exact_mod_cast (show n - m < (X:ℤ) by omega)
  linarith

/-! ## Dense affine near-integrality -/

private theorem abs_offset {X : ℕ} {h n : ℤ} (hn : n ∈ Ico h (h + X)) :
    |(n:ℝ) - h| ≤ X := by
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  exact_mod_cast (show -(X:ℤ) ≤ n - h ∧ n - h ≤ (X:ℤ) by omega)

/-- Count the possible integer labels, then the points with each label. The bound
is multiplied by the slope so it is valid even at zero slope. -/
private theorem affine_count {X : ℕ} {h : ℤ} {S : Finset ℤ} {δ ζ ε : ℝ}
    (hs : S ⊆ Ico h (h + X)) (hε : 0 ≤ ε) (v : ℤ → ℤ)
    (hv : ∀ n ∈ S, |δ * (n:ℝ) + ζ - v n| ≤ ε) :
    (S.card:ℝ) * |δ| ≤ (|δ| * X + 2 * ε + 1) * (2 * ε + |δ|) := by
  have diff (m : ℤ) (hm : m ∈ S) (n : ℤ) (hn : n ∈ S) :
      |δ * ((n:ℝ) - m) - (v n - (v m:ℝ))| ≤ 2 * ε := by
    obtain ⟨hm₁,hm₂⟩ := abs_le.mp (hv m hm)
    obtain ⟨hn₁,hn₂⟩ := abs_le.mp (hv n hn)
    apply abs_le.mpr; constructor <;> linarith
  have labels : ((S.image v).card:ℝ) ≤ |δ| * X + 2 * ε + 1 := by
    rw [← mul_one (((S.image v).card):ℝ)]
    apply card_of_span _ zero_le_one (by positivity)
    intro i hi j hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    have hdist : |(n:ℝ) - m| ≤ X := by
      obtain ⟨hm₁,hm₂⟩ := mem_Ico.mp (hs hm)
      obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp (hs hn)
      rw [abs_le]
      exact_mod_cast (show -(X:ℤ) ≤ n - m ∧ n - m ≤ (X:ℤ) by omega)
    rw [one_mul]
    have ht : |δ * ((n:ℝ) - m)| ≤ |δ| * X := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    obtain ⟨hd₁,hd₂⟩ := abs_le.mp (diff m hm n hn)
    apply abs_le.mpr; constructor <;> linarith
  calc
    (S.card:ℝ) * |δ| ≤ ((S.image v).card:ℝ) * (2 * ε + |δ|) := by
      conv_lhs => rw [card_eq_sum_card_image v S, Nat.cast_sum, sum_mul]
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun i _ => card_of_span _ (abs_nonneg _) (by positivity) ?_
      intro m hm n hn
      obtain ⟨hm, him⟩ := mem_filter.mp hm
      obtain ⟨hn, hin⟩ := mem_filter.mp hn
      simpa only [him, hin, sub_self, Int.cast_sub, sub_zero, abs_mul] using diff m hm n hn
    _ ≤ _ := mul_le_mul_of_nonneg_right labels (by positivity)

private theorem tighten {w x s K σ ε : ℝ} (hK : 2 ≤ K) (hx : 0 ≤ x)
    (hd : x ≤ K * s) (hσ : 0 ≤ σ) (htiny : 16 * K ^ 2 * σ ≤ 1)
    (hw : 0 ≤ w) (he : 0 ≤ ε) (hε : ε ≤ 2 * K * σ) (hinit : w ≤ 2 * σ)
    (hc : s * w ≤ (w * x + 2 * ε + 1) * (2 * ε + w)) :
    w * x ≤ 32 * K ^ 2 * σ := by
  have hk : 0 < K := by linarith
  have ha : 2 * ε ≤ 1 := by
    calc
      2 * ε ≤ 4 * K * σ := by linarith
      _ ≤ 16 * K ^ 2 * σ := mul_le_mul_of_nonneg_right (by nlinarith) hσ
      _ ≤ _ := htiny
  have hb : K * (2 * ε + w) ≤ 8 * K ^ 2 * σ := by
    rw [show 8 * K ^ 2 * σ = K * (8 * K * σ) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hK hσ]) hk.le
  have hm : w * x ≤ (w * x + 2) * (8 * K ^ 2 * σ) := by
    calc
      w * x ≤ w * (K * s) := mul_le_mul_of_nonneg_left hd hw
      _ = K * (s * w) := by ring
      _ ≤ K * ((w * x + 2 * ε + 1) * (2 * ε + w)) := mul_le_mul_of_nonneg_left hc hk.le
      _ = (w * x + 2 * ε + 1) * (K * (2 * ε + w)) := by ring
      _ ≤ _ := mul_le_mul (by linarith) hb (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left htiny (mul_nonneg hw hx)]

/-- Near-integrality on a dense subset forces simultaneous rational
approximation of the slope and the value at the left endpoint. -/
theorem affine_inverse_explicit {α β K σ : ℝ} {X : ℕ} {h : ℤ} {S : Finset ℤ}
    (hK : 2 ≤ K) (hX : 2 * K ≤ (X:ℝ)) (hσ : 0 ≤ σ) (htiny : 16 * K ^ 2 * σ ≤ 1)
    (hs : S ⊆ Ico h (h + X)) (hd : (X:ℝ) ≤ K * S.card)
    (hnear : ∀ n ∈ S, ∃ z : ℤ, |α * (n:ℝ) + β - z| ≤ σ) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 2 * K ∧ ∃ a b : ℤ,
      |(q:ℝ) * α - a| * X ≤ 32 * K ^ 2 * σ ∧
      |(q:ℝ) * (α * h + β) - b| ≤ 36 * K ^ 2 * σ := by
  choose! z hz using hnear
  obtain ⟨m, hm, n, hn, hmn, hq⟩ := close_pair (by linarith : 0 < K) hX hs hd
  let q := (n - m).toNat
  have hq' : (q:ℝ) = (n:ℝ) - m := by
    exact_mod_cast (show (q:ℤ) = n - m by unfold q; omega)
  have hqle : (q:ℝ) ≤ 2 * K := hq'.trans_le hq
  let a := z n - z m
  let δ := (q:ℝ) * α - a
  have hw : |δ| ≤ 2 * σ := by
    obtain ⟨hm₁, hm₂⟩ := abs_le.mp (hz m hm)
    obtain ⟨hn₁, hn₂⟩ := abs_le.mp (hz n hn)
    unfold δ a
    rw [hq', Int.cast_sub]
    apply abs_le.mpr; constructor <;> linarith
  -- Clear the coarse rational approximation: now the slope is tiny, and
  -- all the values are still nearly integral with error qσ.
  let v (i : ℤ) := (q:ℤ) * z i - a * i
  have hv (i : ℤ) (hi : i ∈ S) :
      |δ * (i:ℝ) + q * β - v i| ≤ q * σ := by
    have eq : δ * (i:ℝ) + q * β - v i = q * (α * (i:ℝ) + β - z i) := by
      unfold δ v
      push_cast; ring
    rw [eq, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hz i hi) (by positivity)
  have hf : |δ| * X ≤ 32 * K ^ 2 * σ := tighten hK (by positivity) hd hσ htiny
    (abs_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right hqle hσ) hw
    (affine_count hs (by positivity) v hv)
  refine ⟨q, by unfold q; omega, hqle, a, v m + a * h, hf, ?_⟩
  have eq : (q:ℝ) * (α * h + β) - ((v m + a * h:ℤ):ℝ) =
      δ * ((h:ℝ) - m) + (δ * (m:ℝ) + q * β - v m) := by
    unfold δ; push_cast; ring
  rw [eq]
  have ht : |δ * ((h:ℝ) - m)| ≤ 32 * K ^ 2 * σ := by
    rw [abs_mul, abs_sub_comm (h:ℝ)]
    exact (mul_le_mul_of_nonneg_left (abs_offset (hs hm)) (abs_nonneg _)).trans hf
  refine (abs_add_le _ _).trans ((add_le_add ht (hv m hm)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ 4 * K ^ 2 by nlinarith) hσ]

/-- Power-only version of `affine_inverse_explicit`. -/
theorem affine_inverse {α β K σ : ℝ} {X : ℕ} {h : ℤ} {S : Finset ℤ}
    (hK : 2 ≤ K) (hX : 2 * K ≤ (X:ℝ)) (hσ : 0 ≤ σ) (htiny : σ * K ^ 8 ≤ 1)
    (hs : S ⊆ Ico h (h + X)) (hd : (X:ℝ) ≤ K * S.card)
    (hnear : ∀ n ∈ S, ∃ z : ℤ, |α * (n:ℝ) + β - z| ≤ σ) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ^ 8 ∧ ∃ a b : ℤ,
      |(q:ℝ) * α - a| * X ≤ K ^ 8 * σ ∧
      |(q:ℝ) * (α * h + β) - b| ≤ K ^ 8 * σ := by
  have hpow : 36 * K ^ 2 ≤ K ^ 8 := by
    rw [show (8:ℕ) = 6 + 2 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (36:ℝ) ≤ 2^6).trans
      (pow_le_pow_left₀ (by norm_num) hK _)) (sq_nonneg _)
  have ht : 16 * K ^ 2 * σ ≤ 1 := by
    rw [mul_comm] at htiny
    exact (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg K]) hσ).trans htiny
  obtain ⟨q, hq, hl, a, b, ha, hb⟩ := affine_inverse_explicit hK hX hσ ht hs hd hnear
  exact ⟨q, hq, by nlinarith, a, b,
    ha.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg K]) hσ),
    hb.trans (mul_le_mul_of_nonneg_right hpow hσ)⟩

/-! ## Quadratic differencing -/

/-- Expand the square, organize the pairs by their difference, then take
absolute values. Each correlation is over another integer interval. -/
theorem differencing (f : ℤ → ℂ) (h : ℤ) (X : ℕ) :
    ‖∑ n ∈ Ico h (h + X), f n‖ ^ 2 ≤ ∑ t ∈ Ico (-(X:ℤ)) X,
      ‖∑ n ∈ Ico (max h (h - t)) (min (h + X) (h + X - t)), f (n + t) * star (f n)‖ := by
  let D := Ico h (h + X)
  let T := Ico (-(X:ℤ)) X
  have hp : ∀ p ∈ D ×ˢ D, p.1 - p.2 ∈ T := by
    simp only [D, T, mem_product, mem_Ico]
    intro p _; omega
  have eq : (∑ n ∈ D, f n) * star (∑ n ∈ D, f n) = ∑ t ∈ T,
      ∑ n ∈ Ico (max h (h - t)) (min (h + X) (h + X - t)), f (n + t) * star (f n) := by
    calc
      _ = ∑ p ∈ D ×ˢ D, f p.1 * star (f p.2) := by
        rw [sum_product, star_sum, sum_mul]
        simp only [mul_sum]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to (g := fun p => p.1 - p.2) hp]
        apply sum_congr rfl
        intro t _
        symm
        refine sum_nbij' (fun n => (n + t, n)) Prod.snd ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => rfl)
        · simp only [mem_Ico, mem_filter, mem_product, D]
          intro n _; omega
        · simp only [mem_Ico, mem_filter, mem_product, D]
          intro p _; omega
        · rintro ⟨i,j⟩ hp'
          have he : i - j = t := (mem_filter.mp hp').2
          exact Prod.ext (show j + t = i by omega) rfl
  have hn := congrArg (fun z : ℂ => ‖z‖) eq
  rw [norm_mul, norm_star, ← sq] at hn
  exact hn.trans_le (norm_sum_le _ _)

private theorem many_large {T : Finset ℤ} {u : ℤ → ℝ} {x K : ℝ}
    (hx : 0 < x) (hT : (T.card:ℝ) = 2 * x) (hu : ∀ t ∈ T, u t ≤ x)
    (hsum : x ^ 2 ≤ K ^ 2 * ∑ t ∈ T, u t) :
    2 * x ≤ 4 * K ^ 2 * ((T.filter fun t => x ≤ 4 * K ^ 2 * u t).card:ℝ) := by
  have hle : 4 * K ^ 2 * (∑ t ∈ T, u t) ≤
      ∑ t ∈ T, (x + if x ≤ 4 * K ^ 2 * u t then 4 * K ^ 2 * x else 0) := by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    split_ifs with he
    · exact (mul_le_mul_of_nonneg_left (hu t ht) (by positivity : 0 ≤ 4 * K ^ 2)).trans
        (le_add_of_nonneg_left hx.le)
    · linarith
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hT] at hle
  apply (mul_le_mul_iff_left₀ hx).mp
  linarith

/-- A large quadratic sum supplies a dense set of shifts on which its second
coefficient (twice the quadratic coefficient) is nearly integral after scaling. -/
theorem many_shifts {α β γ K : ℝ} {h : ℤ} {X : ℕ} (hX : 0 < X)
    (hbig : (X:ℝ) ≤ K * ‖∑ n ∈ Ico h (h + X), e (α * (n:ℝ) ^ 2 + β * n + γ)‖) :
    ∃ S : Finset ℤ, S ⊆ Ico (-(X:ℤ)) X ∧ 2 * (X:ℝ) ≤ 4 * K ^ 2 * S.card ∧
      ∀ t ∈ S, |2 * α * (t:ℝ) - round (2 * α * t)| ≤ 4 * K ^ 2 / X := by
  let T := Ico (-(X:ℤ)) X
  let D (t : ℤ) := Ico (max h (h - t)) (min (h + X) (h + X - t))
  let f (n : ℤ) := e (α * (n:ℝ) ^ 2 + β * n + γ)
  let u (t : ℤ) := ‖∑ n ∈ D t, f (n + t) * star (f n)‖
  have hsum : (X:ℝ) ^ 2 ≤ K ^ 2 * ∑ t ∈ T, u t := by
    have he := pow_le_pow_left₀ (by positivity) hbig 2
    rw [mul_pow] at he
    exact he.trans (mul_le_mul_of_nonneg_left (differencing f h X) (sq_nonneg _))
  have hu (t : ℤ) (_ : t ∈ T) : u t ≤ X := by
    have hs : D t ⊆ Ico h (h + X) := by
      intro n hn
      simp only [D, mem_Ico] at hn ⊢; omega
    have hcard : ((D t).card:ℝ) ≤ X := by
      exact_mod_cast (card_le_card hs).trans_eq (by simp)
    exact (norm_sum_bound (s := D t) (f := fun n => f (n + t) * star (f n))
      (C := 1) (by simp [f, norm_e])).trans (by rwa [mul_one])
  have hT : (T.card:ℝ) = 2 * X := by
    exact_mod_cast (show T.card = 2 * X by unfold T; rw [Int.card_Ico]; omega)
  have hx : (0:ℝ) < X := by positivity
  refine ⟨T.filter (fun t => (X:ℝ) ≤ 4 * K ^ 2 * u t), filter_subset _ _,
    many_large hx hT hu hsum, ?_⟩
  intro t ht
  have hlarge := (mem_filter.mp ht).2
  have he (n : ℤ) : f (n + t) * star (f n) =
      e (2 * α * (t:ℝ) * n + (α * t ^ 2 + β * t)) := by
    unfold f
    rw [← e_sub, Int.cast_add]
    congr 1; ring
  have hlin : u t * |2 * α * (t:ℝ) - round (2 * α * t)| ≤ 1 := by
    simp only [u, he]
    exact linear_inverse _ _ _ _
  rw [le_div_iff₀ hx, mul_comm]
  refine (mul_le_mul_of_nonneg_right hlarge (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 4 * K ^ 2)).trans_eq (mul_one _)

/-- Once a denominator is known for `α`, shifting by precisely that denominator
controls the linear coefficient, with no second pigeonholing. -/
theorem centered_linear_bound {α β γ K : ℝ} {h : ℤ} {X q : ℕ}
    (hK : 0 ≤ K) (hq : (q:ℝ) ≤ X) (a : ℤ)
    (hbig : (X:ℝ) ≤ K * ‖∑ n ∈ Ico h (h + X), e (α * (n:ℝ) ^ 2 + β * n + γ)‖) :
    |(q:ℝ) * (β + 2 * α * h) - round ((q:ℝ) * (β + 2 * α * h))| * X ≤
      K * (12 * (|(q:ℝ) * α - a| * (X:ℝ) ^ 2) + q) := by
  let f (n : ℤ) := e (α * (n:ℝ) ^ 2 + β * n + γ)
  let u := (q:ℝ) * (β + 2 * α * h)
  let δ := (q:ℝ) * α - a
  have step (n : ℤ) (hn : n ∈ Ico h (h + X)) :
      ‖e u * f n - f (n + q)‖ ≤ 24 * |δ| * X := by
    let m := 2 * (n - h) + (q:ℤ)
    have hm : |(m:ℝ)| ≤ 3 * X := by
      unfold m; push_cast
      obtain ⟨hl,hr⟩ := abs_le.mp (abs_offset hn)
      apply abs_le.mpr; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) q]
    have he : f (n + q) = e (δ * m) * (e u * f n) := by
      have hp : α * ((n + q:ℤ):ℝ) ^ 2 + β * ((n + q:ℤ):ℝ) + γ =
          δ * m + (u + (α * (n:ℝ) ^ 2 + β * n + γ)) + ((a * m:ℤ):ℝ) := by
        unfold u δ m
        push_cast; ring
      unfold f
      rw [hp, e_add, e_int, mul_one, e_add, e_add u]
    rw [he, norm_sub_rev, ← sub_one_mul, norm_mul, norm_mul, norm_e,
      show ‖f n‖ = 1 from norm_e _, one_mul, mul_one]
    refine (norm_e_upper _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ 8 * (|δ| * (3 * X)) := by gcongr
      _ = _ := by ring
  have hr := rotation_bound f (fun _ => (norm_e _).le) h (h + X) q u _ step
  rw [show (Ico h (h + X)).card = X by simp] at hr
  have hh : ‖∑ n ∈ Ico h (h + X), f n‖ * |u - round u| ≤
      12 * (|δ| * (X:ℝ) ^ 2) + q := by linarith only [hr]
  calc
    _ ≤ |u - round u| * (K * ‖∑ n ∈ Ico h (h + X), f n‖) :=
      mul_le_mul_of_nonneg_left hbig (abs_nonneg _)
    _ = K * (‖∑ n ∈ Ico h (h + X), f n‖ * |u - round u|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hK

private theorem lower_cube {L : ℝ} (hL : 2 ≤ L) : 4 * L ≤ 16 * L ^ 3 := by
  have hl := pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 1 ≤ 3)
  rw [pow_one] at hl
  linarith

/-- On a long interval one differencing and the dense affine inverse recover
the quadratic coefficient at scale `X⁻²`. -/
theorem quadratic_leading {α β γ K : ℝ} {h : ℤ} {X : ℕ} (hK : 2 ≤ K)
    (hlong : 16 * (4 * K ^ 2) ^ 3 ≤ (X:ℝ))
    (hbig : (X:ℝ) ≤ K * ‖∑ n ∈ Ico h (h + X), e (α * (n:ℝ) ^ 2 + β * n + γ)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ 4 * (4 * K ^ 2) ∧ ∃ a : ℤ,
      |(q:ℝ) * α - a| * (X:ℝ) ^ 2 ≤ 16 * (4 * K ^ 2) ^ 3 := by
  let L := 4 * K ^ 2
  have hL : 2 ≤ L := by unfold L; nlinarith
  have hLX : 4 * L ≤ X := (lower_cube hL).trans hlong
  have hx : (0:ℝ) < X := by linarith
  obtain ⟨S,hs,hd,hnear⟩ := many_shifts (by exact_mod_cast hx : 0 < X) hbig
  have hs' : S ⊆ Ico (-(X:ℤ)) (-(X:ℤ) + ((2 * X:ℕ):ℤ)) := by
    rwa [show -(X:ℤ) + ((2 * X:ℕ):ℤ) = X by omega]
  have ht : 16 * L ^ 2 * (L / X) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hx, one_mul, mul_assoc, ← pow_succ]
    exact hlong
  obtain ⟨q,hq,hqL,a,_,ha,_⟩ := affine_inverse_explicit (α := 2 * α) (β := 0)
    hL (by push_cast; linarith : 2 * L ≤ ((2 * X:ℕ):ℝ)) (by positivity) ht hs'
    (by push_cast; exact hd)
    (fun t ht => ⟨round (2 * α * t), by rw [add_zero]; exact hnear t ht⟩)
  refine ⟨2 * q, by omega, by push_cast; linarith, a, ?_⟩
  change _ ≤ 16 * L ^ 3
  push_cast at ha ⊢
  rw [← mul_div_assoc, le_div_iff₀ hx] at ha
  rw [show 2 * (q:ℝ) * α = q * (2 * α) by ring]
  linarith only [ha]

/-- **Quadratic Weyl inverse.** A sum of relative size `1/K` on an interval
of length `X` gives a common denominator at most `K^32` for the two nonconstant
coefficients in the expansion around `h`, with errors on scales `X⁻²` and `X⁻¹`. -/
theorem quadratic_inverse {α β γ K : ℝ} {h : ℤ} {X : ℕ} (hK : 2 ≤ K) (hX : 0 < X)
    (hbig : (X:ℝ) ≤ K * ‖∑ n ∈ Ico h (h + X), e (α * (n:ℝ) ^ 2 + β * n + γ)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ^ 32 ∧ ∃ a b : ℤ,
      |(q:ℝ) * α - a| * (X:ℝ) ^ 2 ≤ K ^ 32 ∧
      |(q:ℝ) * (β + 2 * α * h) - b| * X ≤ K ^ 32 := by
  let L := 4 * K ^ 2
  let B := 16 * L ^ 3
  have hk : 0 ≤ K := by linarith
  have hL : 2 ≤ L := by unfold L; nlinarith
  have hLB : 4 * L ≤ B := lower_cube hL
  have hB : 1 ≤ B := by linarith
  have hpow : B ^ 2 ≤ K ^ 32 := by
    calc
      _ = (2:ℝ) ^ 20 * K ^ 12 := by unfold B L; ring
      _ ≤ K ^ 20 * K ^ 12 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hK _) (by positivity)
      _ = _ := by ring
  have hBB : B ≤ K ^ 32 := (show B ≤ B ^ 2 by nlinarith only [hB]).trans hpow
  by_cases hlong : B ≤ X
  · obtain ⟨q,hq,hl,a,ha⟩ := quadratic_leading hK hlong hbig
    have hqB : (q:ℝ) ≤ B := hl.trans hLB
    refine ⟨q,hq,hqB.trans hBB,a,round ((q:ℝ) * (β + 2 * α * h)),ha.trans hBB, ?_⟩
    have hKB : 13 * K ≤ B := by
      have hKL : 13 * K ≤ 4 * L := by unfold L; nlinarith
      exact hKL.trans hLB
    refine (centered_linear_bound hk (hqB.trans hlong) a hbig).trans ?_
    calc
      _ ≤ K * (12 * B + B) := by gcongr
      _ = 13 * K * B := by ring
      _ ≤ B ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hKB (by linarith)
      _ ≤ _ := hpow
  · have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hxx : (X:ℝ) ^ 2 ≤ K ^ 32 :=
      (pow_le_pow_left₀ (by positivity) (le_of_not_ge hlong) 2).trans hpow
    refine ⟨1, by decide, by rw [Nat.cast_one]; exact hB.trans hBB,
      round α, round (β + 2 * α * h), ?_, ?_⟩
    · rw [Nat.cast_one, one_mul]
      exact (mul_le_of_le_one_left (by positivity) (by linarith [abs_sub_round α])).trans hxx
    · rw [Nat.cast_one, one_mul]
      refine (mul_le_of_le_one_left (by positivity)
        (by linarith [abs_sub_round (β + 2 * α * h)])).trans ?_
      exact (show (X:ℝ) ≤ (X:ℝ) ^ 2 by nlinarith only [hx]).trans hxx

/-! ## Uncentered estimates, with the translation cost explicit -/

private theorem uncenter {A B C x y : ℝ} {a b h : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : |A - a| * (x * y) ≤ C) (hb : |B + A * h - b| * y ≤ C) :
    |B - ((b - a * h:ℤ):ℝ)| * (x * y) ≤ C * (x + |(h:ℝ)|) := by
  rw [show B - ((b - a * h:ℤ):ℝ) = (B + A * h - b) - (A - a) * h by push_cast; ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (mul_nonneg hx hy)).trans ?_
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg (h:ℝ)), mul_le_mul_of_nonneg_right hb hx]

/-- `affine_inverse` for the original intercept rather than the one at `h`. -/
theorem affine_inverse_uncentered {α β K σ : ℝ} {X : ℕ} {h : ℤ} {S : Finset ℤ}
    (hK : 2 ≤ K) (hX : 2 * K ≤ (X:ℝ)) (hσ : 0 ≤ σ) (htiny : σ * K ^ 8 ≤ 1)
    (hs : S ⊆ Ico h (h + X)) (hd : (X:ℝ) ≤ K * S.card)
    (hnear : ∀ n ∈ S, ∃ z : ℤ, |α * (n:ℝ) + β - z| ≤ σ) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ^ 8 ∧ ∃ a b : ℤ,
      |(q:ℝ) * α - a| * X ≤ K ^ 8 * σ ∧
      |(q:ℝ) * β - b| * X ≤ K ^ 8 * σ * (X + |(h:ℝ)|) := by
  obtain ⟨q,hq,hl,a,b,ha,hb⟩ := affine_inverse hK hX hσ htiny hs hd hnear
  refine ⟨q,hq,hl,a,b - a * h,ha,?_⟩
  rw [mul_add, ← mul_assoc, add_comm (q * α * (h:ℝ))] at hb
  simpa only [mul_one] using uncenter (x := (X:ℝ)) (by positivity) zero_le_one
    (by rw [mul_one]; exact ha : |(q:ℝ) * α - a| * ((X:ℝ) * 1) ≤ K ^ 8 * σ)
    (by rw [mul_one]; exact hb : |(q:ℝ) * β + q * α * h - b| * 1 ≤ K ^ 8 * σ)

/-- `quadratic_inverse` for the original linear coefficient. -/
theorem quadratic_inverse_uncentered {α β γ K : ℝ} {h : ℤ} {X : ℕ} (hK : 2 ≤ K) (hX : 0 < X)
    (hbig : (X:ℝ) ≤ K * ‖∑ n ∈ Ico h (h + X), e (α * (n:ℝ) ^ 2 + β * n + γ)‖) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ K ^ 32 ∧ ∃ a b : ℤ,
      |(q:ℝ) * α - a| * (X:ℝ) ^ 2 ≤ K ^ 32 ∧
      |(q:ℝ) * β - b| * (X:ℝ) ^ 2 ≤ K ^ 32 * (X + 2 * |(h:ℝ)|) := by
  obtain ⟨q,hq,hl,a,b,ha,hb⟩ := quadratic_inverse hK hX hbig
  refine ⟨q,hq,hl,a,b - a * (2 * h),ha,?_⟩
  rw [show (q:ℝ) * (β + 2 * α * h) = q * β + q * α * ((2 * h:ℤ):ℝ) by push_cast; ring] at hb
  rw [sq] at ha ⊢
  have hu := uncenter (by positivity) (by positivity) ha hb
  rwa [show |((2 * h:ℤ):ℝ)| = 2 * |(h:ℝ)| by push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]] at hu

end E773.Weyl
