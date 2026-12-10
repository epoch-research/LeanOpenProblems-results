import Submission.P773NativeData
import Submission.P773Fold

/-! # Deterministic low-mass exhaustion on a single comb and stride

`largePoly` is an unclipped sum of products of two genuine ambiguity powers.
Its mean `largeCT` is recovered exactly on finite grids.  The fine grid
of length `d * (4*N/d + 1)` contains the original comb, on *every* translate;
positivity on that grid bounds the polynomial by `(4*N/d + 1)` times its
constant term.  The sampled midpoint Gram then treats the stride restriction.
There is no averaging over labels in this file.
-/
namespace P773LowComb
noncomputable section
open Finset P773Native MidpointCombGram773
open scoped BigOperators ComplexConjugate

/-- Differences on the circle, indexed by representatives in `[0,d)`. -/
def smallDiff (d J : ℕ) := (range d).filter fun k => d / d.gcd k ≤ J
def largeDiff (d J : ℕ) := (range d).filter fun k => J < d / d.gcd k

/-- Normalized, *unclipped* two-site statistic at `t,t+z`. -/
def twoSite (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (z t : ℝ) : ℝ :=
  av N f h t ^ 2 * av N f h (t+z) ^ 2

/-- The canonical finite-grid mean of one translated product. -/
def rowCT (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (z : ℝ) : ℝ :=
  (∑ s ∈ range (sampleL N), twoSite N f h z ((s:ℝ) / sampleL N)) / sampleL N

/-- Nonnegative large-difference-pair polynomial on the translated comb.
Here `t` is a frequency offset; the native low mass at `θ` uses `t = θ/d`. -/
def largePoly (N d J : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) : ℝ :=
  ∑ k ∈ largeDiff d J, ∑ j ∈ range d, twoSite N f h ((k:ℝ)/d) (t+(j:ℝ)/d)

/-- Its constant term (including the number `d` of base sites). -/
def largeCT (N d J : ℕ) (f : ℤ → ℂ) (h : ℤ) : ℝ :=
  (d:ℝ) * ∑ k ∈ largeDiff d J, rowCT N f h ((k:ℝ)/d)

theorem twoSite_nonneg (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (z t : ℝ) : 0 ≤ twoSite N f h z t :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem rowCT_nonneg (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (z : ℝ) : 0 ≤ rowCT N f h z :=
  div_nonneg (sum_nonneg fun _ _ => twoSite_nonneg ..) (Nat.cast_nonneg _)

theorem largePoly_nonneg (N d J : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) :
    0 ≤ largePoly N d J f h t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => twoSite_nonneg ..

private theorem av_sq_trig (N : ℕ) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (x : ℝ) :
    ((av N f h x ^ 2 : ℝ) : ℂ) = trig (MidpointCombGram773.box (2*N)) (fun k => hess N f h k / (N:ℂ)^2) x := by
  unfold av trig
  rw [div_pow, ← Complex.normSq_eq_norm_sq, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, amb_power N f hf.2, sum_div]
  apply sum_congr rfl; intro k _; ring

/-- Recover the same Fourier constant term on every sufficiently fine translated grid.
`amb_power` and `grid_translate` prove this for the actual two-site statistic. -/
private theorem grid_spec (N : ℕ) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (z a : ℝ)
    (L : ℕ) (hL : 4*N < L) :
    ((∑ s ∈ range L, twoSite N f h z (a+(s:ℝ)/L) : ℝ):ℂ) =
      (L:ℂ) * ∑ k ∈ MidpointCombGram773.box (2*N),
        (Complex.normSq (hess N f h k / (N:ℂ)^2) : ℂ) * e (z*(k:ℝ)) := by
  let S := MidpointCombGram773.box (2*N)
  let W (k : ℤ) := hess N f h k / (N:ℂ)^2
  let A (k : ℤ) := W k * e (-a*(k:ℝ))
  have he (x : ℝ) : ((av N f h (a+x)^2 : ℝ):ℂ) = trig S A x := by
    rw [av_sq_trig _ _ hf]; unfold trig
    apply sum_congr rfl; intro k _
    dsimp only [A,W]; rw [mul_assoc, ← e_add]; congr 2; ring
  have hn (k : ℤ) : Complex.normSq (A k) = Complex.normSq (W k) := by
    dsimp only [A]; rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (e _),
      show ‖e (-a*(k:ℝ))‖ = 1 from Complex.norm_exp_ofReal_mul_I _]; ring
  have hd : ∀ k ∈ S, ∀ m ∈ S, |m-k| < (L:ℤ) := by
    intro k hk m hm
    simp only [S,MidpointCombGram773.box,mem_Icc,Nat.cast_mul,Nat.cast_ofNat] at hk hm
    apply abs_lt.mpr; omega
  have hprod (s : ℕ) : ((twoSite N f h z (a+(s:ℝ)/L):ℝ):ℂ) =
      trig S A ((s:ℝ)/L) * conj (trig S A ((s:ℝ)/L+z)) := by
    simp only [twoSite, Complex.ofReal_mul, ← he, Complex.conj_ofReal, add_assoc]
  rw [Complex.ofReal_sum]; simp_rw [hprod]
  rw [grid_translate S A z L hd]; simp only [hn,S,W]

theorem row_quadrature (N : ℕ) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (z a : ℝ)
    (L : ℕ) (hL : 4*N < L) :
    (∑ s ∈ range L, twoSite N f h z (a+(s:ℝ)/L)) = (L:ℝ) * rowCT N f h z := by
  have hs : 4*N < sampleL N := by unfold sampleL; omega
  have hsc : (sampleL N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 := grid_spec N f hf h z 0 (sampleL N) hs
  simp only [zero_add] at h0
  apply Complex.ofReal_injective
  rw [grid_spec N f hf h z a L hL, rowCT, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_div, Complex.ofReal_natCast, h0]
  field_simp

/-- The canonical constant term of the *whole* positive pair polynomial, without
any clipping near the threshold. This remains true on arbitrarily translated grids. -/
theorem largePoly_quadrature (N d J : ℕ) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (a : ℝ)
    (L : ℕ) (hL : 4*N < L) :
    (∑ s ∈ range L, largePoly N d J f h (a+(s:ℝ)/L)) = (L:ℝ) * largeCT N d J f h := by
  unfold largePoly largeCT
  rw [sum_comm, mul_left_comm, mul_sum, mul_sum]
  apply sum_congr rfl; intro k _
  rw [sum_comm]
  have ht (j : ℕ) (s : ℕ) : a + (s:ℝ)/L + (j:ℝ)/d = (a+(j:ℝ)/d)+(s:ℝ)/L := by ring
  simp_rw [ht, row_quadrature N f hf h _ _ L hL]
  simp only [sum_const, nsmul_eq_mul, card_range]

/-- A comb is a subset of the translated `d*B` grid. No assertion about Fourier
coefficients of the *clipped* function is ever used. -/
private theorem subcomb_sum_le (d B : ℕ) (hd : 0 < d) (hB : 0 < B)
    (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) (a : ℝ) :
    (∑ j ∈ range d, F (a+(j:ℝ)/d)) ≤ ∑ s ∈ range (d*B), F (a+(s:ℝ)/(d*B:ℕ)) := by
  let emb : ℕ ↪ ℕ := ⟨fun j => j*B, fun _ _ hh => Nat.eq_of_mul_eq_mul_right hB hh⟩
  have sub : (range d).map emb ⊆ range (d*B) := by
    intro s hs; obtain ⟨j,hj,rfl⟩ := mem_map.mp hs
    exact mem_range.mpr ((Nat.mul_lt_mul_right hB).mpr (mem_range.mp hj))
  have he (j : ℕ) : ((emb j : ℕ):ℝ)/(d*B:ℕ) = (j:ℝ)/d := by
    change ((j*B:ℕ):ℝ)/(d*B:ℕ) = _
    push_cast; field_simp
  calc
    _ = ∑ s ∈ (range d).map emb, F (a+(s:ℝ)/(d*B:ℕ)) := by rw [sum_map]; simp only [he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hF _)

/-- **Positive polynomial bound.** For every real offset (not only a sampled
one), the large-difference-pair polynomial is at most `⌊4N/d⌋+1` times its
actual constant term. The proof is nonnegative quadrature on a containing grid. -/
theorem largePoly_le (N d J : ℕ) (hd : 0 < d) (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (a : ℝ) :
    largePoly N d J f h a ≤ ((4*N/d+1:ℕ):ℝ) * largeCT N d J f h := by
  let B := 4*N/d+1
  have hB : 0 < B := Nat.succ_pos _
  have hL : 4*N < d*B := Nat.lt_mul_div_succ _ hd
  have hb (k : ℕ) : (∑ j ∈ range d, twoSite N f h ((k:ℝ)/d) (a+(j:ℝ)/d)) ≤
      (d*B:ℕ) * rowCT N f h ((k:ℝ)/d) :=
    (subcomb_sum_le d B hd hB (twoSite N f h ((k:ℝ)/d)) (twoSite_nonneg N f h ((k:ℝ)/d)) a).trans_eq
      (row_quadrature N f hf h ((k:ℝ)/d) a (d*B) hL)
  unfold largePoly largeCT
  calc
    _ ≤ ∑ k ∈ largeDiff d J, ((d*B:ℕ):ℝ)*rowCT N f h ((k:ℝ)/d) := sum_le_sum fun k _ => hb k
    _ = _ := by rw [←mul_sum, Nat.cast_mul]; change (d:ℝ)*B*_ = (B:ℝ)*((d:ℝ)*_); ring

/-- Count small-denominator differences by injecting `k` into
`(gcd(d,k),k/gcd(d,k)) ∈ divisors(d) × [0,J)`. Includes the zero difference. -/
theorem smallDiff_card {d : ℕ} (hd : 0 < d) (J : ℕ) :
    (smallDiff d J).card ≤ d.divisors.card * J := by
  have hc : (d.divisors ×ˢ range J).card = d.divisors.card * J := by simp
  rw [← hc]
  apply card_le_card_of_injOn (fun k : ℕ => (d.gcd k,k/d.gcd k))
  · intro k hk
    obtain ⟨hk,hJ⟩ := mem_filter.mp hk
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hd.ne'⟩,mem_range.mpr (lt_of_lt_of_le ?_ hJ)⟩
    apply (Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_left k hd)).mpr
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]; exact mem_range.mp hk
  · intro k _ n _ he
    have hh := congrArg (fun p : ℕ × ℕ => p.1*p.2) he
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)] using hh

private theorem shift_sum (d j : ℕ) (F : ℕ → ℝ) (hF : ∀ k, F (d+k) = F k) :
    (∑ k ∈ range d, F (j+k)) = ∑ k ∈ range d, F k := by
  have h1 := sum_range_add F j d
  have h2 := sum_range_add F d j
  simp_rw [hF] at h2
  rw [Nat.add_comm j d] at h1
  linarith

/-- The exact split into circle differences, followed by unclipping only the
large-denominator pairs. `θ` need not be on any selected grid. -/
theorem low_sq_split (N d J : ℕ) (hd : 0 < d) (f : ℤ → ℂ) (h : ℤ) (θ b : ℝ) :
    low N d f h θ b ^ 2 ≤ (d.divisors.card:ℝ) * J * b^2 * mass N d f h θ +
      largePoly N d J f h (θ/d) := by
  classical
  let A (j : ℕ) := av N f h ((θ+j)/d)
  let C (j : ℕ) := if A j ≤ b then A j ^ 2 else 0
  have ha (j : ℕ) : 0 ≤ A j := P773Fold.av_nonneg ..
  have hc (j : ℕ) : 0 ≤ C j := by dsimp only [C]; split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  have hcb (j : ℕ) : C j ≤ b^2 := by
    dsimp only [C]; split_ifs with hh
    · exact pow_le_pow_left₀ (ha _) hh _
    · exact sq_nonneg _
  have hca (j : ℕ) : C j ≤ A j^2 := by dsimp only [C]; split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  have hperiod (j : ℕ) : C (d+j) = C j := by
    have ht : (θ+((d+j:ℕ):ℝ))/d = (θ+(j:ℝ))/d+(1:ℤ) := by push_cast; field_simp; ring
    have he : A (d+j) = A j := by dsimp only [A]; rw [ht, P773Fold.av_add_int]
    simp only [C,he]
  have hsplit (F : ℕ → ℝ) : (∑ k ∈ range d, F k) = (∑ k ∈ smallDiff d J, F k) + ∑ k ∈ largeDiff d J, F k := by
    simpa only [smallDiff,largeDiff,not_le] using
      (sum_filter_add_sum_filter_not (range d) (fun k => d / d.gcd k ≤ J) F).symm
  let U (k : ℕ) := ∑ j ∈ range d, C j * C (j+k)
  have he : low N d f h θ b ^ 2 = ∑ k ∈ range d, U k := by
    change (∑ j ∈ range d, C j)^2 = _
    dsimp only [U]; rw [sum_comm, pow_two, sum_mul]
    apply sum_congr rfl; intro j _
    rw [←mul_sum,shift_sum d j C hperiod]
  have hs (k : ℕ) : U k ≤ b^2 * mass N d f h θ := by
    unfold mass; rw [mul_sum]; apply sum_le_sum; intro j _
    rw [mul_comm (b^2)]; exact mul_le_mul (hca j) (hcb _) (hc _) (sq_nonneg _)
  have hl (k : ℕ) : U k ≤ ∑ j ∈ range d, twoSite N f h ((k:ℝ)/d) (θ/d+(j:ℝ)/d) := by
    apply sum_le_sum; intro j _
    have ht : θ/d + (j:ℝ)/d = (θ+j)/d := by ring
    have hu : (θ+(j:ℝ))/d + (k:ℝ)/d = (θ+((j+k:ℕ):ℝ))/d := by push_cast; ring
    unfold twoSite; rw [ht,hu]
    exact mul_le_mul (hca j) (hca (j+k)) (hc _) (sq_nonneg _)
  rw [he,hsplit]
  apply add_le_add _ (sum_le_sum fun k _ => hl k)
  calc
    _ ≤ ∑ _k ∈ smallDiff d J, b^2 * mass N d f h θ := sum_le_sum fun k _ => hs k
    _ = ((smallDiff d J).card:ℝ)*(b^2 * mass N d f h θ) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ ((d.divisors.card*J:ℕ):ℝ)*(b^2 * mass N d f h θ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast smallDiff_card hd J)
        (mul_nonneg (sq_nonneg _) (P773Fold.mass_nonneg ..))
    _ = _ := by push_cast; ring

/-- **Per-comb bound**, native normalization. In particular there is no factor of
`d` in front of the high-difference sum when `d ≤ N`. -/
theorem per_comb {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (hdN : d ≤ N) (J : ℕ)
    (f : ℤ → ℂ) (hf : slot N f) (h : ℤ) (θ b : ℝ) :
    low N d f h θ b ^ 2 ≤ 15 * d.divisors.card * J * b^2 +
      5 * N * ∑ k ∈ largeDiff d J, rowCT N f h ((k:ℝ)/d) := by
  apply (low_sq_split N d J hd f h θ b).trans
  apply add_le_add
  · calc
      _ ≤ (d.divisors.card:ℝ) * J * b^2 * 15 := by
        gcongr; exact P773Fold.mass_short hN hd hdN f hf h θ
      _ = _ := by ring
  · apply (largePoly_le N d J hd f hf h (θ/d)).trans
    unfold largeCT; rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => rowCT_nonneg ..)
    have he : (4*N/d+1)*d ≤ 5*N := by
      rw [Nat.add_mul,one_mul]; have hh := Nat.div_mul_le_self (4*N) d; omega
    exact_mod_cast he

/-- Actual midpoint envelope at the pair of frequencies `l+z,z-l`. -/
def diagPair (N : ℕ) (f : ℤ → ℂ) (l z : ℝ) : ℝ :=
  ∑ p : Fin 2, (diag N f p.val (l+z) + diag N f p.val (z-l))

/-- Whole integer stride in the allowed displacement box (including `0`). -/
def stride (N r : ℕ) := (MidpointCombGram773.box (2*N)).filter fun h => (r:ℤ) ∣ h

/-- The only spectral remainder for a single comb and stride. -/
def diagSum (N d r J : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑ k ∈ largeDiff d J, ∑ i ∈ range r, diagPair N f ((i:ℝ)/r) ((k:ℝ)/d)

private theorem rowCT_scaled {N : ℕ} (hN : 0 < N) (f : ℤ → ℂ) (h : ℤ) (z : ℝ) :
    rowCT N f h z * ((sampleL N:ℝ)*(N:ℝ)^4) =
      ∑ s ∈ range (sampleL N), Complex.normSq (amb N f h ((s:ℝ)/sampleL N)) *
        Complex.normSq (amb N f h ((s:ℝ)/sampleL N+z)) := by
  have hL : (sampleL N:ℝ) ≠ 0 := by unfold sampleL; positivity
  unfold rowCT; rw [←mul_assoc, div_mul_cancel₀ _ hL, sum_mul]
  apply sum_congr rfl; intro s _
  unfold twoSite av; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  field_simp

/-- Re-normalized `actual_sample_bound`; the `N^4` here comes from four
normalized ambiguity factors. No positivity of the character transform is used. -/
theorem rowCT_fourier {N : ℕ} (hN : 0 < N) (f : ℤ → ℂ) (hf : slot N f) (l z : ℝ) :
    2 * (N:ℝ)^4 * ‖∑ h ∈ MidpointCombGram773.box (2*N), e (l*(h:ℝ)) * (rowCT N f h z:ℂ)‖ ≤
      diagPair N f l z := by
  let L := sampleL N
  have hL : 4*N < L := by dsimp [L,sampleL]; omega
  have hLr : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he (h : ℤ) : (∑ s ∈ range L, (Complex.normSq (amb N f h ((s:ℝ)/L)) : ℂ) *
      (Complex.normSq (amb N f h ((s:ℝ)/L+z)) : ℂ)) =
      (rowCT N f h z:ℂ) * ((L:ℂ)*(N:ℂ)^4) := by
    exact_mod_cast (rowCT_scaled hN f h z).symm
  let T := ∑ h ∈ MidpointCombGram773.box (2*N), e (l*(h:ℝ)) * (rowCT N f h z:ℂ)
  have ht : (∑ h ∈ MidpointCombGram773.box (2*N), e (l*(h:ℝ)) * ∑ s ∈ range L,
      (Complex.normSq (amb N f h ((s:ℝ)/L)) : ℂ) * (Complex.normSq (amb N f h ((s:ℝ)/L+z)) : ℂ)) =
      T*((L:ℂ)*(N:ℂ)^4) := by
    dsimp only [T]; rw [sum_mul]; apply sum_congr rfl; intro h _; rw [he,mul_assoc]
  have hs := actual_sample_bound N f hf.2 l z L hL
  rw [ht, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at hs
  apply (mul_le_mul_iff_right₀ hLr).mp
  calc
    _ = 2*(‖T‖*((L:ℝ)*(N:ℝ)^4)) := by dsimp only [T]; ring
    _ ≤ _ := hs

/-- Root-of-unity test for any signed integer, including multiples outside the
no-wrap grid; reduction mod `r` feeds the previously checked `geom_orth`. -/
theorem orth_stride {r : ℕ} (hr : 0 < r) (h : ℤ) :
    (∑ i ∈ range r, e ((i:ℝ)/r*(h:ℝ))) = if (r:ℤ) ∣ h then (r:ℂ) else 0 := by
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  have hr'' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hh : ((h%(r:ℤ):ℤ):ℝ) + (r:ℝ)*((h/(r:ℤ):ℤ):ℝ) = h := by
    exact_mod_cast Int.emod_add_mul_ediv h r
  have he (i : ℕ) : e ((i:ℝ)/r*(h:ℝ)) = e ((i:ℝ)/r*((h%r:ℤ):ℝ)) := by
    rw [show (i:ℝ)/r*(h:ℝ) = (i:ℝ)/r*((h%r:ℤ):ℝ) + (((i:ℤ)*(h/r):ℤ):ℝ) by
      simp only [Int.cast_mul,Int.cast_natCast]; field_simp; linear_combination (i:ℝ)*hh.symm,
      e_add, e_int, mul_one]
  simp_rw [he]
  rw [geom_orth r _ (by rw [abs_of_nonneg (Int.emod_nonneg _ hr'.ne')]; exact Int.emod_lt_of_pos _ hr')]
  simp only [Int.dvd_iff_emod_eq_zero]

theorem stride_character_sum {r : ℕ} (hr : 0 < r) (S : Finset ℤ) (F : ℤ → ℂ) :
    (r:ℂ) * (∑ h ∈ S.filter (fun h => (r:ℤ) ∣ h), F h) =
      ∑ i ∈ range r, ∑ h ∈ S, e ((i:ℝ)/r*(h:ℝ))*F h := by
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl; intro h _
  rw [←sum_mul, orth_stride hr]; split_ifs <;> simp

/-- **Per-stride two-site bound**, before summing over large denominators. -/
theorem stride_rowCT {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (f : ℤ → ℂ) (hf : slot N f) (z : ℝ) :
    2 * (N:ℝ)^4 * ((r:ℝ) * ∑ h ∈ stride N r, rowCT N f h z) ≤
      ∑ i ∈ range r, diagPair N f ((i:ℝ)/r) z := by
  let S := MidpointCombGram773.box (2*N)
  let T (i : ℕ) := ∑ h ∈ S, e ((i:ℝ)/r*(h:ℝ)) * (rowCT N f h z:ℂ)
  have he : (r:ℝ) * (∑ h ∈ stride N r, rowCT N f h z) = ‖∑ i ∈ range r, T i‖ := by
    dsimp only [T]; rw [← stride_character_sum hr, norm_mul, Complex.norm_natCast, ← Complex.ofReal_sum,
      Complex.norm_of_nonneg (sum_nonneg fun _ _ => rowCT_nonneg ..)]; rfl
  rw [he]
  calc
    _ ≤ 2*(N:ℝ)^4 * (∑ i ∈ range r, ‖T i‖) := by gcongr; exact norm_sum_le ..
    _ ≤ _ := by rw [mul_sum]; apply sum_le_sum; intro i _; exact rowCT_fourier hN f hf _ _

/-- The stride counting weight is `≤ 4 + r/N` (not `O(r)`). -/
theorem stride_card_mul {N r : ℕ} (hr : 0 < r) :
    (stride N r).card * r ≤ 4*N+r := by
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  have ht : (stride N r).card ≤ (MidpointCombGram773.box (2*N/r)).card := by
    apply card_le_card_of_injOn (fun k : ℤ => k/(r:ℤ))
    · intro k hk
      obtain ⟨hk,⟨l,rfl⟩⟩ := mem_filter.mp hk
      change (r:ℤ)*l/(r:ℤ) ∈ MidpointCombGram773.box (2*N/r)
      rw [Int.mul_ediv_cancel_left _ hr'.ne']
      obtain ⟨hl,hh⟩ := mem_Icc.mp hk
      apply mem_Icc.mpr; rw [Int.natCast_ediv]
      constructor
      · rw [neg_le, Int.le_ediv_iff_mul_le hr']; linarith
      · rw [Int.le_ediv_iff_mul_le hr']; linarith
    · intro k hk j hj he
      obtain ⟨_,⟨l,rfl⟩⟩ := mem_filter.mp hk
      obtain ⟨_,⟨m,rfl⟩⟩ := mem_filter.mp hj
      simpa only [Int.mul_ediv_cancel_left _ hr'.ne'] using congrArg (fun z : ℤ => (r:ℤ)*z) he
  have hcard (m : ℕ) : (MidpointCombGram773.box m).card = 2*m+1 := by
    unfold MidpointCombGram773.box; rw [Int.card_Icc]; omega
  rw [hcard] at ht
  calc
    _ ≤ (2*(2*N/r)+1)*r := Nat.mul_le_mul_right _ ht
    _ = 2*((2*N/r)*r)+r := by ring
    _ ≤ _ := by have hh := Nat.div_mul_le_self (2*N) r; omega

/-- Strided total of the high-difference constant coefficients, in exactly the
units needed by `per_comb`; this intermediate does not require `d,r ≤ N`. -/
theorem stride_large {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (d J : ℕ)
    (f : ℤ → ℂ) (hf : slot N f) :
    (r:ℝ) * (∑ h ∈ stride N r, ∑ k ∈ largeDiff d J, rowCT N f h ((k:ℝ)/d)) ≤
      diagSum N d r J f / (2*(N:ℝ)^4) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*(N:ℝ)^4)).mpr
  rw [mul_comm _ (2*(N:ℝ)^4), sum_comm (s:=stride N r) (t:=largeDiff d J),mul_sum,mul_sum]
  apply sum_le_sum; intro k _; exact stride_rowCT hN hr f hf _

/-- **Per-comb, per-stride theorem.** Every displacement can use a different
arbitrary real offset. Both constants are absolute and independent of the slot,
the offset selector, the threshold, the comb and the stride. No `(r,d)=1`
hypothesis or label-marginal assumption is needed in this deterministic step. -/
theorem per_stride {N d r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (hdN : d ≤ N) (hrN : r ≤ N) (J : ℕ) (f : ℤ → ℂ) (hf : slot N f) (θ : ℤ → ℝ) (b : ℝ) :
    ((r:ℝ)/N) * (∑ h ∈ stride N r, low N d f h (θ h) b ^ 2) ≤
      75 * d.divisors.card * J * b^2 + (5 / (2*(N:ℝ)^4)) * diagSum N d r J f := by
  let S := stride N r
  let A := (15:ℝ)*d.divisors.card*J*b^2
  let V (h : ℤ) := ∑ k ∈ largeDiff d J, rowCT N f h ((k:ℝ)/d)
  have hNr : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcard : ((r:ℝ)*S.card)/N ≤ 5 := by
    apply (div_le_iff₀ hNr).mpr; rw [mul_comm (r:ℝ)]
    have he : (stride N r).card*r ≤ 5*N := (stride_card_mul hr).trans (by omega)
    exact_mod_cast he
  have hV : (r:ℝ)*(∑ h ∈ S, V h) ≤ diagSum N d r J f / (2*(N:ℝ)^4) := stride_large hN hr d J f hf
  calc
    _ ≤ ((r:ℝ)/N) * (∑ h ∈ S, (A + 5*(N:ℝ)*V h)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => per_comb hN hd hdN J f hf h (θ h) b) (by positivity)
    _ = (((r:ℝ)*S.card)/N)*A + 5*((r:ℝ) * ∑ h ∈ S, V h) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ←mul_sum]; field_simp
    _ ≤ 5*A + 5*(diagSum N d r J f/(2*(N:ℝ)^4)) :=
      add_le_add (mul_le_mul_of_nonneg_right hcard hA) (mul_le_mul_of_nonneg_left hV (by norm_num))
    _ = _ := by dsimp only [A]; ring

/-- Fully expanded signature for consumers of the packing estimate. -/
theorem per_stride_explicit {N d r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (hdN : d ≤ N) (hrN : r ≤ N) (J : ℕ) (f : ℤ → ℂ) (hf : slot N f) (θ : ℤ → ℝ) (b : ℝ) :
    ((r:ℝ)/N) * (∑ h ∈ (MidpointCombGram773.box (2*N)).filter (fun h => (r:ℤ) ∣ h),
      low N d f h (θ h) b ^ 2) ≤
      75 * d.divisors.card * J * b^2 + (5 / (2*(N:ℝ)^4)) *
        ∑ k ∈ (range d).filter (fun k => J < d / d.gcd k), ∑ i ∈ range r, ∑ p : Fin 2,
          (diag N f p.val ((i:ℝ)/r+(k:ℝ)/d) + diag N f p.val ((k:ℝ)/d-(i:ℝ)/r)) :=
  per_stride hN hd hr hdN hrN J f hf θ b

/-- The attained low-mass maximum used by the folded trilinear estimates. -/
theorem per_stride_supLow {N d r : ℕ} (hN : 0 < N) (hd : 0 < d) (hr : 0 < r)
    (hdN : d ≤ N) (hrN : r ≤ N) (J : ℕ) (f : ℤ → ℂ) (hf : slot N f) (b : ℝ) :
    ((r:ℝ)/N) * (∑ h ∈ stride N r, P773Fold.supLow N d f h b ^ 2) ≤
      75 * d.divisors.card * J * b^2 + (5 / (2*(N:ℝ)^4)) * diagSum N d r J f := by
  classical
  choose s _ hs using fun h : ℤ => P773Fold.supLow_attained N d f h b
  simp_rw [hs]
  exact per_stride hN hd hr hdN hrN J f hf (fun h => ordinate (sampleL N) (s h)) b

end
end P773LowComb
