import FormalConjecturesUtil
import Submission.Proof.Lite23

/-! # The small-period nonzero-cofactor transform

An exact pullback isolates the integral cofactor `k` in a clipped residue
count.  Subsequent bounds require one estimate on short unit residue classes.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


noncomputable section
namespace Erdos970.ClipCount31
open Finset

def cofactors (K:ℕ) : Finset ℤ := (Icc (-(K:ℤ)) (K:ℤ)).erase 0

def clipped (A c v w D Y : ℤ) : Finset ℤ :=
  (Ioc 0 Y).filter fun t => t ≡ c [ZMOD w] ∧ D ∣ v*t-A ∧ v*t ≠ A

def lifts (A c v w D Y:ℤ) (K:ℕ) : Finset ℤ :=
  (cofactors K).filter fun k => 0 < A+D*k ∧ A+D*k ≤ v*Y ∧ D*k ≡ v*c-A [ZMOD v*w]

lemma mem_cofactors {K:ℕ} {k:ℤ} : k∈cofactors K ↔ k≠0 ∧ |k| ≤ (K:ℤ) := by simp [cofactors,abs_le]

/-- The clipped observations and the nonzero cofactors are in exact bijection.
No coprimality restrictions on the two periods are necessary here. -/
lemma clipped_card {A c v w D Y:ℤ} {K:ℕ} (hv:0 < v) (hD:0 < D)
    (hK: |A|+v*Y ≤ (K:ℤ)*D) : (clipped A c v w D Y).card = (lifts A c v w D Y K).card := by
  let f (t:ℤ) := (v*t-A)/D
  let g (k:ℤ) := (A+D*k)/v
  have hf {t:ℤ} (ht:t∈clipped A c v w D Y) :
      f t ∈ lifts A c v w D Y K ∧ D*f t = v*t-A := by
    obtain ⟨ht0,hr,he,hne⟩ := mem_filter.mp ht
    obtain ⟨t0,tY⟩ := mem_Ioc.mp ht0
    have h : D*f t = v*t-A := Int.mul_ediv_cancel' he
    have h0 : f t ≠ 0 := by intro H; rw [H,mul_zero] at h; omega
    have hk : |f t| ≤ (K:ℤ) := by
      have hc := congrArg abs h
      rw [abs_mul,abs_of_pos hD] at hc
      have hd : |v*t-A| ≤ v*Y+|A| := by
        apply (abs_sub _ _).trans
        rw [abs_of_pos (mul_pos hv t0)]; linarith [mul_le_mul_of_nonneg_left tY hv.le]
      nlinarith
    have hc := hr.mul_left' (c:=v)
    have hr' : D*f t ≡ v*c-A [ZMOD v*w] := by simpa [h] using hc.sub (.refl A)
    exact ⟨mem_filter.mpr ⟨mem_cofactors.mpr ⟨h0,hk⟩,by nlinarith,by nlinarith,hr'⟩,h⟩
  have hg {k:ℤ} (hk:k∈lifts A c v w D Y K) :
      g k ∈ clipped A c v w D Y ∧ v*g k = A+D*k := by
    obtain ⟨hkK, h0, hY, hc⟩ := mem_filter.mp hk
    have hk0 := (mem_cofactors.mp hkK).1
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hc
    have he : v ∣ A+D*k := ⟨c-w*z,by linarith only [hz]⟩
    have h : v*g k = A+D*k := Int.mul_ediv_cancel' he
    have hr : g k ≡ c [ZMOD w] := by
      apply Int.ModEq.mul_left_cancel' hv.ne'
      exact Int.modEq_iff_dvd.mpr ⟨z,by linarith only [hz,h]⟩
    have hd : D ∣ v*g k-A := ⟨k,by omega⟩
    have hne : v*g k ≠ A := by
      intro H
      have hh : D*k = 0 := by omega
      exact hk0 ((mul_eq_zero.mp hh).resolve_left hD.ne')
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hr,hd,hne⟩,h⟩
    · apply pos_of_mul_pos_right (a:=v) _ hv.le; omega
    · apply (mul_le_mul_iff_right₀ hv).mp; omega
  refine card_bij' (fun t _ => f t) (fun k _ => g k) (fun _ h => (hf h).1) (fun _ h => (hg h).1) ?_ ?_
  · intro t ht
    change (A+D*f t)/v=t
    rw [(hf ht).2]
    simp [hv.ne']
  · intro k hk
    change (v*g k-A)/D=k
    rw [(hg hk).2]
    simp [hD.ne']


/-- Bounds on numerator sums over unit congruences on every closed interval
contained in the chosen integer dyad. Width zero is covered by `β`. -/
def APBound (a : ℤ → ℝ) (M M' Q:ℤ) (α β:ℝ) : Prop :=
  ∀ l r t:ℤ, M ≤ l → l ≤ r → r ≤ M' → IsCoprime t Q →
    |∑ m∈Icc l r with m ≡ t [ZMOD Q], a m| ≤ α*((r-l:ℤ):ℝ)/(Q:ℝ)+β

def slab (M M' A H x Q b:ℤ) : Finset ℤ :=
  (Icc M M').filter fun m => 0 < A+x*m ∧ A+x*m ≤ H ∧ x*m ≡ b [ZMOD Q]

/-- Cutting an affine slab and a unit product congruence forces a single unit
residue in an interval of width at most `H/|x|`, for either sign of `x`. -/
lemma slab_bound {M M' A H x Q b:ℤ} {a:ℤ → ℝ} {α β:ℝ}
    (hQ: 0 < Q) (hH:0 ≤ H) (hx:x≠0) (hb:IsCoprime b Q) (hα:0 ≤ α) (hβ:0 ≤ β)
    (hap:APBound a M M' Q α β) :
    |∑m∈slab M M' A H x Q b,a m| ≤ α*H/(Q*|(x:ℝ)|)+β := by
  classical
  let S := slab M M' A H x Q b
  change |∑m∈S,a m| ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp only [sum_empty, abs_zero]; positivity
  let l := S.min' h
  let r := S.max' h
  have mS (m:ℤ) : m∈S ↔ (M ≤ m ∧ m ≤ M') ∧ 0 < A+x*m ∧ A+x*m ≤ H ∧ x*m ≡ b [ZMOD Q] := by simp [S,slab]
  obtain ⟨⟨hMl,_⟩,hl0,hlH,hlq⟩ := (mS l).mp (min'_mem _ _)
  obtain ⟨⟨_,hrM⟩,hr0,hrH,hrq⟩ := (mS r).mp (max'_mem _ _)
  have hlr : l ≤ r := min'_le _ _ (max'_mem _ _)
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hlq
  have hb' : IsCoprime (x*l) Q := by
    apply IsCoprime.of_add_mul_left_left (z:=z)
    rw [show x*l + Q*z = b by omega]; exact hb
  have hxq := Int.isCoprime_iff_gcd_eq_one.mp hb'.of_mul_left_left.symm
  have hrepr : S = (Icc l r).filter fun m => m≡l [ZMOD Q] := by
    ext m; rw [mem_filter, mem_Icc]
    constructor
    · intro hm
      have hh := (((mS m).mp hm).2.2.2.trans hlq.symm).cancel_left_div_gcd hQ
      exact ⟨⟨min'_le _ _ hm, le_max' _ _ hm⟩,by simpa [hxq] using hh⟩
    · rintro ⟨⟨hlm,hmr⟩,hcl⟩
      refine (mS m).mpr ⟨⟨hMl.trans hlm,hmr.trans hrM⟩,?_,?_,(hcl.mul_left x).trans hlq⟩
      · rcases le_total 0 x with ht|ht
        · linarith only [hl0,mul_le_mul_of_nonneg_left hlm ht]
        · linarith only [hr0,mul_le_mul_of_nonpos_left hmr ht]
      · rcases le_total 0 x with ht|ht
        · linarith only [hrH,mul_le_mul_of_nonneg_left hmr ht]
        · linarith only [hlH,mul_le_mul_of_nonpos_left hlm ht]
  have hwidth : |x| *(r-l) ≤ H := by
    rcases le_total 0 x with ht | ht
    · rw [abs_of_nonneg ht]; linarith only [hl0,hrH]
    · rw [abs_of_nonpos ht]; linarith only [hlH,hr0]
  rw [hrepr]
  apply (hap l r l hMl hlr hrM hb'.of_mul_left_right).trans
  have hw : |(x:ℝ)| * ((r:ℝ)-(l:ℝ)) ≤ (H:ℝ) := by exact_mod_cast hwidth
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hxr : (0:ℝ) < |(x:ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  push_cast
  gcongr 1
  rw [div_le_div_iff₀ hQr (mul_pos hQr hxr)]
  have hh := mul_le_mul_of_nonneg_left hw (mul_nonneg hα hQr.le)
  linarith only [hh]

lemma cofactors_sum (K:ℕ) (g:ℤ→ℝ) :
    (∑k∈cofactors K,g k) = ∑j∈Icc 1 K,(g j+g (-(j:ℤ))) := by
  classical
  let S := Icc 1 K
  let f (j:ℕ) := (j:ℤ)
  let h (j:ℕ) := -(j:ℤ)
  have hf (i:ℕ) (hi:i∈S) : 1 ≤ i ∧ i ≤ K := mem_Icc.mp hi
  have H : cofactors K = S.image f ∪ S.image h := by
    ext k; rw [mem_cofactors, mem_union, mem_image, mem_image]
    simp only [S, h, f, mem_Icc]
    constructor
    · rintro ⟨hk,hk'⟩
      rw [abs_le] at hk'
      by_cases hh : 0 < k
      · exact Or.inl ⟨k.toNat, by omega,by omega⟩
      · exact Or.inr ⟨(-k).toNat,by omega,by omega⟩
    · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) <;> rw [abs_le] <;> omega
  have hdis : Disjoint (S.image f) (S.image h) := by
    apply disjoint_left.mpr
    intro k hk hk'; rcases mem_image.mp hk with ⟨i,hi,rfl⟩
    rcases mem_image.mp hk' with ⟨j,hj,e⟩
    have := hf i hi; have := hf j hj; dsimp [f,h] at e; omega
  rw [H, sum_union hdis, sum_image, sum_image, sum_add_distrib]
  · intro i _ j _ h1; dsimp [h] at h1; omega
  · intro i _ j _ h1; dsimp [f] at h1; omega

lemma cofactors_price (K:ℕ) (U V:ℝ) (hU:0 ≤ U) :
    (∑ k ∈cofactors K,(U/|(k:ℝ)| + V)) ≤ 2*U*(1+Real.log K)+2*K*V := by
  rw [cofactors_sum]
  simp only [Int.cast_natCast,Int.cast_neg,abs_neg,Nat.abs_cast]
  have H : (∑j∈Icc 1 K, (U/(j:ℝ)+V+(U/(j:ℝ)+V))) =
      2*U*(harmonic K:ℝ)+2*K*V := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp [sum_add_distrib,div_eq_mul_inv,← mul_sum,Nat.card_Icc]
    ring
  rw [H]; gcongr; exact harmonic_le_one_add_log K


/-- The raw signed cofactor contribution on one fixed second arm. The main
term has no dependence on the distance of the host `A/v` from the interval. -/
lemma clipped_row {A c v w F Y M M':ℤ} {K:ℕ} {a:ℤ→ℝ} {α β:ℝ}
    (hv:0 < v) (hw:0 < w) (hF:0 < F) (hY:0 ≤ Y) (hM:0 < M) (hb:IsCoprime (v*c-A) (v*w))
    (hK: |A|+v*Y ≤ (K:ℤ)*(F*M)) (hα:0 ≤ α) (hβ:0 ≤ β) (hap:APBound a M M' (v*w) α β) :
    |∑m∈Icc M M', a m * (clipped A c v w (F*m) Y).card| ≤ 2*(α*Y/(w*F))*(1+Real.log K)+2*K*β := by
  classical
  have H (m:ℤ) (hm:m∈Icc M M') := clipped_card (w:=w) (c:=c) hv (mul_pos hF (hM.trans_le (mem_Icc.mp hm).1))
    (hK.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mem_Icc.mp hm).1 hF.le) (by positivity)))
  have hr : (∑m∈Icc M M', a m * (clipped A c v w (F*m) Y).card) =
      ∑k∈cofactors K,∑m∈slab M M' A (v*Y) (F*k) (v*w) (v*c-A), a m := by
    trans ∑m∈Icc M M',a m*(lifts A c v w (F*m) Y K).card
    · exact sum_congr rfl (fun m hm => by rw [H _ hm])
    simp only [lifts, natCast_card_filter, mul_sum, mul_ite, mul_one, mul_zero,slab,sum_filter]
    rw [sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro m _
    rw [mul_right_comm F m k]
  rw [hr]
  apply (abs_sum_le_sum_abs ..).trans
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hF' : (0:ℝ)<F := by exact_mod_cast hF
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hY' : (0:ℝ) ≤ Y := by exact_mod_cast hY
  apply le_trans _ (cofactors_price K (α*Y/(w*F)) β (by positivity))
  apply sum_le_sum; intro k hk
  have hk0 := (mem_cofactors.mp hk).1
  have B := slab_bound (x:=F*k) (A:=A) (H:=v*Y) (mul_pos hv hw) (mul_nonneg hv.le hY)
    (mul_ne_zero hF.ne' hk0) hb hα hβ hap
  convert B using 1 <;> try rfl
  push_cast
  rw [abs_mul,abs_of_pos hF']
  field_simp

/-- Sum on a complete dyad of the second arm.  Vanishing coefficients implement
any partial interval or independent support there. -/
lemma clipped_rectangle {A c v w s Y M M' N:ℤ} {K:ℕ} {a b:ℤ→ℝ} {α β B:ℝ}
    (hv:0 < v) (hw:0 < w) (hs:0 < s) (hY:0 ≤ Y) (hM:0 < M) (hN:0 < N)
    (ht:IsCoprime (v*c-A) (v*w)) (hK: |A|+v*Y ≤ (K:ℤ)*(s*N*M))
    (hα:0 ≤ α) (hβ:0 ≤ β) (hap:APBound a M M' (v*w) α β)
    (hb:∀n∈Ico N (2*N), |b n| ≤ B) :
    |∑n∈Ico N (2*N), b n * ∑m∈Icc M M', a m * (clipped A c v w (s*n*m) Y).card| ≤ B * (2*(α*Y/(w*s))*(1+Real.log K)+2*K*β*N) := by
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hY' : (0:ℝ) ≤ Y := by exact_mod_cast hY
  have hL : 0 ≤ Real.log K := Real.log_natCast_nonneg _
  have row (n:ℤ) (hn:n∈Ico N (2*N)) := clipped_row (A:=A) (c:=c) hv hw
    (mul_pos hs (hN.trans_le (mem_Ico.mp hn).1)) hY hM ht
    (hK.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mem_Ico.mp hn).1 hs.le) hM.le) (by positivity))) hα hβ hap
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _n ∈ Ico N (2*N), B*(2*(α*Y/(w*(s*N)))*(1+Real.log K)+2*K*β) := by
      apply sum_le_sum; intro n hn
      rw [abs_mul]
      have hnn : (N:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
      apply mul_le_mul (hb _ hn) _ (abs_nonneg _) ((abs_nonneg _).trans (hb _ hn))
      apply (row n hn).trans
      push_cast
      gcongr
    _ = _ := by
      rw [sum_const, Int.card_Ico, nsmul_eq_mul]
      have he : ((2*N-N).toNat:ℝ)=(N:ℝ) := by exact_mod_cast (show ((2*N-N).toNat:ℤ)=N by omega)
      rw [he]; field_simp


/-- Finite Abel inequality for a decreasing nonnegative weight. -/
lemma abel {w a : ℕ → ℝ} {n:ℕ} {B:ℝ} (hw : ∀i, 0 ≤ w i) (ha : Antitone w)
    (hp : ∀ j ≤ n, |∑i∈range j, a i| ≤ B) :
    |∑i∈range n, w i * a i| ≤ w 0 * B := by
  have H := sum_range_by_parts w a n
  simp only [smul_eq_mul] at H
  rw [H]
  apply (abs_sub _ _).trans
  have hl : |w (n-1)*(∑i∈range n,a i)| ≤ w (n-1)*B := by
    rw [abs_mul,abs_of_nonneg (hw _)]
    exact mul_le_mul_of_nonneg_left (hp _ le_rfl) (hw _)
  have hr : |∑i∈range (n-1), (w (i+1)-w i)*(∑j∈range (i+1),a j)| ≤ (w 0 - w (n-1))*B := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [← sum_range_sub',sum_mul]
    apply sum_le_sum; intro i hi
    have he := ha (Nat.le_succ i)
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact mul_le_mul_of_nonneg_left (hp (i+1) (by have := mem_range.mp hi; omega)) (sub_nonneg.mpr he)
  linarith only [hl,hr]

private lemma sum_shift (M:ℤ) (k:ℕ) (a:ℤ→ℝ) :
    (∑ i∈range k, a (M+i)) = ∑ m∈Icc M (M+k-1), a m := by
  let f (i:ℕ) := M+(i:ℤ)
  have h : Icc M (M+k-1) = (range k).image f := by
    ext t
    simp only [mem_Icc,mem_image,mem_range,f]
    constructor
    · intro h; exact ⟨(t-M).toNat,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩; omega
  rw [h,sum_image]; intro i _ j _ he; dsimp [f] at he; omega

/-- The expected CRT count has a reciprocal factor on each open arm. -/
lemma reciprocal_arm {M M':ℤ} {a:ℤ→ℝ} {α β:ℝ} (hM:0 < M) (hMM:M ≤ M') (hα:0 ≤ α)
    (hβ:0 ≤ β) (h:APBound a M M' 1 α β) :
    |∑m∈Icc M M',a m/m| ≤ (α*((M'-M:ℤ):ℝ)+β)/M := by
  let n := (M'-M+1).toNat
  have hn : (n:ℤ) = M'-M+1 := by dsimp [n]; omega
  let w (i:ℕ) := (1:ℝ)/((M+i:ℤ):ℝ)
  let f (i:ℕ) := a (M+i)
  have H := abel (n:=n) (B:=α*((M'-M:ℤ):ℝ)+β) (w:=w) (a:=f)
    (fun i => by dsimp [w]; positivity) (fun i j _ => by dsimp [w]; gcongr) (by
      intro k hk
      dsimp only [f]; rw [sum_shift]
      cases k with
      | zero =>
        simp only [Nat.cast_zero, add_zero, Icc_eq_empty_of_lt (show M-1<M by omega), sum_empty, abs_zero]
        exact add_nonneg (mul_nonneg hα (by exact_mod_cast (show (0:ℤ) ≤ M'-M by omega))) hβ
      | succ k =>
        have hl : M ≤ M+(k+1:ℕ)-1 := by omega
        have hr : M+(k+1:ℕ)-1 ≤ M' := by omega
        have hb := h M _ 0 le_rfl hl hr isCoprime_one_right
        rw [filter_true_of_mem (fun _ _ => Int.modEq_one), Int.cast_one, div_one] at hb
        apply hb.trans
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ hα
        exact_mod_cast sub_le_sub_right hr M)
  have heq : M + (n:ℤ) - 1 = M' := by omega
  dsimp only [w,f] at H
  rw [sum_shift M n (fun m:ℤ => (1:ℝ)/m*a m),heq] at H
  simpa only [div_eq_inv_mul, mul_one, Nat.cast_zero, add_zero] using H

lemma model_rectangle {w s Y M M' N:ℤ} {a b:ℤ→ℝ} {α β B:ℝ}
    (hw:0 < w) (hs:0 < s) (hY:0 ≤ Y) (hM:0 < M) (hMM:M ≤ M') (hN:0 < N)
    (hα:0 ≤ α) (hβ:0 ≤ β) (hap:APBound a M M' 1 α β)
    (hb:∀n∈Ico N (2*N), |b n| ≤ B) :
    |∑n∈Ico N (2*N), b n*∑m∈Icc M M', a m*((Y:ℝ)/(w*s*n*m))| ≤ B*(Y:ℝ)/(w*s)*((α*((M'-M:ℤ):ℝ)+β)/M) := by
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hY' : (0:ℝ) ≤ Y := by exact_mod_cast hY
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hB := reciprocal_arm hM hMM hα hβ hap
  let D := (α*((M'-M:ℤ):ℝ)+β)/M
  have hdD : 0 ≤ D := (abs_nonneg _).trans hB
  let C := B*((Y:ℝ)/(w*s*N))*D
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑_n∈Ico N (2*N), C := by
      apply sum_le_sum; intro n hn
      have hnn : (N:ℝ) ≤ n := by exact_mod_cast (mem_Ico.mp hn).1
      have heq : ∑m∈Icc M M', a m*((Y:ℝ)/(w*s*n*m)) = ((Y:ℝ)/(w*s*n))*∑m∈Icc M M', a m/m := by
        rw [mul_sum]; apply sum_congr rfl; intro m _; ring
      have hn' : (0:ℝ)<n := hN'.trans_le hnn
      have hY0 : 0 ≤ (Y:ℝ)/(w*s*n) := by positivity
      have hY1 : 0 ≤ (Y:ℝ)/(w*s*N) := by positivity
      have hY2 : (Y:ℝ)/(w*s*n) ≤ (Y:ℝ)/(w*s*N) := by gcongr
      rw [heq,abs_mul,abs_mul,abs_of_nonneg hY0]
      dsimp only [C]; rw [mul_assoc B]
      apply mul_le_mul (hb n hn) _ (mul_nonneg hY0 (abs_nonneg _)) ((abs_nonneg _).trans (hb n hn))
      exact mul_le_mul hY2 hB (abs_nonneg _) hY1
    _ = _ := by
      rw [sum_const, Int.card_Ico, nsmul_eq_mul]
      have he : ((2*N-N).toNat:ℝ)=(N:ℝ) := by exact_mod_cast (show ((2*N-N).toNat:ℤ)=N by omega)
      dsimp only [C,D]; rw [he]; field_simp

/-- Actual-minus-independent-model CRT discrepancy, at the exact reciprocal
`Y/(ws)` scale aside from the per-class endpoint allowance `β`. -/
lemma signed_rectangle {A c v w s Y M M' N:ℤ} {K:ℕ} {a b:ℤ→ℝ} {α β α₁ β₁ B:ℝ}
    (hv:0 < v) (hw:0 < w) (hs:0 < s) (hY:0 ≤ Y) (hM:0 < M) (hMM:M ≤ M') (hN:0 < N)
    (ht:IsCoprime (v*c-A) (v*w)) (hK: |A|+v*Y ≤ (K:ℤ)*(s*N*M))
    (hα:0 ≤ α) (hβ:0 ≤ β) (hap:APBound a M M' (v*w) α β)
    (hα₁:0 ≤ α₁) (hβ₁:0 ≤ β₁) (hap₁:APBound a M M' 1 α₁ β₁)
    (hb:∀n∈Ico N (2*N), |b n| ≤ B) :
    |∑n∈Ico N (2*N), b n * ∑m∈Icc M M', a m * (((clipped A c v w (s*n*m) Y).card:ℝ)-(Y:ℝ)/(w*s*n*m))| ≤
      B * (2*(α*Y/(w*s))*(1+Real.log K)+2*K*β*N) + B*(Y:ℝ)/(w*s)*((α₁*((M'-M:ℤ):ℝ)+β₁)/M) := by
  simp only [mul_sub,sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add (clipped_rectangle hv hw hs hY hM hN ht hK hα hβ hap hb)
    (model_rectangle hw hs hY hM hMM hN hα₁ hβ₁ hap₁ hb))

end Erdos970.ClipCount31
