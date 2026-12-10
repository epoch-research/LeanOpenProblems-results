import Submission.E773.LagCap6
import Submission.E773.Laws

/-! # The second free slot of the anchored physical form

Mirror the summation parameter `(x,y)` to `(x,-y)`.  This exchanges the two
free functions **without** reflecting them.  The bounded functions exchange
places and both reflect.  The plane in `signedLag6` is already cut out of a
symmetric box; the strict lag cutoff needs only the diameter of one support.
A reflected real function has the *same* ambiguity magnitudes, not merely the
same total energy.  Thus after taking the Fourier triangle inequality one can
use the original positive-interval functions, without changing either grid.
-/

namespace E773
namespace Reflect19
noncomputable section
open Finset IntegerBox773
open scoped BigOperators ComplexConjugate

/-- Time reversal. -/
def rev (f : RF) : RF := fun n => f (-n)

/-- The positive or negative copy of `[1,N]`. -/
def win (N : ℕ) (negative : Bool) : Finset ℤ :=
  if negative then Icc (-(N:ℤ)) (-1) else pos N

@[simp] theorem rev_rev (f : RF) : rev (rev f) = f := by ext n; simp [rev]

@[simp] theorem neg_mem_box {N : ℕ} {n : ℤ} : -n ∈ box N ↔ n ∈ box N := by
  simp only [box, mem_Icc]; omega

theorem neg_mem_win {N : ℕ} (s : Bool) (n : ℤ) : -n ∈ win N (!s) ↔ n ∈ win N s := by
  cases s <;> simp [win, pos] <;> omega

theorem supp_rev {N : ℕ} {s : Bool} {f : RF} (hf : supp (win N s) f) :
    supp (win N (!s)) (rev f) := by
  intro n hn
  apply hf
  intro h
  exact hn (by simpa only [neg_neg] using (neg_mem_win s (-n)).mpr h)

theorem supp_box {N : ℕ} {s : Bool} {f : RF} (hf : supp (win N s) f) : supp (box N) f := by
  intro n hn
  apply hf; contrapose! hn
  cases s <;> simp [win, pos, box] at * <;> omega

theorem short_lag {N : ℕ} {s : Bool} {m n : ℤ} (hm : m ∈ win N s) (hn : n ∈ win N s) :
    |m-n| < (N:ℤ) := by
  rw [abs_lt]
  cases s <;> simp [win, pos] at * <;> omega

/-- The exact signs of all four coordinates under the involution. -/
theorem coords_yneg (a : Ang) (x y : ℤ) :
    L₁ a (x,-y) = L₂ a (x,y) ∧ L₂ a (x,-y) = L₁ a (x,y) ∧
    L₃ a (x,-y) = -L₄ a (x,y) ∧ L₄ a (x,-y) = -L₃ a (x,y) := by
  simp [L₁, L₂, L₃, L₄, sub_eq_add_neg, mul_neg, add_comm]

/-- Pointwise in the angle, for any inputs, with no support or sign assumptions. -/
theorem form_swap (N : ℕ) (a : Ang) (f₁ f₂ f₃ f₄ : RF) :
    form N a f₁ f₂ f₃ f₄ = form N a f₂ f₁ (rev f₄) (rev f₃) := by
  unfold form
  congr 1
  apply sum_congr rfl; intro x _
  apply sum_nbij' (fun y : ℤ => -y) (fun y : ℤ => -y)
    (fun _ h => neg_mem_box.mpr h) (fun _ h => neg_mem_box.mpr h)
    (fun y _ => neg_neg y) (fun y _ => neg_neg y)
  intro y _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coords_yneg a x y
  simp only [h₁,h₂,h₃,h₄,rev,neg_neg]; ac_rfl

theorem l2sq_rev (N : ℕ) (f : RF) : l2sq N (rev f) = l2sq N f := by
  unfold l2sq mean
  congr 1
  exact sum_nbij' (fun n : ℤ => -n) (fun n : ℤ => -n)
    (fun _ h => neg_mem_box.mpr h) (fun _ h => neg_mem_box.mpr h)
    (fun n _ => neg_neg n) (fun n _ => neg_neg n) (fun _ _ => rfl)

private lemma e_add (x y : T) : e (x+y) = e x * e y := by
  change (AddCircle.toCircle (x+y) : ℂ) = _
  rw [AddCircle.toCircle_add, Circle.coe_mul]; rfl

private lemma e_conj (x : T) : conj (e x) = e (-x) := by
  change conj (AddCircle.toCircle x : ℂ) = (AddCircle.toCircle (-x) : ℂ)
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- Before the norm, the phase and conjugation contributed by reflection. -/
theorem W_rev {N : ℕ} {f : RF} (hf : supp (box N) f) (h : ℤ) (t : T) :
    W N (rev f) h t = e (h • t) * conj (W N f h t) := by
  let j (n : ℤ) := -(n+h)
  have hj : Function.Involutive j := by intro n; dsimp [j]; omega
  let A (n : ℤ) := (↑(f (n+h)*f n) : ℂ) * e ((-n) • t)
  have hj_add (n : ℤ) : j n + h = -n := by dsimp [j]; omega
  have ph (n : ℤ) : e ((-n) • t) = e (h • t) * conj (e ((-(j n)) • t)) := by
    rw [e_conj, ← e_add]; congr 1; dsimp [j]; module
  change (∑ n ∈ box N, (↑(rev f (n+h) * rev f n) : ℂ) * e ((-n) • t)) / (N:ℂ) =
    e (h • t) * conj ((∑ n ∈ box N, A n) / (N:ℂ))
  rw [map_div₀, map_natCast, ← mul_div_assoc, map_sum, mul_sum]
  congr 1
  apply sum_bij_ne_zero (fun n _ _ => j n)
  · intro n _ hn
    by_contra hjn
    have hz : rev f (n+h) = 0 := hf _ hjn
    simp [hz] at hn
  · intro n _ _ m _ _ e; exact hj.injective e
  · intro n _ hn
    have hmem : j n ∈ box N := by
      apply neg_mem_box.mpr
      by_contra hx; simp [A,hf _ hx] at hn
    refine ⟨j n,hmem,?_,hj n⟩
    have hn0 : f n ≠ 0 := by intro hx; simp [A,hx] at hn
    have hn1 : f (n+h) ≠ 0 := by intro hx; simp [A,hx] at hn
    have eu : e ((n+h) • t) ≠ 0 := Circle.coe_ne_zero _
    simp only [rev, hj_add, neg_neg, show -(j n) = n+h by simp [j]]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hn0 hn1)) eu
  · intro n _ _
    simp only [A, map_mul, Complex.conj_ofReal, hj_add, rev]
    rw [ph n]; push_cast; dsimp only [j]; ring

/-- The Fourier-triangle input is literally identical at every `(h,t)`.
No reindexing of angle, lag, frequency, alias branch, or common phase is needed. -/
theorem norm_W_rev {N : ℕ} {f : RF} (hf : supp (box N) f) (h : ℤ) (t : T) :
    ‖W N (rev f) h t‖ = ‖W N f h t‖ := by
  rw [W_rev hf, norm_mul, show ‖e (h • t)‖ = 1 from Circle.norm_coe _, one_mul, Complex.norm_conj]

/-- Same lag set and normalization as `anchorCS6`. -/
abbrev lags (N : ℕ) (a : Ang) : Finset ℤ :=
  (box (2*N)).filter (fun k => |D a*k| < (N:ℤ))

/-- All gates in the physical reindex are symmetric boxes; only the **diameter**
of the support of the slot at lag `D*k` is needed to cut down the outer sum. -/
theorem anchorCS_of_diameter {N : ℕ} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (box N) f₁) (hf₂ : supp (box N) f₂)
    (hf₃ : supp (box N) f₃) (hf₄ : supp (box N) f₄)
    (hd : ∀ m n, f₃ m ≠ 0 → f₃ n ≠ 0 → |m-n| < (N:ℤ)) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * (((D a:ℝ)/(N:ℝ)) *
      ∑ k ∈ lags N a, signedLag6 N a k f₃ f₄ f₁) := by
  have g := normalizedPhysicalCS N hN a.1 a.2 (ha.1.trans ha.2) ha.1 hc
    f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄
  have cut : (∑ k ∈ lags N a, signedLag6 N a k f₃ f₄ f₁) =
      ∑ k ∈ box (2*N), signedLag6 N a k f₃ f₄ f₁ := by
    apply sum_subset (filter_subset _ _); intro k hk hbad
    apply mul_eq_zero_of_right; apply sum_eq_zero; intro u _
    by_cases h0 : f₃ u.1 = 0
    · simp [dlt,h0]
    · have h1 : f₃ (u.1+D a*k) = 0 := by
        by_contra hn
        exact hbad (mem_filter.mpr ⟨hk,by simpa using hd _ _ hn h0⟩)
      simp [dlt,h1]
  rw [cut]
  simpa only [form, l2sq, mean, params, sum_product, signedLag6, L₁,L₂,L₃,L₄,
    anch,D,U,V,roots,box,Tr] using g

theorem anchorCS {N : ℕ} {s : Bool} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (box N) f₁) (hf₂ : supp (box N) f₂)
    (hf₃ : supp (win N s) f₃) (hf₄ : supp (box N) f₄) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * (((D a:ℝ)/(N:ℝ)) *
      ∑ k ∈ lags N a, signedLag6 N a k f₃ f₄ f₁) :=
  anchorCS_of_diameter hN a ha hc f₁ f₂ f₃ f₄ hf₁ hf₂ (supp_box hf₃) hf₄
    (fun m n hm hn => short_lag (by_contra fun h => hm (hf₃ m h)) (by_contra fun h => hn (hf₃ n h)))

/-- Put either half-interval function on `[1,N]` for use in existing analytic estimates. -/
def onPos (s : Bool) (f : RF) : RF := if s then rev f else f

theorem supp_onPos {N : ℕ} {s : Bool} {f : RF} (hf : supp (win N s) f) :
    supp (pos N) (onPos s f) := by
  cases s with
  | false => exact hf
  | true => exact supp_rev hf

theorem bounded_onPos (s : Bool) {f : RF} (hf : ∀ n, |f n| ≤ 1) :
    ∀ n, |onPos s f n| ≤ 1 := by
  cases s with
  | false => exact hf
  | true => exact fun n => hf (-n)

theorem norm_W_onPos {N : ℕ} {s : Bool} {f : RF} (hf : supp (win N s) f) (h : ℤ) (t : T) :
    ‖W N (onPos s f) h t‖ = ‖W N f h t‖ := by
  cases s with
  | false => rfl
  | true => exact norm_W_rev (supp_box hf) h t

private theorem neg_in_plane {N : ℕ} {d e : ℤ} {t : Tr} (ht : t ∈ planeSet N d e) :
    -t ∈ planeSet N d e := by
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  obtain ⟨hx,h⟩ := mem_product.mp ht
  obtain ⟨hy,hz⟩ := mem_product.mp h
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨neg_mem_box.mpr hx,mem_product.mpr ⟨neg_mem_box.mpr hy,neg_mem_box.mpr hz⟩⟩,?_⟩
  simp only [Prod.fst_neg, Prod.snd_neg, mul_neg]; linarith

/-- Simultaneously time-reversing all three functions in the plane changes only the lag sign. -/
theorem signedLag_rev (N : ℕ) (a : Ang) (k : ℤ) (f₃ f₄ f₁ : RF) :
    signedLag6 N a k (rev f₃) (rev f₄) (rev f₁) = signedLag6 N a (-k) f₃ f₄ f₁ := by
  unfold signedLag6; congr 1
  apply sum_nbij' (fun t : Tr => -t) (fun t : Tr => -t)
    (fun _ h => neg_in_plane h) (fun _ h => neg_in_plane h)
    (fun t _ => neg_neg t) (fun t _ => neg_neg t)
  intro t _; simp [rev,dlt,add_comm]

/-- Same sharp zero-lag bound as `signedLagZero6`, including when its counting
coordinate is supported on the *negative* interval. No condition on the free input. -/
theorem signedLagZero {N : ℕ} {s : Bool} (hN : 0<N) (a : Ang) (hD : 0<D a)
    (hc : IsCoprime (U a) (V a)) (f₃ f₄ f₁ : RF) (hf₄ : supp (win N s) f₄)
    (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1) :
    signedLag6 N a 0 f₃ f₄ f₁ ≤ (1+(D a:ℝ)/N)*l2sq N f₁ := by
  cases s with
  | false => exact signedLagZero6 hN a hD hc f₃ f₄ f₁ hf₄ hb₃ hb₄
  | true =>
    simpa only [signedLag_rev,neg_zero,l2sq_rev] using
      signedLagZero6 hN a hD hc (rev f₃) (rev f₄) (rev f₁) (supp_rev hf₄)
        (fun n => hb₃ (-n)) (fun n => hb₄ (-n))

private lemma abs_corr_le {ι : Type*} (S : Finset ι) (j : ι → ι) (R : ι → ℝ)
    (hinj : Set.InjOn j S) (hz : ∀ u ∈ S, j u ∉ S → R (j u) = 0) :
    |∑ u ∈ S, R u * R (j u)| ≤ ∑ u ∈ S, (R u)^2 := by
  classical
  have hshift : ∑ u ∈ S, (R (j u))^2 ≤ ∑ u ∈ S, (R u)^2 := calc
    _ = ∑ v ∈ S.image j, (R v)^2 := (sum_image hinj).symm
    _ ≤ ∑ v ∈ S.image j ∪ S, (R v)^2 := sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; positivity)
    _ = _ := by
      symm; apply sum_subset subset_union_right; intro v hv hn
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ((mem_union.mp hv).resolve_right hn)
      simp [hz _ hu hn]
  have two (u : ι) : 2*|R u * R (j u)| ≤ (R u)^2 + (R (j u))^2 := by
    simpa only [abs_mul,← mul_assoc,sq_abs] using two_mul_le_add_sq |R u| |R (j u)|
  have htwo := sum_le_sum (s := S) (fun u _ => two u)
  rw [← mul_sum, sum_add_distrib] at htwo
  exact (abs_sum_le_sum_abs ..).trans (by linarith)

/-- Uniform signed-lag cap with *symmetric box* supports. In particular the
optional signed-lag pruning also works on the second branch before Fourier. -/
theorem abs_signedLag_le_zero {N : ℕ} (a : Ang) (k : ℤ) (f₃ f₄ f₁ : RF)
    (hf₃ : supp (box N) f₃) (hf₄ : supp (box N) f₄) (hf₁ : supp (box N) f₁) :
    |signedLag6 N a k f₃ f₄ f₁| ≤ signedLag6 N a 0 f₃ f₄ f₁ := by
  let R (u : Tr) := f₃ u.1 * f₄ u.2.1 * f₁ u.2.2
  let S := planeSet N a.1 a.2
  let j := sft a.1 a.2 k
  have hi : Set.InjOn j S := by
    intro t _ u _ hj
    simp only [j,sft,Prod.mk.injEq,add_left_inj] at hj
    exact Prod.ext hj.1 (Prod.ext hj.2.1 hj.2.2)
  have hz (u : Tr) (hu : u ∈ S) (h : j u ∉ S) : R (j u) = 0 := by
    have hp : planeOK a.1 a.2 (j u) := by
      simp only [planeOK,j,sft]; linear_combination (mem_filter.mp hu).2
    by_contra hn
    have nn := mul_ne_zero_iff.mp hn
    have mm := mul_ne_zero_iff.mp nn.1
    exact h (mem_filter.mpr ⟨mem_product.mpr ⟨by_contra (fun g => mm.1 (hf₃ _ g)),
      mem_product.mpr ⟨by_contra (fun g => mm.2 (hf₄ _ g)),by_contra (fun g => nn.2 (hf₁ _ g))⟩⟩,hp⟩)
  have mass (l : ℤ) : signedLag6 N a l f₃ f₄ f₁ = ((D a:ℝ)/(N:ℝ)^2) *
      ∑ u ∈ S, R u * R (sft a.1 a.2 l u) := by
    unfold signedLag6; congr 1; apply sum_congr rfl; intro u _
    simp only [R,sft,dlt,D,U,V]; ring
  rw [mass k, mass 0, abs_mul, abs_of_nonneg (show 0 ≤ (D a:ℝ)/(N:ℝ)^2 by simp [D]; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by simp [D]; positivity)
  simpa only [j,sft,mul_zero,add_zero,Prod.eta,pow_two] using abs_corr_le S j R hi hz

/-- Remove `k=0` *before* the Fourier triangle, with no bound on either free sup.
The signs of the two bounded support intervals can be chosen independently. -/
theorem anchorNonzero {N : ℕ} {s₃ s₄ : Bool} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (box N) f₁) (hf₂ : supp (box N) f₂)
    (hf₃ : supp (win N s₃) f₃) (hf₄ : supp (win N s₄) f₄)
    (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * (((D a:ℝ)/N) *
      ((∑ k ∈ (lags N a).erase 0, signedLag6 N a k f₃ f₄ f₁) + (1+(D a:ℝ)/N)*l2sq N f₁)) := by
  have hbase := anchorCS hN a ha hc f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ (supp_box hf₄)
  have hd := ha.1.trans ha.2
  have hD : 0 < D a := by dsimp [D]; positivity
  have hmem : (0:ℤ) ∈ lags N a := mem_filter.mpr ⟨mem_Icc.mpr ⟨by push_cast; omega,by positivity⟩,by simpa using hN⟩
  refine hbase.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by dsimp [l2sq, mean]; positivity))
  rw [← sum_erase_add _ _ hmem]
  exact add_le_add_right (signedLagZero hN a hD hc f₃ f₄ f₁ hf₄ hb₃ hb₄) _

/-- Direct nonzero-lag estimate for the **unreflected** second test function. -/
theorem anchorF2_nonzero {N : ℕ} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (pos N) f₃) (hf₄ : supp (pos N) f₄)
    (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₁ * (((D a:ℝ)/N) *
      ((∑ k ∈ (lags N a).erase 0, signedLag6 N a k (rev f₄) (rev f₃) f₂) +
        (1+(D a:ℝ)/N)*l2sq N f₂)) := by
  rw [form_swap]
  exact anchorNonzero hN a ha hc f₂ f₁ (rev f₄) (rev f₃) (supp_box (s := false) hf₂)
    (supp_box (s := false) hf₁) (supp_rev (s := false) hf₄) (supp_rev (s := false) hf₃)
    (fun n => hb₄ (-n)) (fun n => hb₃ (-n))

/-- The same angular trim constant with positive free slots and a common
spectator side. For the negative side it is just the original positive theorem. -/
theorem formSqUniform {N : ℕ} {s : Bool} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (win N s) f₃) (hf₄ : supp (win N s) f₄)
    (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * ((2+(D a:ℝ)/N)*((1+(D a:ℝ)/N)*l2sq N f₁)) := by
  cases s with
  | false => exact formSqUniform6 hN a ha hc f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hb₃ hb₄
  | true =>
    rw [form_swap]; simpa only [mul_comm,mul_left_comm,mul_assoc] using
      formSqUniform6 hN a ha hc f₂ f₁ (rev f₄) (rev f₃) hf₂ hf₁ (supp_rev hf₄) (supp_rev hf₃)
        (fun n => hb₄ (-n)) (fun n => hb₃ (-n))

/-- The part of a spectator consumed by the analytic estimates after the
first triangle inequality. Both arguments of `mag` retain their original signs. -/
def mag (N : ℕ) (f : RF) : ℤ → T → ℝ := fun h t => ‖W N f h t‖

/-- Any estimate or inverse theorem depending only on the two pointwise
ambiguity magnitudes of bounded spectators can be proved just on `pos N`.
All other data (the free functions, ensemble, grids, cutoffs, etc.) can be
fixed in `P`. No norm inequalities or modifications of parameters are needed. -/
theorem positive_spectator_transfer {N : ℕ} (P : (ℤ → T → ℝ) → (ℤ → T → ℝ) → Prop)
    (hP : ∀ z w : RF, supp (pos N) z → supp (pos N) w →
      (∀ n, |z n| ≤ 1) → (∀ n, |w n| ≤ 1) → P (mag N z) (mag N w))
    {s₃ s₄ : Bool} {f₃ f₄ : RF} (hf₃ : supp (win N s₃) f₃) (hf₄ : supp (win N s₄) f₄)
    (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1) : P (mag N f₃) (mag N f₄) := by
  have hm {s : Bool} {f : RF} (h : supp (win N s) f) : mag N (onPos s f) = mag N f :=
    funext fun k => funext fun t => norm_W_onPos h k t
  rw [← hm hf₃, ← hm hf₄]
  exact hP _ _ (supp_onPos hf₃) (supp_onPos hf₄) (bounded_onPos s₃ hb₃) (bounded_onPos s₄ hb₄)

/-- Unnormalized counting-measure sum at the very first common Fourier grid.
The frequency maps allow all sign conventions, including `(+,-,-)`. -/
def gridProduct {ι : Type*} (N : ℕ) (a : Ang) (k : ℤ) (I : Finset ι)
    (ξD ξU ξV : ι → T) (zD zU zV : RF) : ℂ :=
  ∑ j ∈ I, W N zD (D a*k) (ξD j) * W N zU (U a*k) (ξU j) * W N zV (V a*k) (ξV j)

/-- Unsigned product on exactly the same grid as `gridProduct`. -/
def gridMass {ι : Type*} (N : ℕ) (a : Ang) (k : ℤ) (I : Finset ι)
    (ξD ξU ξV : ι → T) (zD zU zV : RF) : ℝ :=
  ∑ j ∈ I, ‖W N zD (D a*k) (ξD j)‖ * ‖W N zU (U a*k) (ξU j)‖ * ‖W N zV (V a*k) (ξV j)‖

/-- This is the interface to ordinary finite plane orthogonality; it does not
assert a new CRT decomposition or impose any positive-support requirement. -/
theorem signedLag_le_gridMass_of_eq {ι : Type*} {N : ℕ} {a : Ang} {k : ℤ} {I : Finset ι}
    {ξD ξU ξV : ι → T} {zD zU zV : RF} {C : ℝ} (hC : 0 ≤ C)
    (heq : (signedLag6 N a k zD zU zV : ℂ) = (C:ℂ) * gridProduct N a k I ξD ξU ξV zD zU zV) :
    signedLag6 N a k zD zU zV ≤ C * gridMass N a k I ξD ξU ξV zD zU zV := by
  have hb : ‖gridProduct N a k I ξD ξU ξV zD zU zV‖ ≤ gridMass N a k I ξD ξU ξV zD zU zV := by
    unfold gridProduct gridMass
    exact (norm_sum_le ..).trans_eq (sum_congr rfl fun j _ => by simp only [norm_mul])
  calc
    _ ≤ |signedLag6 N a k zD zU zV| := le_abs_self _
    _ = ‖(signedLag6 N a k zD zU zV : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ = C * ‖gridProduct N a k I ξD ξU ξV zD zU zV‖ := by rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hC

/-- Direct F₂ handoff after removing the zero lag: only the *upstream* plane
triangle uses reversed spectators. All three functions in the resulting
nonzero absolute Fourier sum are the original positive-support inputs; in
particular the only free test left in it is `f₂` (unreflected). -/
theorem anchorF2_grid {ι : Type*} {N : ℕ} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (pos N) f₃) (hf₄ : supp (pos N) f₄)
    (hb₃ : ∀ n, |f₃ n| ≤ 1) (hb₄ : ∀ n, |f₄ n| ≤ 1)
    (I : Finset ι) (ξD ξU ξV : ι → T) (C : ℝ)
    (htri : ∀ k ∈ (lags N a).erase 0, signedLag6 N a k (rev f₄) (rev f₃) f₂ ≤
      C * gridMass N a k I ξD ξU ξV (rev f₄) (rev f₃) f₂) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₁ * (((D a:ℝ)/N) *
      ((∑ k ∈ (lags N a).erase 0, C * gridMass N a k I ξD ξU ξV f₄ f₃ f₂) +
        (1+(D a:ℝ)/N)*l2sq N f₂)) := by
  have hd := ha.1.trans ha.2
  have hD : 0 < D a := by dsimp [D]; positivity
  refine (anchorF2_nonzero hN a ha hc f₁ f₂ f₃ f₄ hf₁ hf₂ hf₃ hf₄ hb₃ hb₄).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by dsimp [l2sq,mean]; positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left; apply sum_le_sum; intro k hk
  simpa only [gridMass,norm_W_rev (supp_box (s := false) hf₃),norm_W_rev (supp_box (s := false) hf₄)]
    using htri k hk

end
end Reflect19

/-- A first-slot-only target for the analytic argument. Both free slots stay on
`pos N`. The two bounded spectators live together on `pos N` (`s=false`) or on
its negative (`s=true`); mixed sides and an enlarged lag range are not needed. -/
def FirstSlotHybrid : Prop := ∃ E : ℕ, ∀ (l K : ℕ) (B : PrimeBand l),
  Budget l K → B.enough K → K^E ≤ l →
  ∀ (s : Bool) (f₁ f₂ f₃ f₄ : RF),
  supp (pos (bigN l)) f₁ → supp (pos (bigN l)) f₂ →
  supp (Reflect19.win (bigN l) s) f₃ → supp (Reflect19.win (bigN l) s) f₄ →
  l2sq (bigN l) f₁ ≤ 1 → l2sq (bigN l) f₂ ≤ 1 →
  (∀ n, |f₃ n| ≤ 1) → (∀ n, |f₄ n| ≤ 1) →
  biasLE (bigN l) f₁ (((K^E:ℕ):ℝ)⁻¹) →
  avg B.angles (fun a => |form (bigN l) a f₁ f₂ f₃ f₄|) ≤ (K:ℝ)⁻¹

/-- No loss of exponent or constants in recovering the disjunctive `HybridLaw`. -/
theorem hybridLaw_of_firstSlotHybrid : FirstSlotHybrid → HybridLaw := by
  rintro ⟨E,hE⟩
  refine ⟨E,?_⟩
  intro l K B hK hB hl f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ l₁ l₂ b₃ b₄ hb
  rcases hb with hb | hb
  · exact hE l K B hK hB hl false _ _ _ _ h₁ h₂ h₃ h₄ l₁ l₂ b₃ b₄ hb
  · have h := hE l K B hK hB hl true f₂ f₁ (Reflect19.rev f₄) (Reflect19.rev f₃)
      h₂ h₁ (Reflect19.supp_rev (s := false) h₄) (Reflect19.supp_rev (s := false) h₃)
      l₂ l₁ (fun n => b₄ (-n)) (fun n => b₃ (-n)) hb
    simpa only [← Reflect19.form_swap] using h

/-- Equivalence, not just a strengthening of the desired hybrid statement. -/
theorem firstSlotHybrid_iff_hybridLaw : FirstSlotHybrid ↔ HybridLaw := by
  refine ⟨hybridLaw_of_firstSlotHybrid,?_⟩
  rintro ⟨E,hE⟩; refine ⟨E,?_⟩
  intro l K B hK hB hl s f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ l₁ l₂ b₃ b₄ hb
  cases s with
  | false => exact hE l K B hK hB hl _ _ _ _ h₁ h₂ h₃ h₄ l₁ l₂ b₃ b₄ (Or.inl hb)
  | true =>
    have h := hE l K B hK hB hl f₂ f₁ (Reflect19.rev f₄) (Reflect19.rev f₃) h₂ h₁
      (Reflect19.supp_rev h₄) (Reflect19.supp_rev h₃) l₂ l₁ (fun n => b₄ (-n)) (fun n => b₃ (-n)) (Or.inr hb)
    simpa only [← Reflect19.form_swap] using h

end E773
