import Submission.Diffuse

/-!
# A second moment for separated points on the logarithmic circle

Use the same large-sieve bound for the logarithms of the primes and,
in the opposite direction, for a family of putative exceptional slopes.
The indexing need not be consecutive: missing indices encode wider gaps.
-/

noncomputable section
namespace Erdos972.Spectral.Circle
open Erdos972.Analytic Finset Real
open scoped ComplexConjugate

variable {S : Finset ℕ} {R V θ : ℝ} {N : ℕ} {f v : ℕ → ℝ}

def Gaps (S : Finset ℕ) (f : ℕ → ℝ) (R : ℝ) (N : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j →
    (j:ℝ)-i ≤ R*N*(f j-f i) ∧ (j:ℝ)-i ≤ R*N*(2*π-(f j-f i))

def pointSum (S : Finset ℕ) (f v : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ S, (v i:ℂ) * osc (k * f i)

private lemma cosine_lower {y z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π)
    (hz : 0 ≤ z) (h : z ≤ y) : 2 * (z/π)^2 ≤ 1 - cos y := by
  have hh : z / π ≤ sin (y/2) := by
    refine le_trans ?_ (mul_le_sin (by positivity : 0 ≤ y/2) (by linarith only [hy']))
    rw [show 2 / π * (y/2) = y/π by ring]
    gcongr
  have hu := pow_le_pow_left₀ (by positivity) hh 2
  have he : cos y = 2 * cos (y/2)^2 - 1 := by
    convert cos_two_mul (y/2) using 2
    ring
  linarith only [hu,he,sin_sq_add_cos_sq (y/2)]

private lemma decay (hn : 0 < N) (hr : 0 < R) {m : ℕ} (hm : 0 < m)
    (h : m ≤ R*N*θ) (h' : m ≤ R*N*(2*π-θ)) :
    kernel (2*N) θ ≤ ((R*N)*π)^2 * (1 / (m:ℝ)^2) := by
  have hl := (div_le_iff₀ (show 0 < R*N by positivity)).mpr (show (m:ℝ) ≤ θ * (R*N) by rwa [mul_comm θ])
  have hu := (div_le_iff₀ (show 0 < R*N by positivity)).mpr (show (m:ℝ) ≤ (2*π-θ) * (R*N) by rwa [mul_comm (2*π-θ)])
  have hp : 0 < (m:ℝ) / (R*N) := by positivity
  have h₁ : 2*((m:ℝ)/(R*N)/π)^2 ≤ 1 - cos θ := by
    rcases le_total θ π with ht|ht
    · exact cosine_lower (hp.le.trans hl) ht hp.le hl
    rw [← show cos (2*π-θ) = cos θ by simp [cos_sub]]
    exact cosine_lower (hp.le.trans hu) (by linarith only [ht]) hp.le hu
  have h₂ := mul_le_mul_of_nonneg_right h₁ (nonneg (2*N) θ)
  rw [identity] at h₂
  have h₃ : 2*((m:ℝ)/(R*N)/π)^2 * kernel (2*N) θ ≤ 2 := by
    linarith only [h₂,neg_one_le_cos ((↑(2*N:ℕ):ℝ)*θ)]
  field_simp at h₃ ⊢
  nlinarith only [h₃]

private def zetaTwo : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^2

def constant (R : ℝ) := 12 + 2 * (R*π)^2 * zetaTwo

private lemma annulus (S : Finset ℕ) (a : ℕ → ℕ) (ha : Set.InjOn a S) :
    ∑ i ∈ S, 1 / (a i:ℝ)^2 ≤ zetaTwo := by
  have h := (summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).sum_le_tsum
    (S.image a) (fun _ _ => by positivity)
  rwa [sum_image ha] at h

lemma constant_pos (R : ℝ) : 0 < constant R := by
  have : 0 ≤ zetaTwo := tsum_nonneg fun _ => by positivity
  unfold constant
  positivity

private lemma central (N : ℕ) : kernel (2*N) 0 ≤ 12 * (N:ℝ)^2 := by
  rcases eq_or_ne N 0 with rfl|hn
  · simp [kernel]
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  unfold kernel
  have h₁ (i : ℕ) (_ : i ∈ Icc 1 (2*N)) : 2*hat (2*N) i * cos (i*(0:ℝ)) ≤ (2:ℝ) * ↑(2*N:ℕ) := by
    simp only [mul_zero,cos_zero,mul_one,hat]
    gcongr
    exact Nat.sub_le ..
  have h₂ := sum_le_sum h₁
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc] at h₂
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat] at h₂ ⊢
  nlinarith only [h₂,h₀]

private lemma ker_even (n : ℕ) (x y : ℝ) : kernel n (x-y) = kernel n (y-x) := by
  rw [show x-y = -(y-x) by ring]
  simp only [kernel,mul_neg,cos_neg]

private lemma row (hn : 0 < N) (hr : 0 < R) (hg : Gaps S f R N)
    (i : ℕ) (hi : i ∈ S) :
    (∑ j ∈ S, kernel (2*N) (f i - f j)) ≤ constant R * (N:ℝ)^2 := by
  let L := S.filter (· < i)
  let U := S.filter (i < ·)
  have h : S = insert i (L ∪ U) := by
    ext j
    simp only [L,U,mem_filter,mem_insert,mem_union]
    rcases lt_trichotomy j i with h|rfl|h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [hi]
    · simp [h,h.ne',not_lt.mpr h.le]
  have hn₀ : i ∉ L ∪ U := by simp [L,U]
  have hd : Disjoint L U := by
    simp only [disjoint_left,L,U,mem_filter]
    rintro j ⟨_,hj⟩ ⟨_,hj'⟩
    exact hj.not_ge hj'.le
  have hL : (∑ j ∈ L, kernel (2*N) (f i - f j)) ≤ (R*N*π)^2 * zetaTwo := by
    have ha : Set.InjOn (fun j => i-j) L := by
      intro j hj k hk he
      simp only [L,mem_coe,mem_filter] at hj hk
      dsimp at he
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (annulus L _ ha) (sq_nonneg (R*N*π)))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hji⟩ := mem_filter.mp hj
    have hq := hg j hj i hi hji
    exact decay hn hr (Nat.sub_pos_of_lt hji) (by rw [Nat.cast_sub hji.le]; exact hq.1)
      (by rw [Nat.cast_sub hji.le]; exact hq.2)
  have hU : (∑ j ∈ U, kernel (2*N) (f i - f j)) ≤ (R*N*π)^2 * zetaTwo := by
    have ha : Set.InjOn (fun j => j-i) U := by
      intro j hj k hk he
      simp only [U,mem_coe,mem_filter] at hj hk
      dsimp at he
      omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (annulus U _ ha) (sq_nonneg (R*N*π)))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    have hq := hg i hi j hj hij
    rw [ker_even]
    exact decay hn hr (Nat.sub_pos_of_lt hij) (by rw [Nat.cast_sub hij.le]; exact hq.1)
      (by rw [Nat.cast_sub hij.le]; exact hq.2)
  rw [h,sum_insert hn₀,sub_self,sum_union hd]
  unfold constant
  linarith only [central N,hL,hU]

private lemma expand (S : Finset ℕ) (f v : ℕ → ℝ) (k : ℕ) :
    ‖pointSum S f v k‖^2 = ∑ i ∈ S, v i * ∑ j ∈ S, v j * cos (k*(f i - f j)) := by
  have h : ‖pointSum S f v k‖^2 = (pointSum S f v k * conj (pointSum S f v k)).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [h]
  simp only [pointSum,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show ∀ a b c d : ℂ, a*b*(c*d) = a*(c*(b*d)) by intros; ring,
    ← VDC.osc_sub,← mul_sub,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    osc,Complex.exp_ofReal_mul_I_re]

lemma grid_bound (hn : 0 < N) (hr : 0 < R) (hg : Gaps S f R N)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hV : ∀ i ∈ S, v i ≤ V) (hv₀ : 0 ≤ V) :
    ∑ k ∈ Icc 1 N, ‖pointSum S f v k‖^2 ≤ (constant R * N * V) * ∑ i ∈ S, v i := by
  have he : (∑ i ∈ S, v i * ∑ j ∈ S, v j * kernel (2*N) (f i - f j)) =
      (↑(2*N:ℕ):ℝ) * (∑ i ∈ S, v i)^2 +
        ∑ k ∈ Icc 1 (2*N), 2 * hat (2*N) k * ‖pointSum S f v k‖^2 := by
    have h₁ : (∑ k ∈ Icc 1 (2*N), 2 * hat (2*N) k * ‖pointSum S f v k‖^2) =
        ∑ i ∈ S, v i * ∑ j ∈ S, v j * ∑ k ∈ Icc 1 (2*N),
          2 * hat (2*N) k * cos (k*(f i-f j)) := by
      simp_rw [expand,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    rw [h₁]
    simp only [kernel,mul_add,sum_add_distrib]
    rw [sq,← sum_mul,← sum_mul]
    ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  refine le_trans ?_ (b := ∑ i ∈ S, v i * ∑ j ∈ S, v j * kernel (2*N) (f i - f j)) ?_
  · rw [he,mul_sum]
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (show N ≤ 2*N by omega))
        (fun k _ _ => mul_nonneg (by unfold hat; positivity) (sq_nonneg ‖pointSum S f v k‖))))
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold hat
    have hk' := mem_Icc.mp hk
    exact_mod_cast (by omega : N ≤ 2*(2*N-k))
  · rw [← mul_assoc,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_comm _ (v i),show (N:ℝ)*(constant R*N*V) = V*(constant R*N^2) by ring]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left (row hn hr hg i hi) hv₀)) (hv i hi)
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hV j hj) (nonneg ..)

end Erdos972.Spectral.Circle
