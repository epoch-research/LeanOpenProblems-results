import FormalConjecturesUtil
import Submission.Proof.LinkD20

/-! A single-coordinate discretization for bounding bilinear sums with a moving product
window and a joint reciprocal-product archimedean twist. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Complex
namespace Erdos970.ProductBox4
noncomputable section

/-- The angular coefficient includes the `2π` factor if characters `exp(2πix)` are used. -/
def phase (t : ℝ) (m n : ℕ) : ℂ := Complex.exp (Complex.I * (t/(m*n):ℝ))

lemma phase_norm (t : ℝ) (m n : ℕ) : ‖phase t m n‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private lemma norm_sub_exp (r s : ℝ) :
    ‖Complex.exp (Complex.I*r)-Complex.exp (Complex.I*s)‖ ≤ |r-s| := by
  have e : Complex.exp (Complex.I*r)-Complex.exp (Complex.I*s) =
      (Complex.exp (Complex.I*(r-s:ℝ))-1)*Complex.exp (Complex.I*s) := by
    rw [sub_mul, ← Complex.exp_add, one_mul, Complex.ofReal_sub]; congr 2; ring
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma phase_diff {t F : ℝ} {M N b m n K : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hMb : M ≤ b) (hbm : b ≤ m) (hK : m ≤ b+K)
    (hn : N ≤ n) (hF : 0 ≤ F) (ht : |t| ≤ F*M*N) :
    ‖phase t m n-phase t b n‖ ≤ F*K/M := by
  have Mpos : (0:ℝ) < M := by exact_mod_cast hM
  have Npos : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : (M:ℝ) ≤ b := by exact_mod_cast hMb
  have h2 : (b:ℝ) ≤ m := by exact_mod_cast hbm
  have h3 : (m:ℝ) ≤ b+K := by exact_mod_cast hK
  have h4 : (N:ℝ) ≤ n := by exact_mod_cast hn
  have bpos := Mpos.trans_le h1; have mpos := bpos.trans_le h2; have npos := Npos.trans_le h4
  apply (norm_sub_exp _ _).trans
  rw [show t/((m:ℝ)*n)-t/((b:ℝ)*n) = -(t*(m-b)/(m*b*n)) by field_simp; ring,
    abs_neg, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr h2), abs_of_pos (show 0<(m:ℝ)*b*n by positivity)]
  calc _ ≤ (F*M*N*K)/((M:ℝ)*M*N) := by
             apply div_le_div₀ _ _ (by positivity) _
             · positivity
             · exact mul_le_mul ht (by linarith) (sub_nonneg.mpr h2) (by positivity)
             · exact mul_le_mul (mul_le_mul (h1.trans h2) h1 (by positivity) (by positivity)) h4 (by positivity) (by positivity)
       _ = _ := by field_simp

/-- If moving one side of width `K` across a single product threshold, only one interval of
columns of this length can change side. No distribution assumption on the columns. -/
lemma crossing_count {M N b m K w : ℕ} (hM : 0 < M) (hMb : M ≤ b) (_hbm : b ≤ m)
    (hK : m ≤ b+K) (T : Finset ℕ) (hT : ∀ n ∈ T, n < 2*N) :
    (T.filter fun n ↦ b*n < w ∧ w ≤ m*n).card ≤ 2*N*K/M+1 := by
  classical
  let V := T.filter fun n ↦ b*n < w ∧ w ≤ m*n
  change V.card ≤ _
  by_cases hv : V.Nonempty
  · let z := V.min' hv
    have hz : z∈V := V.min'_mem hv
    obtain ⟨htz,_hbz,hmz⟩ := mem_filter.mp hz
    have sub : V ⊆ Icc z (z+2*N*K/M) := by
      intro n hn
      have hzn : z ≤ n := min'_le _ _ hn
      obtain ⟨_htn,hbn,_hmn⟩ := mem_filter.mp hn
      have H : b*n ≤ b*z+2*N*K := calc
        _ ≤ m*z := (hbn.le.trans hmz)
        _ ≤ (b+K)*z := Nat.mul_le_mul_right _ hK
        _ = b*z + z*K := by ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hT _ htz).le) _
      have hs : n-z ≤ 2*N*K/M := by
        apply (Nat.le_div_iff_mul_le hM).mpr
        calc (n-z)*M ≤ (n-z)*b := Nat.mul_le_mul_left _ hMb
             _ = b*n-b*z := by rw [mul_comm, Nat.mul_sub]
             _ ≤ _ := by omega
      exact mem_Icc.mpr ⟨hzn, by omega⟩
    exact (card_le_card sub).trans (by simp; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hv]

private def window (l r m n : ℕ) : Prop := l ≤ m*n ∧ m*n < r
private instance (l r m n : ℕ) : Decidable (window l r m n) := by unfold window; infer_instance

private def obs (l r : ℕ) (t : ℝ) (A : ℕ → ℕ → ℂ) (m b n : ℕ) : ℂ :=
  if window l r b n then A m n * phase t b n else 0

private lemma row_error {t F W : ℝ} {M N K b m l r : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hMb : M ≤ b) (hbm : b ≤ m) (hK : m ≤ b+K)
    (hF : 0 ≤ F) (ht : |t| ≤ F*M*N) (hW : 0 ≤ W) (T : Finset ℕ)
    (hT : ∀ n ∈ T, N ≤ n ∧ n < 2*N) (A : ℕ → ℕ → ℂ) (hA : ∀ n ∈ T, ‖A m n‖ ≤ W) :
    ‖(∑ n ∈ T, obs l r t A m m n) - ∑ n ∈ T, obs l r t A m b n‖ ≤
      W*(T.card*(F*K/M)+2*(↑(2*N*K/M:ℕ)+1)) := by
  classical
  let c (w n : ℕ) : ℝ := if b*n < w ∧ w ≤ m*n then 1 else 0
  have cn (w n) : 0 ≤ c w n := by simp [c]; positivity
  have sc (w) : ∑ n ∈ T, c w n ≤ (↑(2*N*K/M:ℕ)+1:ℝ) := by
    simp only [c, sum_boole]
    exact_mod_cast crossing_count (w:=w) hM hMb hbm hK T (fun n hn ↦ (hT _ hn).2)
  have hf : (0:ℝ) ≤ F*K/M := by positivity
  have pt (n) (hn : n∈T) :
      ‖obs l r t A m m n-obs l r t A m b n‖ ≤ W*(F*K/M + c l n + c r n) := by
    have hs := Nat.mul_le_mul_right n hbm
    by_cases hp : window l r m n <;> by_cases hg : window l r b n
    · simp only [obs, if_pos hp, if_pos hg, ← mul_sub, norm_mul]
      apply mul_le_mul (hA _ hn) _ (norm_nonneg _) hW
      exact (phase_diff hM hN hMb hbm hK (hT _ hn).1 hF ht).trans (by linarith [cn l n, cn r n])
    · have hc : c l n=1 := by unfold c window at *; simp_all [show b*n < l by omega]
      simp only [obs, if_pos hp, if_neg hg, sub_zero, norm_mul, phase_norm, mul_one, hc]
      exact (hA _ hn).trans (by nlinarith [mul_nonneg hW hf, mul_nonneg hW (cn r n)])
    · have hc : c r n=1 := by unfold c window at *; simp_all [show r ≤ m*n by omega]
      simp only [obs, if_neg hp, if_pos hg, zero_sub, norm_neg, norm_mul, phase_norm, mul_one,hc]
      exact (hA _ hn).trans (by nlinarith [mul_nonneg hW hf, mul_nonneg hW (cn l n)])
    · simp only [obs, if_neg hp, if_neg hg, sub_zero, norm_zero]
      exact mul_nonneg hW (add_nonneg (add_nonneg hf (cn _ _)) (cn _ _))
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum pt).trans ?_)
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hW
  linarith [sc l, sc r]

/-- It is enough to pay for one row grid: the archimedean factor at a fixed left endpoint is
an arbitrary (bounded) column coefficient. Product constraints then restrict the column set only.
Apply to either prime/cofactor sums or general bounded sequences. -/
theorem product_box {M N K l r : ℕ} (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    (S T : Finset ℕ) (hS : S ⊆ Ico M (2*M)) (hT : T ⊆ Ico N (2*N))
    (A : ℕ → ℕ → ℂ) {W F B t : ℝ} (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hA : ∀ m∈S, ∀ n∈T, ‖A m n‖ ≤ W) (ht : |t| ≤ F*M*N)
    (hrect : ∀ (S' T' : Finset ℕ), S' ⊆ S → T' ⊆ T →
      ∀ f : ℕ → ℂ, (∀ n∈T', ‖f n‖ ≤ 1) →
      ‖∑ m ∈ S', ∑ n ∈ T', A m n*f n‖ ≤ B) :
    ‖∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then A m n*phase t m n else 0‖ ≤
      (↑(M/K:ℕ)+1)*B + M*W*(N*(F*K/M)+2*(↑(2*N*K/M:ℕ)+1)) := by
  classical
  let cell (m : ℕ) := (m-M)/K
  let edge (i : ℕ) := M+K*i
  have idx {m} (hm : m ∈ S) : cell m ∈ range (M/K+1) := by
    have h := mem_Ico.mp (hS hm)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show m-M ≤ M by omega)))
  have edge_spec {m} (hm : m ∈ S) : M ≤ edge (cell m) ∧ edge (cell m) ≤ m ∧ m ≤ edge (cell m)+K := by
    have h := mem_Ico.mp (hS hm)
    have hs := Nat.div_add_mod (m-M) K; have hlt := Nat.mod_lt (m-M) hK
    dsimp [edge,cell]; omega
  have sm : S.card ≤ M := (card_le_card hS).trans (by simp; omega)
  have tn : T.card ≤ N := (card_le_card hT).trans (by simp; omega)
  let X (m : ℕ) := ∑ n ∈ T, obs l r t A m m n
  let Y (m : ℕ) := ∑ n ∈ T, obs l r t A m (edge (cell m)) n
  have hY : ‖∑ m ∈ S, Y m‖ ≤ ((M/K:ℕ)+1:ℝ)*B := by
    rw [← sum_fiberwise_of_maps_to (g:=cell) (fun _ hm ↦ idx hm) Y]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (M/K+1), B := by
        apply sum_le_sum; intro i _
        let V := S.filter fun m ↦ cell m=i
        let U := T.filter fun n ↦ window l r (edge i) n
        have hy : ∑ m ∈ V, Y m = ∑ m ∈ V, ∑ n ∈ U, A m n*phase t (edge i) n := by
          apply sum_congr rfl; intro m hm
          simp only [Y,obs,(mem_filter.mp hm).2, U, sum_filter]
        rw [hy]; exact hrect V U (filter_subset _ _) (filter_subset _ _) (phase t (edge i))
          (fun n _ ↦ (phase_norm _ _ _).le)
      _ = _ := by simp
  have hX (m) (hm : m ∈ S) : ‖X m - Y m‖ ≤
      W*(N*(F*K/M)+2*(↑(2*N*K/M:ℕ)+1)) := by
    obtain ⟨h1,h2,h3⟩ := edge_spec hm
    refine (row_error hM hN h1 h2 h3 hF ht hW T (fun n hn ↦ mem_Ico.mp (hT hn)) A (hA m hm)).trans ?_
    gcongr
  have hD := (norm_sum_le S (fun m ↦ X m - Y m)).trans (sum_le_sum hX)
  rw [sum_const, nsmul_eq_mul, sum_sub_distrib] at hD
  change ‖∑ m ∈ S, X m‖ ≤ _
  calc _ ≤ ‖∑ m ∈ S, X m - ∑ m ∈ S, Y m‖ + ‖∑ m ∈ S, Y m‖ := norm_le_norm_sub_add _ _
       _ ≤ _ := by
         have hs : (S.card:ℝ) ≤ M := by exact_mod_cast sm
         have aux : S.card*(W*(N*(F*K/M)+2*(↑(2*N*K/M:ℕ)+1))) ≤
             M*(W*(N*(F*K/M)+2*(↑(2*N*K/M:ℕ)+1))) := by gcongr
         linarith [hY, hD.trans aux]

/-- Relative-error version with `J` grid cells and no floor terms. If all rectangles cost
`W M N ε`, the joint product constraint and phase cost at most
`W M N ((J+1)ε + 2(F+4)/J + 2/N)`. -/
theorem normalized_box {M N J l r : ℕ} (hJ : 0 < J) (hJM : J ≤ M) (hN : 0 < N)
    (S T : Finset ℕ) (hS : S ⊆ Ico M (2*M)) (hT : T ⊆ Ico N (2*N))
    (A : ℕ → ℕ → ℂ) {W F eps t : ℝ} (hW : 0 ≤ W) (hF : 0 ≤ F) (heps : 0 ≤ eps)
    (hA : ∀ m∈S, ∀ n∈T, ‖A m n‖ ≤ W) (ht : |t| ≤ F*M*N)
    (hrect : ∀ (S' T' : Finset ℕ), S' ⊆ S → T' ⊆ T → ∀ f : ℕ → ℂ,
      (∀ n∈T', ‖f n‖ ≤ 1) → ‖∑ m ∈ S', ∑ n ∈ T', A m n*f n‖ ≤ W*M*N*eps) :
    ‖∑ m ∈ S, ∑ n ∈ T, if l ≤ m*n ∧ m*n < r then A m n*phase t m n else 0‖ ≤
      W*M*N*((J+1)*eps+2*(F+4)/J+2/N) := by
  let K := M/J+1
  have hK : 0 < K := Nat.succ_pos _
  have hJp : (0:ℝ) < J := by exact_mod_cast hJ
  have hMp : (0:ℝ) < M := by exact_mod_cast (hJ.trans_le hJM)
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hjr : (J:ℝ) ≤ M := by exact_mod_cast hJM
  have h1 : M/K ≤ J := by
    apply le_of_lt
    apply (Nat.div_lt_iff_lt_mul hK).mpr
    have h := Nat.div_add_mod M J
    have h1 := Nat.mod_lt M hJ
    dsimp [K]; rw [Nat.mul_add_one]; omega
  have h1r : (↑(M/K:ℕ):ℝ) ≤ J := by exact_mod_cast h1
  have h2 : (K:ℝ) ≤ 2*M/J := by
    have h := @Nat.cast_div_le ℝ _ _ _ M J
    have h3 : (1:ℝ) ≤ M/J := (le_div_iff₀ hJp).mpr (by linarith)
    dsimp [K]; push_cast; linarith [show (2:ℝ)*M/J = 2*(M/J) by ring]
  have h3 := @Nat.cast_div_le ℝ _ _ _ (2*N*K) M
  push_cast at h3
  apply (product_box (l:=l) (r:=r) (hJ.trans_le hJM) hN hK S T hS hT A hW hF hA ht hrect).trans
  calc _ ≤ (J+1)*(W*M*N*eps)+M*W*(N*(F*(2*M/J)/M)+2*(2*N*(2*M/J)/M+1)) := by
              gcongr
              exact h3.trans (by gcongr)
       _ = _ := by field_simp; ring

#print axioms normalized_box
end
end Erdos970.ProductBox4
