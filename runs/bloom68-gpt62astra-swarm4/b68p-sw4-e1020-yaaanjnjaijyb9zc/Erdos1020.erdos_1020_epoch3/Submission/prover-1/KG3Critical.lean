import Submission.KG3Hole
import Submission.KG3Link
import Submission.KG3Spectral

/-! # The exact three-matching bound on `3*r+1` points

The shifted one-hole comparison controls the degree-one part of the link
deficit. Two Johnson energy bounds, on the deficit and on its sum with the
selected-edge indicator, then yield the two-center bound.
-/
namespace K3Flags
open Finset
noncomputable section
variable {n r : ℕ}

private lemma mean_add' (f g : Slice n r → ℝ) : mean (f+g) = mean f + mean g := by
  simp only [mean, Pi.add_apply, sum_add_distrib, add_div]
private lemma mean_nonneg' {f : Slice n r → ℝ} (hf : ∀ A, 0 ≤ f A) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun A _ ↦ hf A) (Nat.cast_nonneg _)
private lemma mean_le' {f g : Slice n r → ℝ} (h : ∀ A, f A ≤ g A) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun A _ ↦ h A) (Nat.cast_nonneg _)
private lemma K_nonneg' {f : Slice n r → ℝ} (hf : ∀ A, 0 ≤ f A) (A : Slice n r) : 0 ≤ K f A := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro B _; split <;> simp_all
private lemma dot_K_symm' (f g : Slice n r → ℝ) : dot f (K g) = dot g (K f) := by
  let a : Johnson.E n r := WithLp.toLp 2 f
  let b : Johnson.E n r := WithLp.toLp 2 g
  calc
    _ = Johnson.form a (Johnson.op n r b) := (Johnson.form_dot _ _).symm
    _ = Johnson.form (Johnson.op n r a) b := (Johnson.form_symmetric _ _).symm
    _ = Johnson.form b (Johnson.op n r a) := Johnson.form_comm _ _
    _ = _ := Johnson.form_dot _ _
private lemma K_add' (f g : Slice n r → ℝ) : K (f+g) = K f + K g := by
  funext A
  simp only [K, Pi.add_apply, ite_add_zero, sum_add_distrib, add_div]
private lemma dot_add_l' (f g h : Slice n r → ℝ) : dot (f+g) h = dot f h + dot g h := by
  simp only [dot, mean, Pi.add_apply, add_mul, sum_add_distrib, add_div]
private lemma dot_add_r' (f g h : Slice n r → ℝ) : dot f (g+h) = dot f g + dot f h := by
  simp only [dot, mean, Pi.add_apply, mul_add, sum_add_distrib, add_div]

private lemma ld_norm (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))} (hs : Left F) (hn : NoThree F) :
    let x := ind (r := r) F
    l r * levelNorm x ≤ p r * levelNorm (gap x) := by
  let x := ind (r := r) F
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hρ : 0 ≤ rho (3*r+1) r := by unfold rho; push_cast; apply div_nonneg <;> apply mul_nonneg <;> linarith
  have hP : 0 ≤ p r := by unfold p; positivity
  have hL : 0 ≤ l r := by unfold l; apply div_nonneg (by linarith) (by positivity)
  have he := squared_comparison hL (coef_ind_antitone hr hs) (coef_sum_zero x)
    (coef_sum_zero (gap x)) (hole_comparison hr hs hn)
  have hq := mul_le_mul_of_nonneg_left he hρ
  show l r * levelNorm x ≤ p r * levelNorm (gap x)
  have hf (f : Slice (3*r+1) r → ℝ) : (levelNorm f)^2 = levelSq f :=
    Real.sq_sqrt (mul_nonneg hρ (sum_nonneg fun i _ ↦ sq_nonneg _))
  refine le_of_sq_le_sq ?_ (mul_nonneg hP (Real.sqrt_nonneg _))
  rw [mul_pow,mul_pow,hf,hf]
  change (l r)^2 * (rho _ _ * _) ≤ (p r)^2 * (rho _ _ * _)
  linarith only [hq]

/-- On the critical window for three disjoint edges, a shifted family of
uniform edges has density at most that of the family hitting two fixed vertices. -/
theorem shifted_density {r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))}
    (hs : Left F) (hn : NoThree F) : mean (ind (r:=r) F) ≤ S r := by
  let x := ind (r:=r) F
  let g := gap x
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hP : 0 < p r := by
    unfold p; apply div_pos (by linarith) (by positivity)
  have hx (A) : x A = 0 ∨ x A = 1 := by dsimp [x,ind]; split <;> simp
  have hxn (A) : 0 ≤ x A := by rcases hx A with h|h <;> simp [h]
  have hgn (A) : 0 ≤ g A ∧ g A ≤ 1 := by
    by_cases ha : A.val ∈ F
    · have hx1 : x A = 1 := by simp [x,ind,ha]
      have hle : K x A / p r ≤ 1 := (div_le_one hP).mpr (link_bound hr hn A ha)
      have hnn : 0 ≤ K x A / p r := div_nonneg (K_nonneg' hxn _) hP.le
      simp only [g,gap,hx1,one_mul]; constructor <;> linarith only [hle,hnn]
    · simp [g,gap,x,ind,ha]
  have hgg : dot g g ≤ mean g := mean_le' fun A ↦ (mul_le_mul_of_nonneg_left (hgn A).2 (hgn A).1).trans_eq (mul_one _)
  have hxx : dot x x = mean x := by
    unfold dot; congr 1; funext A; rcases hx A with h|h <;> simp [h]
  have hxg : dot x g = mean g := by
    unfold dot; congr 1; funext A; rcases hx A with h|h <;> simp [g,gap,h]
  have hgx : dot g x = mean g := by rw [← hxg]; simp only [dot,mul_comm]
  have hKx : dot x (K x) = p r * (mean x - mean g) := by
    have e := Hole.mean_gap_eq x
    change mean g = mean x - dot x (K x) / p r at e
    field_simp [hP.ne'] at e; linarith only [e]
  have hgKx : dot g (K x) = p r*(mean g - dot g g) := by
    have hf (A) : g A * K x A = p r*(g A-g A*g A) := by
      rcases hx A with h|h <;> dsimp only [g, gap] <;> rw [h] <;> field_simp [hP.ne'] <;> ring
    simp only [dot,mean,hf,← mul_sum,sum_sub_distrib,mul_div_assoc,sub_div]
  have hy := spectral_lower hr (x+g)
  rw [K_add',dot_add_l',dot_add_r',dot_add_r',dot_add_l',dot_add_r',dot_add_r',
    dot_K_symm' x g,hKx,hgKx,hxx,hxg,hgx,mean_add'] at hy
  have hg := spectral_upper hr g
  have hρ : 0 ≤ rho (3*r+1) r := by unfold rho; push_cast; apply div_nonneg <;> apply mul_nonneg <;> linarith
  have hf (f : Slice (3*r+1) r → ℝ) : (levelNorm f)^2 = levelSq f :=
    Real.sq_sqrt (mul_nonneg hρ (sum_nonneg fun i _ ↦ sq_nonneg _))
  apply upper_of_spectral_flags (A:=mean x) (m:=mean g) (a:=dot g g) (d:=dot g (K g)) (nx:=levelNorm x) (ng:=levelNorm g) (ny:=levelNorm (x+g))
    hr' (mean_nonneg' fun A ↦ (hgn A).1) (mean_gap_le hr hn) hgg
    (mean_nonneg' fun A ↦ mul_nonneg (hgn A).1 (K_nonneg' (fun B ↦ (hgn B).1) A))
    (Real.sqrt_nonneg _) (levelNorm_add_le hr x g) (ld_norm hr hs hn)
  · rw [hf]; linarith only [hy]
  · rw [hf]; linarith only [hg]

/-- Cardinality version of the critical bound. -/
theorem shifted_card {r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))}
    (hs : Left F) (hn : NoThree F) (hu : ∀ e∈F, e.card = r) :
    F.card ≤ (3*r+1).choose r - (3*r-1).choose r :=
  card_bound_of_density hr hu (shifted_density hr hs hn)

end
end K3Flags
