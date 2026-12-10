import Submission.Proof.Short127Abel

/-! # Discrete dyad weights and the real correlation

The kernel is the actual finite Fourier coefficient at the reciprocal physical
modulus. The derivative price of the fast phase is used *only* on a centered
periodic remainder. -/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
open scoped ComplexConjugate
noncomputable section

def lip (N b l : ℕ) : ℝ := 16*((width N b (l+1):ℝ)/((b:ℝ)+1))+8*(l+1)+9

def weightAt (N b l : ℕ) (h : ℤ) (m k : ℕ) (v : ℝ) : ℂ := numerical N b (l+1) h (v*(m:ℝ)*k)⁻¹

/-- The discrete product rule for two factors in the unit ball. -/
theorem prod_diff (a b c d : ℂ) (ha : ‖a‖≤1) (hd : ‖d‖≤1) : ‖a*b-c*d‖ ≤ ‖b-d‖+‖a-c‖ := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]; apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]; exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha) (mul_le_of_le_one_right (norm_nonneg _) hd)

/-- Sup and first differences at integer abscissas, half-circle checked only
at the left endpoint. Includes the actual width and smoothing radius. -/
theorem weight_bounds (N b l : ℕ) {P m k : ℕ} (pp : 0<P) (mp : 0 < m) (kp : 0 < k) {h : ℤ}
    (hn : h≠0) (half : 2*|(h:ℝ)| ≤ (P:ℝ)*m*k) :
    let w := fun i : ℕ => weightAt N b l h m k ((P:ℝ)+i)
    (∀ i, ‖w i‖≤1) ∧ ∀ i, ‖w (i+1)-w i‖ ≤ lip N b l/P := by
  let x := fun i : ℕ => (P:ℝ)+i
  let u := fun i => (x i*m*k)⁻¹
  have xp (i) : 0<x i := by dsimp [x]; positivity
  have xs (i) : x (i+1) = x i+1 := by simp [x,add_assoc]
  have up (i) : 0<u i := by dsimp [u]; positivity
  have ha (i) : 2*|(h:ℝ)*u i|≤1 := by
    rw [abs_mul,abs_of_pos (up i),← mul_assoc]; dsimp only [u]; rw [← div_eq_mul_inv,div_le_one (by positivity)]
    apply half.trans; dsimp [x]; gcongr; linarith [Nat.cast_nonneg (α:=ℝ) i]
  refine ⟨fun i => numerical_unit _ _ _ (up i) hn (ha i),?_⟩; intro i
  have du : u i-u (i+1) = u i / x (i+1) := by dsimp only [u]; rw [xs]; field_simp [(xp i).ne',show x i+1≠0 by linarith [xp i]]; ring
  have mono : u (i+1) ≤ u i := sub_nonneg.mp (du ▸ (div_nonneg (up i).le (xp _).le))
  have rel : |u i-u (i+1)| ≤ (1/(P:ℝ))*u i := by
    rw [abs_of_nonneg (sub_nonneg.mpr mono),du,div_eq_inv_mul,one_div]; apply mul_le_mul_of_nonneg_right _ (up i).le; apply inv_anti₀ (Nat.cast_pos.mpr pp); dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) (i+1)]
  change ‖numerical _ _ _ _ (u (i+1))-numerical _ _ _ _ (u i)‖ ≤ _
  rw [norm_sub_rev]; apply (numerical_relative N b l hn (up _) (up _) (by linarith [up i]) rel (ha _) (ha _)).trans_eq; unfold lip; ring

/-- Both weights, with conjugation on the second. -/
def weights (N b l : ℕ) (h : ℤ) (m k j P i : ℕ) : ℂ :=
  weightAt N b l h m k ((P:ℝ)+i) * conj (weightAt N b l h m j ((P:ℝ)+i))

theorem weights_bounds (N b l : ℕ) {P m k j : ℕ} (pp : 0<P) (mp : 0 < m) (kp : 0 < k) (jp : 0<j) {h : ℤ}
    (hn : h≠0) (hk : 2*|(h:ℝ)| ≤ (P:ℝ)*m*k) (hj : 2*|(h:ℝ)| ≤ (P:ℝ)*m*j) :
    let w := weights N b l h m k j P
    (∀ i, ‖w i‖≤1) ∧ ∀ i, ‖w (i+1)-w i‖ ≤ 2*lip N b l/P := by
  obtain ⟨u,d⟩ := weight_bounds N b l pp mp kp hn hk
  obtain ⟨v,e⟩ := weight_bounds N b l pp mp jp hn hj
  dsimp only [weights]; constructor
  · intro i; rw [norm_mul,Complex.norm_conj]; exact mul_le_one₀ (u _) (norm_nonneg _) (v _)
  · intro i; apply (prod_diff _ _ _ _ (u _) (by rw [Complex.norm_conj]; exact v _)).trans
    rw [← map_sub,Complex.norm_conj]; exact (add_le_add (e i) (d i)).trans_eq (by ring)

def oscill (P : ℕ) (A : ℝ) (i : ℕ) := wave (A/((P:ℝ)+i))

theorem oscill_diff {P : ℕ} (pp : 0<P) (A : ℝ) (i : ℕ) :
    ‖oscill P A (i+1)-oscill P A i‖ ≤ 8*|A|/(P:ℝ)^2 := by
  let x := (P:ℝ)+i
  have xp : 0<x := by dsimp [x]; positivity
  have e : (P:ℝ)+(i+1:ℕ)=x+1 := by simp [x,add_assoc]
  unfold oscill; rw [e]; apply (wave_sub_le ..).trans
  change 2*Real.pi*|A/(x+1)-A/x| ≤ _
  rw [show A/(x+1)-A/x= -A/((x+1)*x) by field_simp [xp.ne',show x+1≠0 by linarith]; ring,abs_div,abs_neg,abs_of_pos (mul_pos (by linarith : 0<x+1) xp),mul_div_assoc']
  apply div_le_div₀ (mul_nonneg (by norm_num) (abs_nonneg A)) (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg A)) (by positivity : 0<(P:ℝ)^2) ?_
  rw [sq]; dsimp only [x]; gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

/-- First derivative bound *without* differentiating any arithmetic mask. -/
theorem smooth_osc {P : ℕ} (pp : 0<P) (w : ℕ → ℂ) {V A : ℝ} (vp : 0≤V)
    (hu : ∀ i, ‖w i‖ ≤ 1) (hd : ∀ i, ‖w (i+1)-w i‖ ≤ V/P)
    (ha : A≠0) (half : 2*|A|≤(P:ℝ)^2) :
    ‖∑ i ∈ range P, w i*oscill P A i‖ ≤ (1+V)*(24*(P:ℝ)^2/|A|) := by
  apply (abel w _ (by positivity : 0≤V/(P:ℝ)) (by positivity) (hu _) (fun i _ => hd i) (fun _ hj => reciprocal_prefix pp hj ha half)).trans_eq
  field_simp

end
end Erdos970.Research.Short127
