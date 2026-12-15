import Submission.Grid

/-!
# Simultaneous obstructions to prime pairs

Delete the largest Mellin energies. There are few enough of them for the
diffuse lower bound still to apply at *every* exceptional point. Summing
these lower bounds and interchanging the summations, the second moment
bound now gains a power of the number of points.
-/
noncomputable section
namespace Erdos972.Spectral.Circle
open Erdos972.Analytic Finset Real Filter

variable {b B X M N Y d : ℕ} {S : Finset ℕ} {x : ℕ → ℝ} {R γ ω C U : ℝ}

def spread (B : ℕ) (ω : ℝ) := (B:ℝ)/ω

private lemma scale_gap (hw : 0 < ω) (hn : X ≤ N) (hl : ω*log b = 2*π)
    {u v : ℝ} {i j : ℕ} (hij : i < j) (hg : v-u ≤ log b-1)
    (h : (j:ℝ)-i ≤ B*(X:ℝ)*(v-u)) (hj : (j:ℝ)-i ≤ B*(X:ℝ)) :
    (j:ℝ)-i ≤ spread B ω * N * (ω*v-ω*u) ∧
      (j:ℝ)-i ≤ spread B ω * N * (2*π-(ω*v-ω*u)) := by
  have hp : (0:ℝ) < j-i := sub_pos.mpr (by exact_mod_cast hij)
  have huv := pos_of_mul_pos_right (hp.trans_le h) (by positivity : 0 ≤ B*(X:ℝ))
  have hh : (B:ℝ)*X ≤ B*(N:ℝ) := by gcongr
  unfold spread
  rw [← mul_sub,← hl,← mul_sub,show (B:ℝ)/ω*N*(ω*(v-u)) = B*(N:ℝ)*(v-u) by field_simp,
    show (B:ℝ)/ω*N*(ω*(log b-(v-u))) = B*(N:ℝ)*(log b-(v-u)) by field_simp]
  exact ⟨h.trans (mul_le_mul_of_nonneg_right hh huv.le), (hj.trans hh).trans
    (le_mul_of_one_le_right (by positivity) (by linarith only [hg]))⟩

private lemma prime_grid (h : Geometry b B X M C ω γ) (hc : 0 ≤ C) (hn : X ≤ N) :
    Gaps (band B X) (fun i => ω*log i) (spread B ω) N := by
  intro i hi j hj hij
  obtain ⟨⟨hi,_⟩,hi'⟩ := mem_band.mp hi
  obtain ⟨⟨_,hj⟩,hj'⟩ := mem_band.mp hj
  have hB := h.base
  have hX := h.xpos
  have hv : 0 < (i:ℝ) := by exact_mod_cast hi'.pos
  have hu : 0 < (j:ℝ) := by exact_mod_cast hj'.pos
  have hl : log X ≤ log i := log_le_log (by positivity) (by exact_mod_cast hi)
  have hr : (j:ℝ) ≤ B*(X:ℝ) := by exact_mod_cast hj
  have hh := log_le_log hu hr
  rw [log_mul (by positivity) (by positivity)] at hh
  have he := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at he
  have ht := mul_le_mul_of_nonneg_right he hu.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hu.ne',one_mul] at ht
  apply scale_gap h.freq hn h.period hij (by linarith only [h.guard,hc,hh,hl]) _ (by linarith)
  have hm : 0 ≤ log j-log i := sub_nonneg.mpr (log_le_log hv (by exact_mod_cast hij.le))
  linarith only [ht,mul_le_mul_of_nonneg_right hr hm]

def allowance (B d X : ℕ) (ω : ℝ) :=
  (constant (spread B ω) * mulCount d * (4*(B:ℝ))) * log ((B:ℝ)*X)

private lemma total (h : Geometry b B X M C ω γ) (hc : 0 ≤ C) (hd : 0 < d) :
    (∑ k ∈ Icc 1 (mulCount d*X), energy B X (k*ω)) ≤ allowance B d X ω := by
  have hB := h.base
  have hX := h.xpos
  have hω := h.freq
  have hd' : 0 < mulCount d := by unfold mulCount; positivity
  have hr : 0 < spread B ω := by unfold spread; positivity
  have hn : X ≤ mulCount d*X := Nat.le_mul_of_pos_left _ hd'
  have hv : 0 ≤ log ((B:ℝ)*X) := log_nonneg (by exact_mod_cast show 1 ≤ B*X from hX.trans_le (Nat.le_mul_of_pos_left X hB))
  have hV (p) (hp : p ∈ band B X) : w p ≤ log ((B:ℝ)*X)/X := by
    obtain ⟨⟨hl,hu⟩,hp⟩ := mem_band.mp hp
    have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    simp only [w,coeff,hp,if_true]
    refine (div_le_div_of_nonneg_right (log_le_log h₀ (by exact_mod_cast hu : (p:ℝ) ≤ B*(X:ℝ))) h₀.le).trans ?_
    exact div_le_div_of_nonneg_left hv (by positivity) (by exact_mod_cast hl)
  have he (k : ℕ) : energy B X (k*ω) =
      ‖pointSum (band B X) (fun i => ω * log i) w k‖^2 := by
    simp only [energy,poly,pointSum,mul_assoc]
  simp_rw [he]
  have h₁ := grid_bound (hX.trans_le hn) hr (prime_grid h hc hn)
    (fun p _ => w_nonneg p) hV (by positivity)
  have h₂ := constant_pos (spread B ω)
  refine h₁.trans (le_trans (mul_le_mul_of_nonneg_left (total_weight hX) (by positivity)) ?_)
  unfold allowance
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp)

private lemma trim {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (hy : 0 < Y) (hu : 0 < U)
    (h : (∑ k ∈ Icc 1 N, e k) ≤ U) :
    ∃ E ⊆ Icc 1 N, 2*#E < Y ∧
      Y * (∑ k ∈ Icc 1 N \ E, (e k)^2) ≤ 4*U^2 := by
  let E := (Icc 1 N).filter fun k => 4*U ≤ Y*e k
  have hs : E ⊆ Icc 1 N := filter_subset ..
  refine ⟨E,hs,?_,?_⟩
  · have h₀ : (∑ _k ∈ E, 4*U) ≤ (Y:ℝ)*U := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
        (f := e) (fun k _ _ => he k)).trans h) (Nat.cast_nonneg Y))
      rw [mul_sum]
      exact sum_le_sum fun k hk => (mem_filter.mp hk).2
    rw [sum_const,nsmul_eq_mul] at h₀
    have hc := lt_of_le_of_lt h₀ (show (Y:ℝ)*U < 2*Y*U by nlinarith [mul_pos (Nat.cast_pos.mpr hy) hu])
    have : 2*(#E:ℝ) < Y := lt_of_mul_lt_mul_right (by linarith only [hc] : 2*(#E:ℝ)*U < Y*U) hu.le
    exact_mod_cast this
  · rw [mul_sum,show 4*U^2 = 4*U*U by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
      (sdiff_subset : Icc 1 N \ E ⊆ Icc 1 N) (f := e) (fun k _ _ => he k)).trans h) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    have ht : Y*e k < 4*U := lt_of_not_ge (fun h => hk' (mem_filter.mpr ⟨hk,h⟩))
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.le (he k)

private def signal (S : Finset ℕ) (ω : ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  ‖pointSum S (fun i => ω * x i) (fun _ => 1) k‖

private lemma cos_sum (S : Finset ℕ) (x : ℕ → ℝ) (ω γ : ℝ) (k : ℕ) :
    |∑ i ∈ S, cos (k*ω*(x i-γ))| ≤ signal S ω x k := by
  let P := pointSum S (fun i => ω * x i) (fun _ => 1) k
  have he : (P * osc (-(k*ω*γ))).re = ∑ i ∈ S, cos (k*ω*(x i-γ)) := by
    simp only [P,pointSum,Complex.ofReal_one,one_mul,sum_mul,Complex.re_sum,← osc_add]
    simp only [osc,Complex.exp_ofReal_mul_I_re]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ring
  rw [← he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_osc,mul_one]
  exact le_rfl

private lemma sum_term (S : Finset ℕ) (x : ℕ → ℝ) (ω γ : ℝ) (k : ℕ) (hm : M ≤ N) :
    ∑ i ∈ S, term B X M N ω γ (x i) k ≤ 6 * N * (energy B X (k*ω) * signal S ω x k) := by
  have h₁ := abs_le.mp (cos_sum S x ω γ k)
  have h₂ := (abs_le.mp (cos_sum S x ω 0 k)).2
  simp only [sub_zero] at h₂
  have h₃ : hat M k ≤ N := by unfold hat; exact_mod_cast (Nat.sub_le M k).trans hm
  have h₄ : hat N k ≤ N := by unfold hat; exact_mod_cast Nat.sub_le N k
  have h₅ : 0 ≤ signal S ω x k := norm_nonneg _
  have h₆ : 0 ≤ hat M k := by unfold hat; positivity
  have h₇ : 0 ≤ hat N k := by unfold hat; positivity
  simp only [term,← sum_mul,defect,sum_sub_distrib,← mul_sum,sum_add_distrib]
  rw [show 6 * N * (energy B X (k*ω) * signal S ω x k) =
      (6*N*signal S ω x k)*energy B X (k*ω) by ring]
  refine mul_le_mul_of_nonneg_right ?_ (energy_nonneg ..)
  linarith only [mul_le_mul_of_nonneg_left h₁.1 h₇,mul_le_mul_of_nonneg_left h₁.2 h₆,
    mul_le_mul_of_nonneg_left h₂ h₆,mul_le_mul_of_nonneg_right h₃ h₅,mul_le_mul_of_nonneg_right h₄ h₅]

private lemma aggregate (hN : 0 < N) (hm : M ≤ N) (hr : 0 < R)
    (hg : Gaps S (fun i => ω * x i) R N) (hy : 0 < Y) (hu : 0 < U)
    (ht : (∑ k ∈ Icc 1 N, energy B X (k*ω)) ≤ U)
    (h : ∀ i ∈ S, ∀ E ⊆ Icc 1 N, 2*#E < Y →
      (N:ℝ) ≤ 2 * ∑ k ∈ Icc 1 N \ E, term B X M N ω γ (x i) k) :
    Y * (#S:ℝ) ≤ 576 * U^2 * constant R * N := by
  obtain ⟨E,hE,he,h₂⟩ := trim (fun k => energy_nonneg B X (k*ω)) hy hu ht
  let D := Icc 1 N \ E
  have h₃ : (∑ k ∈ D, signal S ω x k ^ 2) ≤ constant R * N * #S := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset : D ⊆ Icc 1 N)
      (fun _ _ _ => sq_nonneg _)) ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one,signal] using grid_bound hN hr hg
      (v := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) zero_le_one
  have h₄ : (#S:ℝ) ≤ 12 * ∑ k ∈ D, energy B X (k*ω) * signal S ω x k := by
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ) by positivity)
    have ha := sum_le_sum fun i hi => h i hi E hE he
    rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at ha
    refine ha.trans (le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
      (fun k _ => sum_term (B:=B) (X:=X) S x ω γ k hm)) (by norm_num)) ?_)
    rw [← mul_sum]
    unfold D
    exact le_of_eq (by ring)
  have h₅ := sum_mul_sq_le_sq_mul_sq D (fun k => energy B X (k*ω)) (signal S ω x)
  have h₆ := constant_pos R
  rcases eq_or_ne (#S:ℝ) 0 with h₀|h₀
  · rw [h₀,mul_zero]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h₀))
  have h₇ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₄ 2) (Nat.cast_nonneg Y)
  have h₈ := mul_le_mul h₂ h₃ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  change _ ≤ (4*U^2)*(constant R*N*#S) at h₈
  change (Y:ℝ) * (∑ k ∈ D, energy B X (k*ω)^2) * _ ≤ _ at h₈
  linarith only [h₇,h₈,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg Y)]

/-- A finite, simultaneous obstruction bound. Index gaps are in units `1/X`
for the logarithm of the slope. -/
lemma packing (h : Geometry b B X (d*X) C (spacing b) (width b (d*X)))
    (hc : 0 ≤ C) (hd : 0 < d) (hx : 2 ≤ X) (hy : 0 < Y) (ht : deficit b B d X Y C)
    (hi : ∀ i ∈ S, x i ∈ Set.Icc 0 C ∧ miss B X (x i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → (j:ℝ)-i ≤ X*(x j-x i)) :
    Y * (#S:ℝ) ≤ 576 * (allowance B d X (spacing b))^2 *
      constant (spread B (spacing b)) * ↑(mulCount d * X : ℕ) := by
  have hX := h.xpos
  have hB := h.base
  have hω := h.freq
  have hd' : 0 < mulCount d := by unfold mulCount; positivity
  have hr : 0 < spread B (spacing b) := by unfold spread; positivity
  have hn : X ≤ mulCount d*X := Nat.le_mul_of_pos_left _ hd'
  have hBC : C ≤ B := by
    have hma := h.mass.trans (total_weight (B:=B) hX)
    linarith only [h.large,hma,hc]
  have hU' : 0 < allowance B d X (spacing b) := by
    have hu := constant_pos (spread B (spacing b))
    have hv : 0 < log ((B:ℝ)*X) := log_pos (by exact_mod_cast (show 1 < B*X from
      lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ hB)))
    unfold allowance
    positivity
  have hm : d*X ≤ mulCount d*X := Nat.mul_le_mul_right X (by unfold mulCount; omega)
  have h₀ := total h hc hd
  refine aggregate (x := x) (γ := width b (d*X)) (hX.trans_le hn) hm hr ?_ hy hU' h₀ ?_
  · intro i hi' j hj hij
    obtain ⟨⟨hu,hv⟩,_⟩ := hi i hi'
    obtain ⟨⟨hp,hq⟩,_⟩ := hi j hj
    refine scale_gap hω hn h.period hij ?_ ?_ ?_
    · linarith only [h.guard,hu,hq,log_natCast_nonneg B]
    · have hl := hs i hi' j hj hij
      have hv' : 0 < x j-x i := pos_of_mul_pos_right (lt_of_lt_of_le
        (sub_pos.mpr (by exact_mod_cast hij : (i:ℝ) < j)) hl) (by positivity)
      exact hl.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast hB : (1:ℝ) ≤ B)) hv'.le)
    · have hl := hs i hi' j hj hij
      rw [mul_comm (B:ℝ)]
      exact hl.trans (mul_le_mul_of_nonneg_left (by linarith only [hu,hq,hBC]) (Nat.cast_nonneg _))
  · intro i hi' E hE he
    obtain ⟨hx,hb⟩ := hi i hi'
    have hl : 10000000 ≤ (log b)^2 := by nlinarith only [h.large,hc]
    refine le_trans ?_ (ht _ hx hb E hE he)
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (mulCount d * X))]

end Erdos972.Spectral.Circle
