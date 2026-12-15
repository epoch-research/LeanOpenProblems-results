import Submission.Chaos

/-! Passing from small correlations on distinct coordinates to a moment
bound for signed sums of operators. Rounding makes repeated indices harmless. -/
namespace Erdos431.Chaos
open Finset Cube
open scoped InnerProductSpace symmDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def prob (h : ι → ℝ) (σ : Vertex ι) := ∏ i, (1 + h i * bit i σ)/2

theorem prob_nonneg {h : ι → ℝ} (hh : ∀ i, |h i| ≤ 1) (σ : Vertex ι) : 0 ≤ prob h σ := by
  refine prod_nonneg fun i _ ↦ ?_
  have he := abs_le.mp (hh i)
  unfold bit; split <;> linarith

theorem expectation (h : ι → ℝ) (s : Finset ι) :
    ∑ σ, prob h σ * walsh s σ = ∏ i ∈ s, h i := by
  let F (i : ι) (b : Bool) := (1 + h i * (if b then -1 else 1))/2 *
    (if i ∈ s then (if b then -1 else 1) else 1)
  have he (σ : Vertex ι) : prob h σ * walsh s σ = ∏ i, F i (σ i) := by
    simp only [F,prod_mul_distrib,prod_ite_mem,univ_inter,prob,walsh,bit]
  have hf (i : ι) : ∑ b, F i b = if i ∈ s then h i else 1 := by
    rw [Fintype.sum_bool]; by_cases hi : i ∈ s <;> simp [F,hi] <;> ring
  simp_rw [he,← Fintype.prod_sum,hf,prod_ite_mem,univ_inter]

theorem prob_sum (h : ι → ℝ) : ∑ σ, prob h σ = 1 := by simpa [walsh] using expectation h ∅

theorem prob_bit (h : ι → ℝ) (i : ι) : ∑ σ, prob h σ * bit i σ = h i := by
  simpa [walsh] using expectation h {i}

theorem walsh_mul (σ : Vertex ι) (s t : Finset ι) :
    (walsh s σ : ℝ) * walsh t σ = walsh (s ∆ t) σ := by
  have he (u : Finset ι) : (walsh u σ : ℝ) = ∏ i, if i ∈ u then bit i σ else 1 := by
    rw [prod_ite_mem,univ_inter]; rfl
  rw [he,he,he,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [mem_symmDiff,hs,ht,bit]
  split <;> simp

theorem walsh_edge (σ : Vertex ι) (s : Finset ι) (i : ι) :
    (walsh (edge i s) σ : ℝ) = bit i σ * walsh s σ := by
  have he : edge i s = {i} ∆ s := by
    ext j
    by_cases hi : i ∈ s <;> by_cases hj : j = i <;>
      simp [mem_symmDiff,edge,hi,hj]
  rw [he,← walsh_mul]; simp [walsh]

variable {B : ι → E →ₗ[ℝ] E} {ρ : ℝ}

def signed (B : ι → E →ₗ[ℝ] E) (σ : Vertex ι) (x : E) := ∑ i, (bit i σ : ℝ) • B i x

def iterateSign (B : ι → E →ₗ[ℝ] E) (σ : Vertex ι) (x : E) : ℕ → E
  | 0 => x
  | k+1 => signed B σ (iterateSign B σ x k)

theorem walk_expansion (B : ι → E →ₗ[ℝ] E) (σ : Vertex ι) (x : E) (k : ℕ) :
    iterateSign B σ x k = ∑ s, (walsh s σ:ℝ) • walk B x k s := by
  induction k with
  | zero =>
    simp only [iterateSign,walk]
    rw [sum_eq_single ∅]
    · simp [walsh]
    · intro s _ hs; simp [hs]
    · simp
  | succ k ih =>
    rw [iterateSign,ih,signed]
    simp only [map_sum,map_smul,walk,step,smul_sum,smul_smul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← sum_edge i]
    simp only [walsh_edge,edge_edge]

def moment (B : ι → E →ₗ[ℝ] E) (h : ι → ℝ) (x : E) (k : ℕ) :=
  ∑ σ, prob h σ * ‖iterateSign B σ x k‖^2

theorem moment_expand (B : ι → E →ₗ[ℝ] E) (h : ι → ℝ) (x : E) (k : ℕ) :
    moment B h x k = ∑ s, ∑ t, (∏ i ∈ s ∆ t, h i) * ⟪walk B x k s,walk B x k t⟫_ℝ := by
  simp only [moment,← real_inner_self_eq_norm_sq,walk_expansion,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← expectation,sum_mul]
  exact sum_congr rfl fun σ _ ↦ by rw [← walsh_mul,real_inner_comm (walk B x k s) (walk B x k t)]; ring

/-- For the arc packet the outer index labels base positions on the grid.
Only products over *distinct* shifts are tested. -/
structure Correlations (H : ℕ → ι → ℝ) (N k : ℕ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  bounded : ∀ i ∈ range N, ∀ j, |H i j| ≤ 1
  test : ∀ s : Finset ι, s.Nonempty → #s ≤ 2*k → |∑ i ∈ range N, ∏ j ∈ s, H i j| ≤ N*ε

variable {N k : ℕ} {ε : ℝ} {H : ℕ → ι → ℝ}

theorem Correlations.mass_bound (h : Correlations H N k ε) (A : Finset ι → E) (ha : level k A) :
    (∑ i ∈ range N, ∑ s, ∑ t, (∏ j ∈ s ∆ t, H i j) * ⟪A s,A t⟫_ℝ) ≤
    N * mass A + (N*ε) * (∑ s, ‖A s‖)^2 := by
  have he := h.nonneg
  have ht (s t : Finset ι) :
      (∑ i ∈ range N, ∏ j ∈ s ∆ t, H i j) * ⟪A s,A t⟫_ℝ ≤
      (if s = t then N*‖A s‖^2 else 0) + (N*ε) * (‖A s‖*‖A t‖) := by
    by_cases hs : s = t
    · subst t; simp; positivity
    rw [if_neg hs,zero_add]
    by_cases hs' : k < #s
    · simp [ha _ hs']
    by_cases ht' : k < #t
    · simp [ha _ ht']
    have hcard : #(s ∆ t) ≤ 2*k := by
      have he : s ∆ t ⊆ s ∪ t := by intro i; simp only [mem_symmDiff,mem_union]; tauto
      have := (card_le_card he).trans (card_union_le s t); omega
    have hne : (s ∆ t).Nonempty := nonempty_iff_ne_empty.mpr (mt symmDiff_eq_empty.mp hs)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (h.test _ hne hcard) (abs_real_inner_le_norm ..) (abs_nonneg _) (by positivity)
  rw [sum_comm]
  refine le_trans (b := ∑ s : Finset ι, ∑ t : Finset ι,
      ((if s = t then N*‖A s‖^2 else 0) + (N*ε) * (‖A s‖*‖A t‖))) ?_ ?_
  · refine sum_le_sum fun s _ ↦ ?_
    rw [sum_comm]
    refine sum_le_sum fun t _ ↦ ?_
    rw [← sum_mul]; exact ht s t
  · apply le_of_eq
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,mass]
    rw [← sum_mul,sq]

theorem Correlations.moment_bound (h : Correlations H N k ε) (hf : Frame B ρ) (x : E) :
    ∑ i ∈ range N, moment B (H i) x k ≤
    (N:ℝ) * ((4*k*ρ)^k + ε * (Fintype.card ι:ℝ)^(2*k)) * ‖x‖^2 := by
  simp_rw [moment_expand]
  have he := h.nonneg
  refine (h.mass_bound _ (walk_level B x k)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (walk_mass hf x k) (Nat.cast_nonneg (α := ℝ) N)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ norm_nonneg _)
    (walk_norm hf x k) 2) (by positivity : 0 ≤ N * ε)
  rw [mul_comm (2:ℕ) k,pow_mul]
  linarith only [h₁,h₂]
end
end Erdos431.Chaos
