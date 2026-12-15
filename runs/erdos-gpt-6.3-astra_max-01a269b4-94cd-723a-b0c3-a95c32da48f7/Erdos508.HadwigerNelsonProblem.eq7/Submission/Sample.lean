import Submission.Process

/-! # Second moments of the empirical frequencies in a finite sample -/

namespace Erdos508.Average
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

abbrev Label := Fin 5
abbrev Index := ℕ × ℕ × ℕ
abbrev SampleSpace := Index → Label

structure Observation (c : ℂ → ℝ) (b : Index → ℂ) where
  μ : Measure SampleSpace
  prob : IsProbabilityMeasure μ
  agree : ∀ i j, (∫ ω, if ω i = ω j then (1 : ℝ) else 0 ∂μ) = c (b j - b i)

attribute [instance] Observation.prob

namespace Observation
variable {c : ℂ → ℝ} {b : Index → ℂ} (A : Observation c b)
  {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def freq (x : I → Index) (ω : SampleSpace) (k : Label) :=
  𝔼 i, if ω (x i) = k then (1:ℝ) else 0

def joint (x : I → Index) (y : J → Index) (ω : SampleSpace) := ∑ k, freq x ω k * freq y ω k

def deviation (x : I → Index) (y : J → Index) (ω : SampleSpace) :=
  ∑ k, (freq x ω k - freq y ω k)^2

omit [Nonempty I] in
lemma freq_nonneg (x : I → Index) (ω : SampleSpace) (k : Label) : 0 ≤ freq x ω k :=
  expect_nonneg fun _ _ => by split <;> norm_num

lemma mass (x : I → Index) (ω : SampleSpace) : ∑ k, freq x ω k = 1 := by
  unfold freq
  rw [← expect_sum_comm]
  simp

omit [Nonempty I] in
lemma cont (x : I → Index) (k : Label) : Continuous fun ω => freq x ω k := by
  simp only [freq,Fintype.expect_eq_sum_div_card]
  have e (i : I) : Continuous fun ω : SampleSpace => if ω (x i) = k then (1:ℝ) else 0 :=
    (continuous_of_discreteTopology (f := fun t : Label => if t = k then (1:ℝ) else 0)).comp
      (continuous_apply (x i))
  exact (continuous_finsetSum _ (fun i _ => e i)).div_const _

omit [Nonempty I] [Nonempty J] in
lemma cont_joint (x : I → Index) (y : J → Index) : Continuous (joint x y) :=
  continuous_finsetSum _ (fun k _ => (cont x k).mul (cont y k))

omit [Nonempty I] [Nonempty J] in
lemma cont_dev (x : I → Index) (y : J → Index) : Continuous (deviation x y) :=
  continuous_finsetSum _ (fun k _ => ((cont x k).sub (cont y k)).pow 2)

omit [Nonempty I] [Nonempty J] in
lemma joint_eq (x : I → Index) (y : J → Index) (ω : SampleSpace) :
    joint x y ω = 𝔼 i, 𝔼 j, if ω (x i) = ω (y j) then (1:ℝ) else 0 := by
  simp only [joint,freq,expect_mul]
  simp_rw [mul_expect]
  rw [← expect_sum_comm]
  apply congrArg (univ.expect : (I → ℝ) → ℝ)
  funext i
  rw [← expect_sum_comm]
  apply congrArg (univ.expect : (J → ℝ) → ℝ)
  funext j
  simp [mul_ite]

lemma int {f : SampleSpace → ℝ} (h : Continuous f) : Integrable f A.μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Nonempty I] in
lemma int_av {f : I → SampleSpace → ℝ} (h : ∀ i, Continuous (f i)) :
    (∫ ω, (𝔼 i, f i ω) ∂A.μ) = 𝔼 i, (∫ ω, f i ω ∂A.μ) := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ => A.int (h i))]

def moment (c : ℂ → ℝ) (b : Index → ℂ) (x : I → Index) (y : J → Index) :=
  𝔼 i, 𝔼 j, c (b (y j) - b (x i))

omit [Nonempty I] [Nonempty J] in
lemma int_joint (x : I → Index) (y : J → Index) :
    (∫ ω, joint x y ω ∂A.μ) = moment c b x y := by
  have e (i j) : Continuous fun ω : SampleSpace => if ω (x i) = ω (y j) then (1:ℝ) else 0 :=
    (continuous_of_discreteTopology (f := fun t : Label × Label => if t.1 = t.2 then (1:ℝ) else 0)).comp
      (f := fun ω : SampleSpace => (ω (x i),ω (y j)))
      ((continuous_apply (x i)).prodMk (continuous_apply (y j)))
  have f (i) : Continuous (fun ω : SampleSpace => 𝔼 j, if ω (x i) = ω (y j) then (1:ℝ) else 0) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ (fun j _ => e i j)).div_const _
  simp_rw [joint_eq,A.int_av f,A.int_av (e _),A.agree]
  rfl

omit [Nonempty I] [Nonempty J] in
lemma int_dev (x : I → Index) (y : J → Index) :
    (∫ ω, deviation x y ω ∂A.μ) = moment c b x x + moment c b y y - 2 * moment c b x y := by
  have e (ω) : deviation x y ω = joint x x ω + joint y y ω - 2 * joint x y ω := by
    unfold deviation joint
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp_rw [e]
  have it (x : I → Index) (y : J → Index) := A.int (cont_joint x y)
  have hab : Integrable (fun ω => joint x x ω + joint y y ω) A.μ :=
    (A.int (cont_joint x x)).add (A.int (cont_joint y y))
  rw [integral_sub hab ((it x y).const_mul 2),
    integral_const_mul,integral_add (A.int (cont_joint x x)) (A.int (cont_joint y y)),
    A.int_joint,A.int_joint,A.int_joint]

end Observation
end
end Erdos508.Average
