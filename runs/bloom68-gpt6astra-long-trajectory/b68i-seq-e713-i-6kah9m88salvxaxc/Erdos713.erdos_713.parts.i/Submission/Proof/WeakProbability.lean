import Submission.Proof.WeakFinite

/-! Elementary finite probability, represented by real nonnegative masses.
The independent product law is constructed and normalized explicitly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
attribute [local instance 2000] Classical.propDecidable
namespace WeakSector

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

namespace FiniteLaw
variable {Ω ι α : Type*} [Fintype Ω] [Fintype ι] [Fintype α]

noncomputable def expect (μ : FiniteLaw Ω) (f : Ω → ℝ) : ℝ := ∑ ω, μ.mass ω * f ω
noncomputable def prob (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ :=
  μ.expect fun ω => if P ω then 1 else 0

lemma expect_nonneg (μ : FiniteLaw Ω) {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ μ.expect f :=
  sum_nonneg (fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω))

lemma expect_mono (μ : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expect f ≤ μ.expect g := sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω))

@[simp] lemma expect_const (μ : FiniteLaw Ω) (a : ℝ) : μ.expect (fun _ => a) = a := by
  simp [expect, ← sum_mul, μ.total]

lemma expect_add (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω + g ω) = μ.expect f + μ.expect g := by
  simp [expect,mul_add,sum_add_distrib]

lemma expect_sub (μ : FiniteLaw Ω) (f g : Ω → ℝ) :
    μ.expect (fun ω => f ω - g ω) = μ.expect f - μ.expect g := by
  simp [expect,mul_sub,sum_sub_distrib]

lemma expect_mul_const (μ : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.expect (fun ω => f ω * a) = μ.expect f * a := by
  simp only [expect,← mul_assoc,← sum_mul]

lemma expect_const_mul (μ : FiniteLaw Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.expect (fun ω => a * f ω) = a * μ.expect f := by
  simp only [mul_comm a, expect_mul_const]

lemma expect_sum (μ : FiniteLaw Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, μ.expect (f i) := by
  simp only [expect,mul_sum]
  exact sum_comm

lemma prob_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) : 0 ≤ μ.prob P :=
  μ.expect_nonneg (fun ω => by split_ifs <;> norm_num)

lemma prob_le_one (μ : FiniteLaw Ω) (P : Ω → Prop) : μ.prob P ≤ 1 := by
  rw [← μ.expect_const 1]
  exact μ.expect_mono (fun ω => by split_ifs <;> norm_num)

lemma prob_mono (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : μ.prob P ≤ μ.prob Q := by
  apply μ.expect_mono
  intro ω
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp_all

lemma prob_or_le (μ : FiniteLaw Ω) (P Q : Ω → Prop) :
    μ.prob (fun ω => P ω ∨ Q ω) ≤ μ.prob P + μ.prob Q := by
  unfold prob
  rw [← expect_add]
  apply μ.expect_mono
  intro ω
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp,hq]

lemma prob_complement_inside (μ : FiniteLaw Ω) (P Q : Ω → Prop) :
    μ.prob (fun ω => P ω ∧ ¬ Q ω) = μ.prob P - μ.prob (fun ω => P ω ∧ Q ω) := by
  unfold prob
  rw [← expect_sub]
  apply sum_congr rfl
  intro ω _
  by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp,hq]

/-- A version of Markov already intersected with a survival event. It is valid
even when that event has probability zero; no conditional quotient is used. -/
lemma restricted_markov (μ : FiniteLaw Ω) (P : Ω → Prop) (Y : Ω → ℝ)
    (hY : ∀ ω, 0 ≤ Y ω) (q : ℝ) :
    q * μ.prob (fun ω => P ω ∧ q ≤ Y ω) ≤
      μ.expect (fun ω => if P ω then Y ω else 0) := by
  unfold prob
  rw [← expect_const_mul]
  apply μ.expect_mono
  intro ω
  by_cases hp : P ω
  · by_cases hq : q ≤ Y ω
    · simpa [hp,hq] using hq
    · simpa [hp,hq] using hY ω
  · simp [hp]

noncomputable def independent (μ : ι → FiniteLaw α) : FiniteLaw (ι → α) where
  mass ω := ∏ i, (μ i).mass (ω i)
  nonneg ω := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum]
    simp only [(μ _).total,prod_const_one]

/-- Factorization is proved for arbitrary real coordinate functions. -/
lemma independent_expect_prod (μ : ι → FiniteLaw α) (f : ι → α → ℝ) :
    (independent μ).expect (fun ω => ∏ i, f i (ω i)) = ∏ i, (μ i).expect (f i) := by
  simp only [expect,independent,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).mass x * f i x)).symm

lemma independent_prob (μ : ι → FiniteLaw α) (I : Finset ι) (P : ι → α → Prop) :
    (independent μ).prob (fun ω => ∀ i ∈ I, P i (ω i)) = ∏ i ∈ I, (μ i).prob (P i) := by
  have ind (ω : ι → α) :
      (∏ i : ι, if i ∈ I then (if P i (ω i) then (1 : ℝ) else 0) else 1) =
      if ∀ i ∈ I, P i (ω i) then 1 else 0 := by
    by_cases h : ∀ i ∈ I, P i (ω i)
    · simp only [if_pos h]
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ I <;> simp [hi,h]
    · simp only [if_neg h]
      push_neg at h
      obtain ⟨i,hi,hp⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [hi,hp])
  have hf : (fun ω : ι → α => if ∀ i ∈ I, P i (ω i) then (1 : ℝ) else 0) =
      (fun ω => ∏ i : ι, if i ∈ I then (if P i (ω i) then (1 : ℝ) else 0) else 1) := by
    funext ω
    exact (ind ω).symm
  change (independent μ).expect _ = _
  trans (independent μ).expect (fun ω => ∏ i : ι,
    if i ∈ I then (if P i (ω i) then (1 : ℝ) else 0) else 1)
  · exact congrArg (independent μ).expect hf
  rw [independent_expect_prod μ (fun i x => if i ∈ I then (if P i x then 1 else 0) else 1)]
  have he (i : ι) : (μ i).expect (fun x => if i ∈ I then (if P i x then 1 else 0) else 1) =
      if i ∈ I then (μ i).prob (P i) else 1 := by
    by_cases hi : i ∈ I <;> simp [hi,prob]
  simp_rw [he]
  simp

lemma independent_one (μ : ι → FiniteLaw α) (i : ι) (P : α → Prop) :
    (independent μ).prob (fun ω => P (ω i)) = (μ i).prob P := by
  simpa using independent_prob μ {i} (fun _ => P)

lemma independent_two (μ : ι → FiniteLaw α) (i j : ι) (hij : i ≠ j)
    (P Q : α → Prop) :
    (independent μ).prob (fun ω => P (ω i) ∧ Q (ω j)) = (μ i).prob P * (μ j).prob Q := by
  have h := independent_prob μ {i,j} (fun k x => if k = i then P x else Q x)
  simpa [hij,Ne.symm hij] using h

/-- Constraints on distinct named physical coordinates factor exactly. -/
lemma independent_injection {κ : Type*} [Fintype κ] (μ : ι → FiniteLaw α)
    (f : κ → ι) (hf : Function.Injective f) (P : κ → α → Prop) :
    (independent μ).prob (fun ω => ∀ j, P j (ω (f j))) =
      ∏ j, (μ (f j)).prob (P j) := by
  let I := univ.image f
  let Q : ι → α → Prop := fun i x => ∀ j, f j = i → P j x
  have he : (fun ω : ι → α => ∀ i ∈ I, Q i (ω i)) =
      (fun ω => ∀ j, P j (ω (f j))) := by
    funext ω
    apply propext
    constructor
    · intro h j; exact h (f j) (mem_image_of_mem f (mem_univ j)) j rfl
    · intro h i hi j hj; subst i; exact h j
  have hQ (j : κ) : Q (f j) = P j := by
    funext x
    apply propext
    constructor
    · intro h; exact h j rfl
    · intro h k hk; exact hf hk ▸ h
  rw [← he,independent_prob]
  change (∏ i ∈ univ.image f, (μ i).prob (Q i)) = _
  rw [prod_image (fun _ _ _ _ h => hf h)]
  simp_rw [hQ]

lemma exists_expect_le (μ : FiniteLaw Ω) (f : Ω → ℝ) : ∃ ω, μ.expect f ≤ f ω := by
  have hne : Nonempty Ω := by
    by_contra hn
    have : IsEmpty Ω := not_nonempty_iff.1 hn
    have h := μ.total
    simp at h
  letI := hne
  obtain ⟨ω,hω,hm⟩ := exists_max_image (univ : Finset Ω) f univ_nonempty
  refine ⟨ω,?_⟩
  rw [← μ.expect_const (f ω)]
  exact μ.expect_mono (fun x => hm x (mem_univ x))

/-- A lower probability bound from a positive mean and a deterministic cap. -/
lemma prob_large_of_mean (μ : FiniteLaw Ω) (f : Ω → ℝ) (a M : ℝ)
    (ha : 0 ≤ a) (hM : 0 < M) (hmean : a ≤ μ.expect f) (hcap : ∀ ω, f ω ≤ M) :
    a/(2*M) ≤ μ.prob (fun ω => a/2 ≤ f ω) := by
  have hf : μ.expect f ≤ a/2 + M * μ.prob (fun ω => a/2 ≤ f ω) := by
    rw [prob,← expect_const_mul,← expect_const μ (a/2),← expect_add]
    apply μ.expect_mono
    intro ω
    simp only [expect_const]
    by_cases h : a/2 ≤ f ω
    · simp only [if_pos h,mul_one]
      linarith [hcap ω]
    · simp only [if_neg h,mul_zero,add_zero]
      exact le_of_lt (lt_of_not_ge h)
  apply (div_le_iff₀ (by positivity : 0 < 2*M)).2
  nlinarith

noncomputable def point (a : α) : FiniteLaw α where
  mass x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  total := by simp

noncomputable def uniform (s : Finset α) (hs : s.Nonempty) : FiniteLaw α where
  mass x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  total := by
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr hs)
    simp [hc]

lemma uniform_prob (s : Finset α) (hs : s.Nonempty) (P : α → Prop) :
    (uniform s hs).prob P = ((s.filter P).card : ℝ) / s.card := by
  simp only [prob,expect,uniform]
  have he (x : α) : (if x ∈ s then (s.card : ℝ)⁻¹ else 0) * (if P x then 1 else 0) =
      if x ∈ s ∧ P x then (s.card : ℝ)⁻¹ else 0 := by
    by_cases hx : x ∈ s <;> by_cases hp : P x <;> simp [hx,hp]
  simp_rw [he]
  simp [← mem_filter,div_eq_mul_inv]

noncomputable def bernoulli (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FiniteLaw Bool where
  mass x := if x then p else 1-p
  nonneg x := by cases x <;> simp_all
  total := by simp

@[simp] lemma bernoulli_true (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p h0 h1).prob (· = true) = p := by simp [prob,expect,bernoulli,Fintype.sum_bool]

end FiniteLaw
end WeakSector
