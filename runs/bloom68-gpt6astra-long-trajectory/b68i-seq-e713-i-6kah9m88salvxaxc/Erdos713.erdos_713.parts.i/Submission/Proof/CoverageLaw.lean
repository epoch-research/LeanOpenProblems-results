import Submission.Proof.CoverageBasics

/-! Explicit finite conditional sampling, normalized by the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
attribute [local instance 2000] Classical.propDecidable
namespace WeakSector.FiniteLaw
variable {Ω α β ι : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype ι]

noncomputable def joint (μ : FiniteLaw α) (ν : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass w := μ.mass w.1 * (ν w.1).mass w.2
  nonneg w := mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,(ν _).total,mul_one,μ.total]

lemma joint_expect (μ : FiniteLaw α) (ν : α → FiniteLaw β) (f : α × β → ℝ) :
    (joint μ ν).expect f = μ.expect (fun a => (ν a).expect (fun b => f (a,b))) := by
  simp only [expect,joint,Fintype.sum_prod_type,mul_sum,mul_assoc]

lemma joint_prob (μ : FiniteLaw α) (ν : α → FiniteLaw β) (P : α × β → Prop) :
    (joint μ ν).prob P = μ.expect (fun a => (ν a).prob (fun b => P (a,b))) :=
  joint_expect μ ν _

lemma prob_and_const (μ : FiniteLaw Ω) (P : Prop) (Q : Ω → Prop) :
    μ.prob (fun w => P ∧ Q w) = if P then μ.prob Q else 0 := by
  by_cases h : P <;> simp [prob,h]

lemma expect_congr (μ : FiniteLaw Ω) {f g : Ω → ℝ} (h : ∀ w, f w = g w) :
    μ.expect f = μ.expect g := by congr 1; funext w; exact h w

lemma expect_by_value (μ : FiniteLaw Ω) (g : Ω → α) (f : α → ℝ) :
    μ.expect (fun w => f (g w)) = ∑ a, μ.prob (fun w => g w = a) * f a := by
  simp only [prob,expect,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp [mul_assoc,← mul_sum]

lemma independent_expect_one (μ : ι → FiniteLaw α) (i : ι) (f : α → ℝ) :
    (independent μ).expect (fun w => f (w i)) = (μ i).expect f := by
  calc
    _ = ∑ a, (independent μ).prob (fun w => w i = a)*f a := expect_by_value _ _ _
    _ = ∑ a, (μ i).prob (fun w => w=a)*f a := by
      apply sum_congr rfl
      intro a _
      rw [independent_one μ i (fun w => w=a)]
    _ = _ := (expect_by_value (μ i) id f).symm

lemma uniform_expect (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    (uniform S hS).expect f = (∑ a ∈ S, f a)/(S.card:ℝ) := by
  simp [expect,uniform,ite_mul,sum_ite_irrel,← sum_filter,div_eq_mul_inv,mul_comm,← sum_mul]

lemma prob_eq_mass (μ : FiniteLaw α) (a : α) : μ.prob (fun x => x=a) = μ.mass a := by
  simp [prob,expect,mul_ite]

lemma joint_point (μ : FiniteLaw α) (ν : α → FiniteLaw β) (a : α) (P : β → Prop) :
    (joint μ ν).prob (fun w => w.1=a ∧ P w.2) = μ.mass a * (ν a).prob P := by
  rw [joint_prob]
  simp_rw [prob_and_const]
  simp [expect,mul_ite]

lemma prob_eq_false (μ : FiniteLaw Ω) (P : Ω → Prop) (h : ∀ w, ¬P w) : μ.prob P = 0 := by
  simp [prob,h]

lemma sum_prob_values (μ : FiniteLaw Ω) (P : Ω → Prop) (f : Ω → α) :
    (∑ a, μ.prob (fun w => P w ∧ f w = a)) = μ.prob P := by
  simp only [prob,expect]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : P w <;> simp [h,mul_ite]

end WeakSector.FiniteLaw

namespace Coverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

/-- Failure in an empty row uses p, which can never pass pool membership. -/
noncomputable def centreLaw (K B : SimpleGraph V) (p A z : V) : FiniteLaw V :=
  if h : (pool K B p A z).Nonempty then FiniteLaw.uniform (pool K B p A z) h
  else FiniteLaw.point p

lemma centreLaw_eligible (K B : SimpleGraph V) (p A z c : V) :
    (centreLaw K B p A z).prob (fun b => b ∈ pool K B p A z ∧ b=c) = kernel K B A z p c := by
  by_cases h : (pool K B p A z).Nonempty
  · rw [centreLaw,dif_pos h,FiniteLaw.uniform_prob]
    by_cases hc : c ∈ pool K B p A z
    · have he : ((pool K B p A z).filter fun b => b ∈ pool K B p A z ∧ b=c) = {c} := by ext b; simp only [mem_filter,mem_singleton]; constructor; tauto; rintro rfl; exact ⟨hc,hc,rfl⟩
      simp only [he,kernel,if_pos hc,card_singleton,Nat.cast_one]
    · have he : ((pool K B p A z).filter fun b => b ∈ pool K B p A z ∧ b=c) = ∅ := by ext b; simp only [mem_filter,notMem_empty,iff_false]; rintro ⟨hb,_,rfl⟩; exact hc hb
      simp only [he,kernel,if_neg hc,card_empty,Nat.cast_zero,zero_div]
  · have he := not_nonempty_iff_eq_empty.mp h
    simp [centreLaw,h,he,kernel,FiniteLaw.prob]

abbrev Step (V : Type*) := V × (V → V)
abbrev Sample (V : Type*) := V × Fin SingleWeak.middleCount → Step V
noncomputable abbrev sampleFintype (V : Type*) [Fintype V] : Fintype (Sample V) :=
  @Pi.instFintype (V × Fin SingleWeak.middleCount) (fun _ => Step V)
    (fun a b => Classical.propDecidable (a=b)) inferInstance (fun _ => inferInstance)
attribute [local instance 2000] sampleFintype

noncomputable def stepLaw (K B : SimpleGraph V) (p : V) : FiniteLaw (Step V) :=
  (neighborLaw K p).joint (fun z => FiniteLaw.independent (fun A => centreLaw K B p A z))
noncomputable def sampleLaw (K B : SimpleGraph V) : FiniteLaw (Sample V) :=
  FiniteLaw.independent (fun i : V × Fin SingleWeak.middleCount => stepLaw K B i.1)

def middle (w : Sample V) (p : V) (i : Fin SingleWeak.middleCount) : V := (w (p,i)).1
def centre (w : Sample V) (p A : V) (i : Fin SingleWeak.middleCount) : V := (w (p,i)).2 A

def Roles (role : V → Fin 4) (p A c z : V) : Prop :=
  role p = 0 ∧ role A = 2 ∧ role c = 1 ∧ role z = 3

def Success (K B : SimpleGraph V) (role : V → Fin 4) (p A : V) (s : Step V) : Prop :=
  Cell K B p A (s.2 A) s.1 ∧ Roles role p A (s.2 A) s.1

noncomputable def coeff (K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) : ℝ :=
  if K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z then kernel K B A z p c else 0

lemma coeff_nonneg (K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    0 ≤ coeff K B role p A z c := by
  unfold coeff; split_ifs; exact kernel_nonneg _ _ _ _ _ _; norm_num
lemma coeff_le_kernel (K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    coeff K B role p A z c ≤ kernel K B A z p c := by
  unfold coeff; split_ifs; exact le_rfl; exact kernel_nonneg _ _ _ _ _ _
lemma coeff_le_one (K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    coeff K B role p A z c ≤ 1 := (coeff_le_kernel _ _ _ _ _ _ _).trans (kernel_le_one _ _ _ _ _ _)
lemma coeff_support {K B : SimpleGraph V} {role : V → Fin 4} {p A z c : V}
    (h : coeff K B role p A z c ≠ 0) : Cell K B p A c z ∧ Roles role p A c z := by
  unfold coeff at h
  split_ifs at h with hg
  · have hc : c ∈ pool K B p A z := by
      by_contra hn; exact h (by simp [kernel,hn])
    exact ⟨⟨hg.1,hg.2.1,hg.2.2.1,hc⟩,hg.2.2.2⟩
  · contradiction
lemma coeff_sum_le (K B : SimpleGraph V) (role : V → Fin 4) (p A z : V) :
    (∑ c, coeff K B role p A z c) ≤ 1 :=
  (sum_le_sum (fun c _ => coeff_le_kernel _ _ _ _ _ _ c)).trans (kernel_row_le _ _ _ _ _)

lemma neighbor_mass (K : SimpleGraph V) (p z : V) (hz : K.Adj p z) :
    (neighborLaw K p).mass z = 1/(K.degree p:ℝ) := by
  have hN : (K.neighborFinset p).Nonempty := ⟨z,by simpa using hz⟩
  simp [neighborLaw,hN,FiniteLaw.uniform,hz,one_div]

lemma step_point (K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    (stepLaw K B p).prob (fun s => Success K B role p A s ∧ s.1=z ∧ s.2 A=c) =
      coeff K B role p A z c / (K.degree p:ℝ) := by
  have he : (fun s : Step V => Success K B role p A s ∧ s.1=z ∧ s.2 A=c) =
      (fun s => s.1=z ∧ (K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z) ∧
        s.2 A ∈ pool K B p A z ∧ s.2 A=c) := by
    funext s
    apply propext
    constructor
    · rintro ⟨⟨⟨h1,h2,h3,h4⟩,hr⟩,hz,hc⟩
      subst z; subst c; exact ⟨rfl,⟨h1,h2,h3,hr⟩,h4,rfl⟩
    · rintro ⟨hz,⟨h1,h2,h3,hr⟩,h4,hc⟩
      subst z; subst c; exact ⟨⟨⟨h1,h2,h3,h4⟩,hr⟩,rfl,rfl⟩
  rw [he,stepLaw,FiniteLaw.joint_point (neighborLaw K p)
    (fun z => FiniteLaw.independent (fun A => centreLaw K B p A z)) z
    (fun f => (K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z) ∧
      f A ∈ pool K B p A z ∧ f A=c),FiniteLaw.prob_and_const]
  by_cases hg : K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z
  · rw [if_pos hg,FiniteLaw.independent_one (fun A => centreLaw K B p A z) A
      (fun b => b ∈ pool K B p A z ∧ b=c),centreLaw_eligible,neighbor_mass K p z hg.2.1]
    simp [coeff,hg]; ring
  · simp [coeff,hg]

noncomputable def probability (K B : SimpleGraph V) (role : V → Fin 4) (p A : V) : ℝ :=
  (stepLaw K B p).prob (Success K B role p A)

lemma probability_sum (K B : SimpleGraph V) (role : V → Fin 4) (p A : V) :
    probability K B role p A = ∑ z, ∑ c, coeff K B role p A z c / (K.degree p:ℝ) := by
  simp_rw [← step_point]
  rw [show (∑ z, ∑ c, (stepLaw K B p).prob (fun s => Success K B role p A s ∧ s.1=z ∧ s.2 A=c)) =
      (∑ z, ∑ c, (stepLaw K B p).prob (fun s => (Success K B role p A s ∧ s.1=z) ∧ s.2 A=c)) by simp only [and_assoc]]
  simp_rw [FiniteLaw.sum_prob_values]
  rfl

end Coverage
