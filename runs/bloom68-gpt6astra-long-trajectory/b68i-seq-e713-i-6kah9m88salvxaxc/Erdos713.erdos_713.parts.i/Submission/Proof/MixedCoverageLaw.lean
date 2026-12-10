import Submission.Proof.MixedCoverageBasics
import Submission.Proof.CoverageLaw

/-! The uncolored finite conditional-product law uses the ENTIRE gated pool.
The role predicate is defined only after centreLaw, stepLaw and sampleLaw. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
attribute [local instance 2000] Classical.propDecidable
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

/-- Failure in an empty row uses p, which can never pass pool membership. -/
noncomputable def centreLaw (T K B : SimpleGraph V) (p A z : V) : FiniteLaw V :=
  if h : (pool T K B p A z).Nonempty then FiniteLaw.uniform (pool T K B p A z) h
  else FiniteLaw.point p

lemma centreLaw_eligible (T K B : SimpleGraph V) (p A z c : V) :
    (centreLaw T K B p A z).prob (fun b => b ∈ pool T K B p A z ∧ b=c) = kernel T K B A z p c := by
  by_cases h : (pool T K B p A z).Nonempty
  · rw [centreLaw,dif_pos h,FiniteLaw.uniform_prob]
    by_cases hc : c ∈ pool T K B p A z
    · have he : ((pool T K B p A z).filter fun b => b ∈ pool T K B p A z ∧ b=c) = {c} := by ext b; simp only [mem_filter,mem_singleton]; constructor; tauto; rintro rfl; exact ⟨hc,hc,rfl⟩
      simp only [he,kernel,if_pos hc,card_singleton,Nat.cast_one]
    · have he : ((pool T K B p A z).filter fun b => b ∈ pool T K B p A z ∧ b=c) = ∅ := by ext b; simp only [mem_filter,notMem_empty,iff_false]; rintro ⟨hb,_,rfl⟩; exact hc hb
      simp only [he,kernel,if_neg hc,card_empty,Nat.cast_zero,zero_div]
  · have he := not_nonempty_iff_eq_empty.mp h
    simp [centreLaw,h,he,kernel,FiniteLaw.prob]

abbrev Step (V : Type*) := V × (V → V)
abbrev Sample (V : Type*) := V × Fin SingleWeak.middleCount → Step V
noncomputable abbrev sampleFintype (V : Type*) [Fintype V] : Fintype (Sample V) :=
  @Pi.instFintype (V × Fin SingleWeak.middleCount) (fun _ => Step V)
    (fun a b => Classical.propDecidable (a=b)) inferInstance (fun _ => inferInstance)
attribute [local instance 2000] sampleFintype

noncomputable def stepLaw (T K B : SimpleGraph V) (p : V) : FiniteLaw (Step V) :=
  (neighborLaw K p).joint (fun z => FiniteLaw.independent (fun A => centreLaw T K B p A z))
noncomputable def sampleLaw (T K B : SimpleGraph V) : FiniteLaw (Sample V) :=
  FiniteLaw.independent (fun i : V × Fin SingleWeak.middleCount => stepLaw T K B i.1)

def middle (w : Sample V) (p : V) (i : Fin SingleWeak.middleCount) : V := (w (p,i)).1
def centre (w : Sample V) (p A : V) (i : Fin SingleWeak.middleCount) : V := (w (p,i)).2 A

def Roles (role : V → Fin 4) (p A c z : V) : Prop :=
  role p = 0 ∧ role A = 2 ∧ role c = 1 ∧ role z = 3

def Success (T K B : SimpleGraph V) (role : V → Fin 4) (p A : V) (s : Step V) : Prop :=
  Cell T K B p A (s.2 A) s.1 ∧ Roles role p A (s.2 A) s.1

noncomputable def coeff (T K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) : ℝ :=
  if K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z then kernel T K B A z p c else 0

lemma coeff_nonneg (T K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    0 ≤ coeff T K B role p A z c := by
  unfold coeff; split_ifs; exact kernel_nonneg _ _ _ _ _ _ _; norm_num
lemma coeff_le_kernel (T K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    coeff T K B role p A z c ≤ kernel T K B A z p c := by
  unfold coeff; split_ifs; exact le_rfl; exact kernel_nonneg _ _ _ _ _ _ _
lemma coeff_le_one (T K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    coeff T K B role p A z c ≤ 1 := (coeff_le_kernel _ _ _ _ _ _ _ _).trans (kernel_le_one _ _ _ _ _ _ _)
lemma coeff_support {T K B : SimpleGraph V} {role : V → Fin 4} {p A z c : V}
    (h : coeff T K B role p A z c ≠ 0) : Cell T K B p A c z ∧ Roles role p A c z := by
  unfold coeff at h
  split_ifs at h with hg
  · have hc : c ∈ pool T K B p A z := by
      by_contra hn; exact h (by simp [kernel,hn])
    exact ⟨⟨hg.1,hg.2.1,hg.2.2.1,hc⟩,hg.2.2.2⟩
  · contradiction
lemma coeff_sum_le (T K B : SimpleGraph V) (role : V → Fin 4) (p A z : V) :
    (∑ c, coeff T K B role p A z c) ≤ 1 :=
  (sum_le_sum (fun c _ => coeff_le_kernel _ _ _ _ _ _ _ c)).trans (kernel_row_le _ _ _ _ _ _)

lemma neighbor_mass (K : SimpleGraph V) (p z : V) (hz : K.Adj p z) :
    (neighborLaw K p).mass z = 1/(K.degree p:ℝ) := by
  have hN : (K.neighborFinset p).Nonempty := ⟨z,by simpa using hz⟩
  simp [neighborLaw,hN,FiniteLaw.uniform,hz,one_div]

lemma step_point (T K B : SimpleGraph V) (role : V → Fin 4) (p A z c : V) :
    (stepLaw T K B p).prob (fun s => Success T K B role p A s ∧ s.1=z ∧ s.2 A=c) =
      coeff T K B role p A z c / (K.degree p:ℝ) := by
  have he : (fun s : Step V => Success T K B role p A s ∧ s.1=z ∧ s.2 A=c) =
      (fun s => s.1=z ∧ (K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z) ∧
        s.2 A ∈ pool T K B p A z ∧ s.2 A=c) := by
    funext s
    apply propext
    constructor
    · rintro ⟨⟨⟨h1,h2,h3,h4⟩,hr⟩,hz,hc⟩
      subst z; subst c; exact ⟨rfl,⟨h1,h2,h3,hr⟩,h4,rfl⟩
    · rintro ⟨hz,⟨h1,h2,h3,hr⟩,h4,hc⟩
      subst z; subst c; exact ⟨⟨⟨h1,h2,h3,h4⟩,hr⟩,rfl,rfl⟩
  rw [he,stepLaw,FiniteLaw.joint_point (neighborLaw K p)
    (fun z => FiniteLaw.independent (fun A => centreLaw T K B p A z)) z
    (fun f => (K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z) ∧
      f A ∈ pool T K B p A z ∧ f A=c),FiniteLaw.prob_and_const]
  by_cases hg : K.Adj p A ∧ K.Adj p z ∧ A ≠ z ∧ Roles role p A c z
  · rw [if_pos hg,FiniteLaw.independent_one (fun A => centreLaw T K B p A z) A
      (fun b => b ∈ pool T K B p A z ∧ b=c),centreLaw_eligible,neighbor_mass K p z hg.2.1]
    simp [coeff,hg]; ring
  · simp [coeff,hg]

noncomputable def probability (T K B : SimpleGraph V) (role : V → Fin 4) (p A : V) : ℝ :=
  (stepLaw T K B p).prob (Success T K B role p A)

lemma probability_sum (T K B : SimpleGraph V) (role : V → Fin 4) (p A : V) :
    probability T K B role p A = ∑ z, ∑ c, coeff T K B role p A z c / (K.degree p:ℝ) := by
  simp_rw [← step_point]
  rw [show (∑ z, ∑ c, (stepLaw T K B p).prob (fun s => Success T K B role p A s ∧ s.1=z ∧ s.2 A=c)) =
      (∑ z, ∑ c, (stepLaw T K B p).prob (fun s => (Success T K B role p A s ∧ s.1=z) ∧ s.2 A=c)) by simp only [and_assoc]]
  simp_rw [FiniteLaw.sum_prob_values]
  rfl

end MixedCoverage
