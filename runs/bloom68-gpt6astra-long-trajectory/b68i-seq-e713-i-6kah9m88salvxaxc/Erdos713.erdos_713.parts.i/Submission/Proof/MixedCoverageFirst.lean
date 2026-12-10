import Submission.Proof.MixedCoverageMoments

/-! Exact physical first-coordinate and conditional two-centre probabilities. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype
variable {V : Type*} [Fintype V]

lemma coeff_eq_cell (T K B : SimpleGraph V) (role : V → Fin 4) (p A z b : V) :
    coeff T K B role p A z b = if Cell T K B p A b z ∧ Roles role p A b z then
      1/((pool T K B p A z).card:ℝ) else 0 := by
  unfold coeff kernel Cell
  split_ifs <;> simp_all

lemma centre_mass (T K B : SimpleGraph V) (p A z b : V) (hb : b ∈ pool T K B p A z) :
    (centreLaw T K B p A z).mass b = 1/((pool T K B p A z).card:ℝ) := by
  have he : (pool T K B p A z).Nonempty := ⟨b,hb⟩
  simp [centreLaw,he,FiniteLaw.uniform,hb,one_div]

lemma step_pair_values (T K B : SimpleGraph V) (p A A' z b b' : V) (hne : A ≠ A') :
    (stepLaw T K B p).prob (fun s => s.1=z ∧ s.2 A=b ∧ s.2 A'=b') =
      (neighborLaw K p).mass z * ((centreLaw T K B p A z).mass b * (centreLaw T K B p A' z).mass b') := by
  rw [stepLaw,FiniteLaw.joint_point (neighborLaw K p)
    (fun z => FiniteLaw.independent (fun A => centreLaw T K B p A z)) z
    (fun f => f A=b ∧ f A'=b')]
  rw [FiniteLaw.independent_two _ A A' hne (fun x => x=b) (fun x => x=b'),
    FiniteLaw.prob_eq_mass,FiniteLaw.prob_eq_mass]

lemma step_same_probability (T K B : SimpleGraph V) (role : V → Fin 4) (p A A' z b : V) (hne : A ≠ A') :
    (stepLaw T K B p).prob (fun s => (Success T K B role p A s ∧ s.1=z ∧ s.2 A=b) ∧
      (Success T K B role p A' s ∧ s.1=z ∧ s.2 A'=b)) =
      coeff T K B role p A z b * coeff T K B role p A' z b / (K.degree p:ℝ) := by
  let E := Cell T K B p A b z ∧ Roles role p A b z
  let E' := Cell T K B p A' b z ∧ Roles role p A' b z
  have he : (fun s : Step V => (Success T K B role p A s ∧ s.1=z ∧ s.2 A=b) ∧
      (Success T K B role p A' s ∧ s.1=z ∧ s.2 A'=b)) =
      (fun s => (E ∧ E') ∧ (s.1=z ∧ s.2 A=b ∧ s.2 A'=b)) := by
    funext s
    apply propext
    constructor
    · rintro ⟨⟨h,hz,hb⟩,⟨h',_,hb'⟩⟩
      exact ⟨⟨by simpa only [Success,hz,hb] using h,by simpa only [Success,hz,hb'] using h'⟩,hz,hb,hb'⟩
    · rintro ⟨⟨h,h'⟩,hz,hb,hb'⟩
      exact ⟨⟨by simpa only [Success,hz,hb] using h,hz,hb⟩,⟨by simpa only [Success,hz,hb'] using h',hz,hb'⟩⟩
  rw [he,FiniteLaw.prob_and_const,coeff_eq_cell,coeff_eq_cell]
  by_cases hE : E <;> by_cases hE' : E'
  all_goals dsimp only [E,E'] at hE hE' ⊢
  · simp only [hE,hE',and_self,if_true]
    rw [step_pair_values _ _ _ _ _ _ _ _ _ hne,neighbor_mass K p z hE.1.2.1,
      centre_mass _ _ _ _ _ _ _ hE.1.2.2.2,centre_mass _ _ _ _ _ _ _ hE'.1.2.2.2]
    ring
  · simp [hE,hE']
  · simp [hE,hE']
  · simp [hE,hE']

def First (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) (p A z b : V) : Prop :=
  Success T K B role p A (w (p,0)) ∧ middle w p 0=z ∧ centre w p A 0=b

lemma First.data {T K B : SimpleGraph V} {role : V → Fin 4} {w : Sample V} {p A z b : V}
    (h : First T K B role w p A z b) : Cell T K B p A b z ∧ Roles role p A b z := by
  have he : (w (p,0)).1=z := h.2.1
  have hb : (w (p,0)).2 A=b := h.2.2
  simpa only [Success,he,hb] using h.1

lemma first_probability (T K B : SimpleGraph V) (role : V → Fin 4) (p A z b : V) :
    (sampleLaw T K B).prob (fun w => First T K B role w p A z b) = coeff T K B role p A z b/(K.degree p:ℝ) := by
  unfold sampleLaw First middle centre
  rw [FiniteLaw.independent_one _ (p,0)
    (fun s => Success T K B role p A s ∧ s.1=z ∧ s.2 A=b)]
  exact step_point _ _ _ _ _ _ _ _

lemma first_same_probability (T K B : SimpleGraph V) (role : V → Fin 4) (p A A' z b : V) (hne : A ≠ A') :
    (sampleLaw T K B).prob (fun w => First T K B role w p A z b ∧ First T K B role w p A' z b) =
      coeff T K B role p A z b*coeff T K B role p A' z b/(K.degree p:ℝ) := by
  unfold sampleLaw First middle centre
  rw [FiniteLaw.independent_one _ (p,0)
    (fun s => (Success T K B role p A s ∧ s.1=z ∧ s.2 A=b) ∧
      (Success T K B role p A' s ∧ s.1=z ∧ s.2 A'=b))]
  exact step_same_probability _ _ _ _ _ _ _ _ _ hne

lemma first_different_probability (T K B : SimpleGraph V) (role : V → Fin 4)
    (p p' A A' z z' b : V) (hne : p ≠ p') :
    (sampleLaw T K B).prob (fun w => First T K B role w p A z b ∧ First T K B role w p' A' z' b) =
      (coeff T K B role p A z b/(K.degree p:ℝ))*(coeff T K B role p' A' z' b/(K.degree p':ℝ)) := by
  have hidx : (p,(0:Fin SingleWeak.middleCount)) ≠ (p',0) := fun h => hne (congrArg Prod.fst h)
  unfold sampleLaw First middle centre
  rw [FiniteLaw.independent_two _ (p,0) (p',0) hidx
    (fun s => Success T K B role p A s ∧ s.1=z ∧ s.2 A=b)
    (fun s => Success T K B role p' A' s ∧ s.1=z' ∧ s.2 A'=b),step_point,step_point]

lemma middle_different_probability (T K B : SimpleGraph V) (p p' z : V) (hne : p ≠ p')
    (hp : K.Adj p z) (hp' : K.Adj p' z) :
    (sampleLaw T K B).prob (fun w => middle w p 0=z ∧ middle w p' 0=z) =
      (1/(K.degree p:ℝ))*(1/(K.degree p':ℝ)) := by
  have hidx : (p,(0:Fin SingleWeak.middleCount)) ≠ (p',0) := fun h => hne (congrArg Prod.fst h)
  unfold sampleLaw middle
  rw [FiniteLaw.independent_two (fun i : V × Fin SingleWeak.middleCount => stepLaw T K B i.1)
    (p,0) (p',0) hidx (fun s : Step V => s.1=z) (fun s : Step V => s.1=z),
    step_middle_prob,step_middle_prob,neighbor_mass _ _ _ hp,neighbor_mass _ _ _ hp']

end MixedCoverage
