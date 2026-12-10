import Submission.Proof.MixedCoverageRoles

/-! The actual 482 independent anchor experiments. Centres on distinct outer
edges are independent CONDITIONAL on the shared middle; different anchor/index
experiments are independent outright. Both list injectivities are checked. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
attribute [local instance 2000] Classical.propDecidable
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

lemma step_centre_prob (T K B : SimpleGraph V) (role : V → Fin 4) (p A b : V) :
    (stepLaw T K B p).prob (fun s => Success T K B role p A s ∧ s.2 A=b) =
      ∑ z, coeff T K B role p A z b / (K.degree p:ℝ) := by
  simp_rw [← step_point]
  simpa only [and_assoc,and_left_comm,and_comm] using
    (FiniteLaw.sum_prob_values (stepLaw T K B p)
      (fun s => Success T K B role p A s ∧ s.2 A=b) Prod.fst).symm


lemma step_centre_cap (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4)
    (U : ℝ) (hU : 0 ≤ U)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset : Set (Sym2 V)) U)
    (p A b : V) :
    (stepLaw T K B p).prob (fun s => Success T K B role p A s ∧ s.2 A=b) ≤
      U/(K.degree p:ℝ) := by
  rw [step_centre_prob,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hpos : ∃ z, coeff T K B role p A z b ≠ 0
  · obtain ⟨z,hz⟩ := hpos
    have hi := (coeff_support hz).1
    have hb := pool_data T K B hTK p A z b hi.2.2.2
    have hpb : (codeg K p b:ℝ) ≤ U := hcap p b hb.2.2.1.symm (by simpa using hb.2.2.2)
    calc
      _ ≤ ∑ z : V, if z ∈ K.neighborFinset p ∩ K.neighborFinset b then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro z _
        by_cases h : coeff T K B role p A z b = 0
        · rw [h]; split_ifs <;> norm_num
        · have hd := (coeff_support h).1
          have hz := pool_data T K B hTK p A z b hd.2.2.2
          have hm : z ∈ K.neighborFinset p ∩ K.neighborFinset b := by simp [hd.2.1,hz.2.1.symm]
          simp only [mem_filter,mem_univ,true_and] at *
          rw [if_pos hm]
          exact coeff_le_one _ _ _ _ _ _ _ _
      _ = (codeg K p b:ℝ) := by simp only [sum_boole,filter_mem_eq_inter,univ_inter,codeg]
      _ ≤ _ := hpb
  · have hz (z : V) : coeff T K B role p A z b = 0 := by by_contra h; exact hpos ⟨z,h⟩
    simp only [hz,sum_const_zero]; exact hU

lemma step_middle_prob (T K B : SimpleGraph V) (p z : V) :
    (stepLaw T K B p).prob (fun s => s.1=z) = (neighborLaw K p).mass z := by
  rw [stepLaw,FiniteLaw.joint_prob]
  have hconst (x : V) :
      (FiniteLaw.independent fun A => centreLaw T K B p A x).prob (fun _ => x=z) = if x=z then 1 else 0 := by
    simp [FiniteLaw.prob]
  simp_rw [hconst]
  exact FiniteLaw.prob_eq_mass _ _

lemma step_middle_cap (T K B : SimpleGraph V) (p z : V) (hp : 0 < K.degree p) :
    (stepLaw T K B p).prob (fun s => s.1=z) ≤ 1/(K.degree p:ℝ) := by
  rw [step_middle_prob]
  have hN : (K.neighborFinset p).Nonempty := by
    simpa only [← card_pos,K.card_neighborFinset_eq_degree] using hp
  rw [neighborLaw,dif_pos hN]
  change (if z ∈ K.neighborFinset p then ((K.neighborFinset p).card:ℝ)⁻¹ else (0:ℝ)) ≤ _
  split_ifs
  · simp [one_div]
  · positivity

/-- Absolute repetition estimate for arbitrary finite partial outcomes. -/
lemma independent_repeat {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (μ : ι → FiniteLaw α) (i j : ι) (hij : i ≠ j) (P : α → Prop) (f : α → β)
    (heq : μ j = μ i) (u : ℝ)
    (hcap : ∀ b, (μ i).prob (fun x => P x ∧ f x=b) ≤ u) :
    (FiniteLaw.independent μ).prob (fun w => P (w i) ∧ P (w j) ∧ f (w i)=f (w j)) ≤ u := by
  let q (b : β) := (μ i).prob (fun x => P x ∧ f x=b)
  have hsub : (FiniteLaw.independent μ).prob (fun w => P (w i) ∧ P (w j) ∧ f (w i)=f (w j)) ≤
      ∑ b, q b * q b := by
    apply le_trans ((FiniteLaw.independent μ).prob_mono (Q := fun w => ∃ b ∈ (univ:Finset β),
      (P (w i) ∧ f (w i)=b) ∧ (P (w j) ∧ f (w j)=b)) ?_) ?_
    · intro w h; exact ⟨_,mem_univ _,⟨h.1,rfl⟩,h.2.1,h.2.2.symm⟩
    · have hh := SingleWeak.prob_exists_le (FiniteLaw.independent μ) univ
        (fun b w => (P (w i) ∧ f (w i)=b) ∧ (P (w j) ∧ f (w j)=b))
      have htwo (b : β) : (FiniteLaw.independent μ).prob
          (fun w => (P (w i) ∧ f (w i)=b) ∧ (P (w j) ∧ f (w j)=b)) = q b*q b := by
        rw [FiniteLaw.independent_two μ i j hij (fun x => P x ∧ f x=b) (fun x => P x ∧ f x=b),heq]
      simpa only [htwo] using hh
  have hu : 0 ≤ u := by
    obtain ⟨b,hb⟩ := (μ i).exists_expect_le (fun x => (0:ℝ))
    exact ((μ i).prob_nonneg _).trans (hcap (f b))
  calc
    _ ≤ ∑ b, q b*q b := hsub
    _ ≤ ∑ b, u*q b := sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_right (hcap b) ((μ i).prob_nonneg _))
    _ = u*(μ i).prob P := by rw [← mul_sum,FiniteLaw.sum_prob_values]
    _ ≤ u := by simpa using mul_le_mul_of_nonneg_left ((μ i).prob_le_one P) hu

def Raw (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) (p A : V) : Prop :=
  ∀ i, Success T K B role p A (w (p,i))
def Good (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) (p A : V) : Prop :=
  Raw T K B role w p A ∧ Function.Injective (middle w p) ∧ Function.Injective (centre w p A)

lemma raw_probability (T K B : SimpleGraph V) (role : V → Fin 4) (p A : V) :
    (sampleLaw T K B).prob (fun w => Raw T K B role w p A) = probability T K B role p A ^ SingleWeak.middleCount := by
  have hinj : Function.Injective (fun i : Fin SingleWeak.middleCount => (p,i)) := by
    intro i j h; exact congrArg Prod.snd h
  unfold sampleLaw Raw
  rw [FiniteLaw.independent_injection _ _ hinj]
  simp only [probability,prod_const,card_univ,Fintype.card_fin]

lemma raw_roles {T K B : SimpleGraph V} {role : V → Fin 4} {w : Sample V} {p A : V}
    (h : Raw T K B role w p A) : role p = 0 ∧ role A = 2 ∧ K.Adj p A :=
  ⟨(h 0).2.1,(h 0).2.2.1,(h 0).1.1⟩

lemma raw_le_good_add (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (p A : V)
    (U m : ℝ) (hU : 0 ≤ U) (hm : 0 < m) (hmin : m ≤ K.degree p)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset : Set (Sym2 V)) U) :
    (sampleLaw T K B).prob (fun w => Raw T K B role w p A) ≤
      (sampleLaw T K B).prob (fun w => Good T K B role w p A) +
      (SingleWeak.middleCount:ℝ)^2*((U+1)/m) := by
  let μ := sampleLaw T K B
  let Bad (ij : Fin SingleWeak.middleCount × Fin SingleWeak.middleCount) (w : Sample V) :=
    ij.1 ≠ ij.2 ∧ ((middle w p ij.1 = middle w p ij.2) ∨
      (Success T K B role p A (w (p,ij.1)) ∧ Success T K B role p A (w (p,ij.2)) ∧
        centre w p A ij.1 = centre w p A ij.2))
  have hd : 0 < (K.degree p:ℝ) := hm.trans_le hmin
  have hp : 0 < K.degree p := Nat.cast_pos.mp hd
  have hpair (ij : Fin SingleWeak.middleCount × Fin SingleWeak.middleCount) :
      μ.prob (Bad ij) ≤ (U+1)/m := by
    by_cases hij : ij.1=ij.2
    · have hz : μ.prob (Bad ij) = 0 := by simp [Bad,hij,FiniteLaw.prob]
      rw [hz]; positivity
    · have hidx : (p,ij.1) ≠ (p,ij.2) := fun h => hij (congrArg Prod.snd h)
      have hmrep := independent_repeat (fun i : V × Fin SingleWeak.middleCount => stepLaw T K B i.1)
        (p,ij.1) (p,ij.2) hidx (fun _ => True) Prod.fst rfl (1/(K.degree p:ℝ))
        (fun z => by simpa using step_middle_cap T K B p z hp)
      have hcrep := independent_repeat (fun i : V × Fin SingleWeak.middleCount => stepLaw T K B i.1)
        (p,ij.1) (p,ij.2) hidx (Success T K B role p A) (fun s => s.2 A) rfl (U/(K.degree p:ℝ))
        (step_centre_cap T K B hTK role U hU hcap p A)
      have hor := μ.prob_or_le (fun w => middle w p ij.1 = middle w p ij.2)
        (fun w => Success T K B role p A (w (p,ij.1)) ∧ Success T K B role p A (w (p,ij.2)) ∧
          centre w p A ij.1 = centre w p A ij.2)
      have hsub := μ.prob_mono (fun w (h : Bad ij w) => h.2)
      have hm' : μ.prob (fun w => middle w p ij.1=middle w p ij.2) ≤ 1/(K.degree p:ℝ) := by
        simpa only [true_and,μ,sampleLaw,middle] using hmrep
      calc
        _ ≤ 1/(K.degree p:ℝ) + U/(K.degree p:ℝ) :=
          hsub.trans (hor.trans (add_le_add hm' hcrep))
        _ = (U+1)/(K.degree p:ℝ) := by ring
        _ ≤ _ := div_le_div₀ (by positivity) le_rfl hm hmin
  let P := fun w => Raw T K B role w p A
  let Inj := fun w => Function.Injective (middle w p) ∧ Function.Injective (centre w p A)
  have hbad : μ.prob (fun w => P w ∧ ¬Inj w) ≤ (SingleWeak.middleCount:ℝ)^2*((U+1)/m) := by
    have hsub : μ.prob (fun w => P w ∧ ¬Inj w) ≤ μ.prob (fun w => ∃ ij ∈ univ, Bad ij w) := by
      apply μ.prob_mono
      intro w h
      by_contra hn
      apply h.2
      constructor
      · intro i j he
        by_contra hij
        exact hn ⟨(i,j),mem_univ _,hij,Or.inl he⟩
      · intro i j he
        by_contra hij
        exact hn ⟨(i,j),mem_univ _,hij,Or.inr ⟨h.1 i,h.1 j,he⟩⟩
    have hh := hsub.trans (SingleWeak.prob_exists_le μ univ Bad)
    have hs := sum_le_sum (s := (univ : Finset (Fin SingleWeak.middleCount × Fin SingleWeak.middleCount)))
      (fun ij _ => hpair ij)
    calc
      _ ≤ ∑ ij, μ.prob (Bad ij) := hh
      _ ≤ ∑ _ij : Fin SingleWeak.middleCount × Fin SingleWeak.middleCount, (U+1)/m := hs
      _ = _ := by simp [pow_two]
  have he := μ.prob_complement_inside P (fun w => ¬Inj w)
  simp only [not_not] at he
  change μ.prob (fun w => Good T K B role w p A) = μ.prob P - _ at he
  linarith

end MixedCoverage
