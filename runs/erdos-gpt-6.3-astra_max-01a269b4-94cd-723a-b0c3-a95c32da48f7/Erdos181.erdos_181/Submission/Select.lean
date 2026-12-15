import Submission.LocalLaw
import Submission.OfferScope

/-!
# Distinct selections from lists while avoiding local failures
-/

noncomputable section
namespace Erdos181.Palette
open Finset Law
variable {K M k t R : ℕ} (p : Palette K)
variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (l : I → Fin M ↪ J)

def split (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (a : Finset J) : Cut (p.law I J) :=
  (Cut.coord (fun _ ↦ p.stage) a).pair (Cut.coord (fun _ ↦ p.table I) a)

variable [NeZero M]

/-- Fill the missing probability with a default ticket. -/
def marginal (M : ℕ) [NeZero M] : Law (Fin M) where
  mass a := p.nominal a + if a = 0 then 1 - ∑ b, p.nominal (M := M) b else 0
  nonneg a := add_nonneg (p.nominal_nn _) (by split; exact sub_nonneg.mpr (p.nominal_sum _); rfl)
  total := by rw [sum_add_distrib]; simp

lemma marginal_ge (a : Fin M) : p.nominal a ≤ (p.marginal M).mass a := by
  unfold marginal
  dsimp only
  refine le_add_of_nonneg_right ?_
  split; exact sub_nonneg.mpr (p.nominal_sum _); rfl

def row (i : I) (w : Seeds K I J) := (winner l w i, p.good l w i, p.danger l i w)

lemma controlled (h : ∀ y, #(bidders l y) ≤ M) : Scope.Controlled (p.law I J) (p.split I J)
    (frame l h (K+2)) (p.row l) := by
  intro i u x y
  have he (z) (hz : Agree ((p.split I J u).take x y) z ((frame l h (K+2)).uses i)) :
      p.row l i ((p.split I J u).take x y) = p.row l i z := by
    obtain ⟨e₁,e₂⟩ := p.agree_result l h hz
    exact Prod.ext e₁ (Prod.ext (propext e₂) (propext (p.agree_danger l h hz)))
  constructor
  · intro hu
    exact he x (fun j hj ↦ by simp [split,Cut.pair,hu hj])
  · intro hu
    exact he y (fun j hj ↦ by simp [split,Cut.pair,disjoint_left.mp hu hj])

def matchedEvent (S : Finset I) (g : (I → Fin M) → Prop) (w : Seeds K I J) : Prop :=
  (∀ i ∈ S, p.good l w i) ∧ g (winner l w)

lemma matchedEvent_bound (S : Finset I) (hS : #S ≤ t)
    (g : (I → Fin M) → Prop) (hg : Reads S g) {c d : ℝ}
    (hd : ∀ s, p.q s ≤ d) (hd' : 0 ≤ d) (hsmall : (t:ℝ)*d < 1)
    (hc : 1 ≤ c) (hc' : 1 ≤ c*(1-(t:ℝ)*d)) :
    (p.law I J).P (p.matchedEvent l S g) ≤
      c^t * (Law.pi (fun _ ↦ p.marginal M)).P g := by
  refine local_bound _ (winner l) (fun w ↦ ∀ i ∈ S, p.good l w i)
    _ S _ ?_ g hg
  intro a
  have hst : (#S:ℝ)*d ≤ (t:ℝ)*d := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hd'
  have hs : 1 ≤ c * (1 - (#S:ℝ)*d) :=
    hc'.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  refine (le_trans ?_ (p.winners l S a hd (hst.trans_lt hsmall) hs)).trans ?_
  · exact P_mono fun _ h i hi ↦ ⟨h.1 i hi,h.2 i hi⟩
  rw [prod_mul_distrib, prod_const]
  exact mul_le_mul (pow_le_pow_right₀ hc hS)
    (prod_le_prod (fun _ _ ↦ p.nominal_nn _) (fun _ _ ↦ p.marginal_ge _))
    (prod_nonneg fun _ _ ↦ p.nominal_nn _) (by positivity)

variable [Fintype U] [DecidableEq U]

def violations (E : Tests U I (Fin M) k) : I ⊕ U → Seeds K I J → Prop :=
  Sum.elim (p.danger l) fun u ↦ p.matchedEvent l (E.scope.uses u) (E.bad u)

omit [Fintype U] in
lemma violations_control (E : Tests U I (Fin M) k) (h : ∀ y, #(bidders l y) ≤ M) :
    Scope.Controlled (p.law I J) (p.split I J)
      (((Scope.id I).either E.scope).comp (frame l h (K+2))) (p.violations l E) := by
  apply (p.controlled l h).comp
  rintro (i|u) x y hx
  · exact congrArg (fun a ↦ a.2.2) (hx i (mem_singleton_self _))
  · apply propext
    apply and_congr
    · exact forall_congr' fun i ↦ forall_congr' fun hi ↦ iff_of_eq
        (congrArg (fun a ↦ a.2.1) (hx i hi))
    · exact E.reads u _ _ fun i hi ↦ congrArg Prod.fst (hx i hi)

/-- Given a system of lists of equal length, select distinct representatives
satisfying local constraints, while controlling every small joint marginal. -/
theorem select (E : Tests U I (Fin M) k) (hr : ∀ y, #(bidders l y) ≤ R)
    (hr' : R ≤ M) (b : Fin K → ℕ) (hb : Budget p b)
    {c d ε c' : ℝ} (hd : ∀ s, p.q s ≤ d) (hd' : 0 ≤ d) (hkt : k ≤ t)
    (hsmall : (t:ℝ)*d < 1) (hc : 1 ≤ c) (hc' : 1 ≤ c*(1-(t:ℝ)*d))
    (he : 0 ≤ ε) (h₀ : p.risk M R b ≤ ε)
    (he' : ∀ u, c^t * (Law.pi (fun _ ↦ p.marginal M)).P (E.bad u) ≤ ε)
    (h₁ : let D : ℝ := ↑((1+k)*size M (K+2) : ℕ); (1+D*D)*ε ≤ 1/4)
    (hc₂ : 0 ≤ c')
    (h₂ : let D : ℝ := ↑((1+k)*size M (K+2) : ℕ)
          1 ≤ c' * (1 - 2 * (↑(t * size M (K+2)):ℝ) * D * ε)) :
    ∃ ν : Law (I → Fin M), (∀ x, 0 < ν.mass x →
      Function.Injective (fun i ↦ l i (x i)) ∧ ∀ u, ¬ E.bad u x) ∧
      ν.Bounded (fun _ ↦ p.marginal M) t (c' * c^t) := by
  let h := fun y ↦ (hr y).trans hr'
  have he₀ : ∀ z, (p.law I J).P (p.violations l E z) ≤ ε := by
    rintro (i|u)
    · exact (p.danger_bound l hr b hb i).trans h₀
    · exact (p.matchedEvent_bound l _ ((E.scope.fwd u).trans hkt) _ (E.reads u)
        hd hd' hsmall hc hc').trans (he' _)
  obtain ⟨μ, hμ, hcmp⟩ := Scope.condition (p.law I J) (p.split I J) _ _
    (p.violations_control l E h) he₀ he (D := t * size M (K+2)) h₁ hc₂ h₂
  have hgood (w : Seeds K I J) (hw : 0 < μ.mass w) :=
    p.good_of_clear l (w := w) (fun i ↦ (hμ w hw).2 (.inl i))
  refine ⟨μ.push (winner l), ?_, ?_⟩
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := μ.push_support _ hx
    exact ⟨p.injective l (hgood w hw), fun u hu ↦ (hμ w hw).2 (.inr u)
      ⟨fun i _ ↦ hgood w hw i,hu⟩⟩
  · intro S hS g hg
    rw [P_push, mul_assoc]
    have hq := hcmp.at_most (p.controlled l h) S hS (p.matchedEvent l S g) (by
      intro x y e
      refine and_congr ?_ (hg _ _ (fun i hi ↦ congrArg Prod.fst (e i hi)))
      exact forall_congr' fun i ↦ forall_congr' fun hi ↦
        iff_of_eq (congrArg (fun a ↦ a.2.1) (e i hi)))
    exact (P_mono_on (fun w hw h ↦ And.intro (fun i _ ↦ hgood w hw i) h)).trans
      (hq.trans (mul_le_mul_of_nonneg_left
        (p.matchedEvent_bound l S hS g hg hd hd' hsmall hc hc') hc₂))

end Erdos181.Palette
