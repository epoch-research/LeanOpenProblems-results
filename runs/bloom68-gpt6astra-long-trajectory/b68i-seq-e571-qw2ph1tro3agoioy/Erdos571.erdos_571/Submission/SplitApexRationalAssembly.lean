import Submission.SplitApexRationalRealization
import Submission.AlgebraicLower

/-!
# Explicitly conditional upper assembly and the proved rooted-edge seed

The ONLY unproved transfer input below is a theorem PARAMETER of type
`EnvelopeUpperTransfer`. It is not an axiom, an instance, or a claimed
rich-path theorem. The seed power upper is proved directly by the degree
sum formula. Given the transfer input, literal whole-power containment
propagates uppers; the existing algebraic lower theorem then gives Theta.
The unconditional graph certificates and exact ratios do not use this input.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.SplitApex
open SimpleGraph RootedGraph Filter Asymptotics Finset

/-- An ordinary upper bound at exponent `1+β`; no rooted semantics here. -/
def Upper {V : Type*} (B : SimpleGraph V) (β : ℚ) : Prop :=
  IsBigO atTop (fun N : ℕ => (extremalNumber N B : ℝ))
    (fun N : ℕ => (N : ℝ)^(1+(β : ℝ)))

/-- Fixed-positive-power upper bounds for the ACTUAL rooted graph. -/
def PowerUpper (C : Witness) : Prop := ∀ t : ℕ, 0 < t → Upper (power C.graph (Fin t)) C.beta

/-- The precise outstanding upper theorem, exposed only as a conditional
input. The envelope arms ALL old vertices of its ordinary connected input.
In applications that input is the WHOLE old rooted power. -/
def EnvelopeUpperTransfer : Prop :=
  ∀ (V : Type) [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool),
    B.Connected → ∀ (β : ℚ), 0 ≤ β → β < 1 → ∀ n : ℕ,
      Upper B β → Upper (envelope σ n) (Rational.step n β)

/-- Explicit embedding of the rooted-edge power in a sufficiently large star. -/
def seedPowerCopy {V : Type*} (G : SimpleGraph V) (t : ℕ) (v : V)
    (f : Fin t ↪ G.neighborSet v) : Copy (power seedGraph (Fin t)) G where
  toHom := {
    toFun
      | .inl _ => v
      | .inr (p,_) => (f p).val
    map_rel' := by
      rintro (⟨⟩ | ⟨p,⟨⟩⟩) (⟨⟩ | ⟨q,⟨⟩⟩) h
      · exact h.elim
      · exact (f q).property
      · exact (f p).property.symm
      · exact (seedGraph.irrefl h.2).elim }
  injective' := by
    rintro (⟨⟩ | ⟨p,⟨⟩⟩) (⟨⟩ | ⟨q,⟨⟩⟩) h
    · rfl
    · exact ((f q).property.ne h).elim
    · exact ((f p).property.ne h.symm).elim
    · have hpq := f.injective (Subtype.ext h)
      subst q
      rfl

theorem degree_lt_of_seedPower_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (hfree : (power seedGraph (Fin t)).Free G) (v : V) : G.degree v < t := by
  by_contra h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) by
      rw [Fintype.card_fin,G.card_neighborSet_eq_degree]; omega)
  exact hfree ⟨seedPowerCopy G t v f⟩

/-- The genuine finite star upper, including the zero-edge `t=1` case. -/
theorem seed_power_extremal_le (t N : ℕ) :
    extremalNumber N (power seedGraph (Fin t)) ≤ (t-1)*N/2 := by
  rw [← Fintype.card_fin N,extremalNumber_le_iff]
  intro G _ hG
  have hs : ∑ v : Fin N, G.degree v ≤ (t-1)*N := by
    calc
      _ ≤ ∑ _v : Fin N, (t-1) := sum_le_sum (fun v _ => by
        have := degree_lt_of_seedPower_free G t hG v
        omega)
      _ = _ := by simp [Nat.mul_comm]
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  simp only [Fintype.card_fin]
  omega

/-- Seed upper is proved, not another abstract hypothesis. -/
theorem seed_powerUpper : PowerUpper seed := by
  intro t ht
  change Upper (power seedGraph (Fin t)) seed.beta
  rw [seed_beta]
  unfold Upper
  apply isBigO_iff.mpr
  refine ⟨(t : ℝ),Eventually.of_forall (fun N => ?_)⟩
  simp only [Rat.cast_zero,add_zero,Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast]
  have h := (seed_power_extremal_le t N).trans
    ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_right N (Nat.sub_le t 1)))
  exact_mod_cast h

/-- Ordinary containment transports the upper in the required direction. -/
theorem upper_of_copy {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    (f : Copy A B) {β : ℚ} (hB : Upper B β) : Upper A β := by
  have hmono : IsBigO atTop
      (fun N : ℕ => (extremalNumber N A : ℝ))
      (fun N : ℕ => (extremalNumber N B : ℝ)) := by
    apply isBigO_of_le
    intro N
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show A.IsContained B from ⟨f⟩).extremalNumber_le (n := N)
  exact hmono.trans hB

/-- Conditional propagation through the proved whole-power envelope. -/
theorem grow_powerUpper (transfer : EnvelopeUpperTransfer) (C : Witness) (n : ℕ)
    (hC : PowerUpper C) : PowerUpper (C.grow n) := by
  intro t ht
  let : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
  have henv := transfer (C.R ⊕ (Fin t × C.U)) (power C.graph (Fin t))
    (powerColor C.color (Fin t)) (power_connected C.rootsIndependent C.connected)
    C.beta C.beta_range.1 C.beta_range.2 n (hC t ht)
  have hchild := upper_of_copy (powerEnvelopeCopy C.color C.rootsIndependent n (Fin t)) henv
  change Upper (power (split C.color n) (Fin t)) (C.grow n).beta
  rw [Witness.grow_beta]
  exact hchild

theorem build_powerUpper (transfer : EnvelopeUpperTransfer) (w : List ℕ) : PowerUpper (build w) := by
  induction w with
  | nil => exact seed_powerUpper
  | cons n w ih => exact grow_powerUpper transfer (build w) n ih

/-- All sharp uppers here are explicitly conditional on the remaining transfer. -/
theorem realize_powerUpper (transfer : EnvelopeUpperTransfer) (β : ℚ) : PowerUpper (realize β) :=
  build_powerUpper transfer (Rational.word β)

/-- Existing Bukh--Conlon gives the lower for any certificate with `a<e`.
This assembly does not strengthen or replace its all-subset hypothesis. -/
theorem theta_of_powerUpper (C : Witness) (hstrict : C.a < C.e) (hupper : PowerUpper C) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      IsTheta atTop (fun N : ℕ => (extremalNumber N (power C.graph (Fin t)) : ℝ))
        (fun N : ℕ => (N : ℝ)^(1+(C.beta : ℝ))) := by
  obtain ⟨T,hT,c,hc,hlower⟩ := AlgebraicLower.bukhConlon_lower C.graph
    C.rootsIndependent C.balanced C.a_positive hstrict C.no_isolated
  have hexp : 2 - (Fintype.card C.U : ℝ)/(C.graph.edgeFinset.card : ℝ) = 1+(C.beta : ℝ) := by
    simp only [Witness.beta,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,
      Witness.a,Witness.e]
    ring
  refine ⟨T,hT,fun t ht => ⟨hupper t (by omega),?_⟩⟩
  apply ExtremalAsymptotics.isBigO_rpow_of_eventually_lower hc
  simpa only [hexp] using hlower t ht

/-- Conditional sharp conclusion for the ACTUAL constructed rooted graph,
with a fixed petal threshold independent of the host size. -/
theorem realize_theta (transfer : EnvelopeUpperTransfer) (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      IsTheta atTop (fun N : ℕ => (extremalNumber N (power (realize β).graph (Fin t)) : ℝ))
        (fun N : ℕ => (N : ℝ)^(1+(β : ℝ))) := by
  simpa only [realize_beta β h0.le h1] using theta_of_powerUpper (realize β)
    (realize_strict_edges β h0 h1) (realize_powerUpper transfer β)

/-- Optional single-finite-graph packaging. This is a conditional theorem,
NOT a certificate of the still-unproved envelope upper transfer. -/
theorem conditional_single_graph (transfer : EnvelopeUpperTransfer)
    (β : ℚ) (h0 : 0 < β) (h1 : β < 1) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      IsTheta atTop (fun N : ℕ => (extremalNumber N H : ℝ))
        (fun N : ℕ => (N : ℝ)^(1+(β : ℝ))) := by
  obtain ⟨T,hT,hθ⟩ := realize_theta transfer β h0 h1
  exact ExtremalAsymptotics.exists_fin_bipartite_isTheta (power (realize β).graph (Fin T))
    (isBipartite_power _ (realize β).bipartite) (hθ T le_rfl)

end Erdos571.SplitApex
