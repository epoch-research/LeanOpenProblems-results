import Submission.DispersionLoss
import Submission.Dispersion

/-! # A criterion in terms of model estimates and nonzero lag correlations

This specializes the complete finite counting implication to the normalized
factor labels. No primality assumption is made on any number of the form
`a*b+1` in this criterion. The two weights in `HasEstimates` are required
to coincide on the full quarter interval.
-/

namespace Erdos1057
open Finset Filter Dispersion
open scoped Topology

namespace Dispersion.Box.Test
variable {D : Box} {w : ℕ → ℝ} (H : D.Test w)

noncomputable def loss (c : ∀ i ∈ H.T, Costs (H.terms i).p) :=
  ∑ i ∈ H.T.attach, (|(H.terms i).mainError (H.terms i).G| + (c i i.property).loss)

lemma cost_le (c : ∀ i ∈ H.T, Costs (H.terms i).p) : H.cost ≤ H.loss c := by
  let f (i) := |(H.terms i).mainError (H.terms i).G| + (H.terms i).p.cost
  have h : H.cost = ∑ i ∈ H.T.attach, f i := by rw [sum_attach]; rfl
  rw [h]
  exact sum_le_sum fun i _ => add_le_add le_rfl (c i i.property).bound

end Dispersion.Box.Test

def RectEstimates (U X : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ M N : ℕ, N ≤ M → M*N ≤ X → X/4 < 2*M*(2*N) →
    ∀ D : Box,
      (∀ m ∈ D.A, m ∈ Ioc U X ∧ m ∈ Ico M (2*M)) →
      (∀ n ∈ D.B, n ∈ Ioc U X ∧ n ∈ Ico N (2*N)) →
      (∀ m ∈ D.A, |D.a m| ≤ coefficientBound m) →
      (∀ n ∈ D.B, |D.b n| ≤ coefficientBound n) →
      ∃ (H : D.Test w) (c : ∀ i ∈ H.T, Costs (H.terms i).p),
        2000 * ((Nat.log 2 X : ℝ)+2)^3 * H.loss c ≤ (X:ℝ)

lemma RectEstimates.passes {U X : ℕ} {w : ℕ → ℝ} (h : RectEstimates U X w) :
    PassesDispersion U X w := by
  intro M N h₁ h₂ h₃ D ha hb ha' hb'
  obtain ⟨H,c,hc⟩ := h _ _ h₁ h₂ h₃ D ha hb ha' hb'
  exact ⟨H,(mul_le_mul_of_nonneg_left (H.cost_le c) (by positivity)).trans hc⟩

/-- Existence of normalized factors with the model and correlation bounds.
The extension `w` is used only for the complete rectangular sums. -/
def HasEstimates (a l k n : ℕ) : Prop :=
  let X := n^(20*l)
  let U := n^l
  ∃ (P : ℕ) (C : ℝ) (v : FactorLabels (U^2) X (n^a) P k C) (b w : ℕ → ℝ),
    P^1000 ≤ n ∧ P^100 * (n*v.A*v.J + U^2) ≤ X ∧
      (∀ z, (b z:ℂ) = v.weight z) ∧ (∀ z ∈ Ioc (X/4) X, b z = w z) ∧
        RectEstimates U X w

lemma HasEstimates.hasTypeII {a l k n : ℕ} (h : HasEstimates a l k n) : HasTypeII a l k n := by
  obtain ⟨P,C,v,b,w,hP,hA,hv,he,hr⟩ := h
  exact ⟨P,C,v,b,hP,hA,hv,hr.passes.typeII he⟩

theorem carmichael_of_estimates {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ l k : ℕ, M ≤ l ∧ ∀ᶠ n in atTop, HasEstimates a l k n) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  apply carmichael_of_typeII ha
  intro M
  obtain ⟨l,k,hl,he⟩ := h M
  exact ⟨l,k,hl,he.mono fun _ hn => hn.hasTypeII⟩

end Erdos1057
