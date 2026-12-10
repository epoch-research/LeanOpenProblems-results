import Submission.GoalBridge
import Submission.AnchorBase
import Submission.LowerGraph

/-! # A template invariant for realizing rational Turán exponents -/

namespace Erdos571

open Filter Asymptotics SimpleGraph

/-- A template certifies an upper bound on the same exponent for every
positive power. Its ratio of edge count to non-root count is stored by a
polynomial identity, so common factors need not be canceled in an induction. -/
structure RootWitness (x : ℚ) where
  R : Type
  U : Type
  [finR : Fintype R]
  [finU : Fintype U]
  [hasRoot : Nonempty R]
  T : SimpleGraph (R ⊕ U)
  c : R ⊕ U → Bool
  proper : ∀ ⦃v w⦄, T.Adj v w → c v ≠ c w
  roots : ∀ r s : R, ¬T.Adj (.inl r) (.inl s)
  interior : ∃ u v : U, T.Adj (.inr u) (.inr v)
  conn : T.Preconnected
  shape : (Nat.card U : ℚ) = (1-x) * Nat.card T.edgeSet
  upper : ∀ t : ℕ, 0 < t → ∃ A : ℝ, ∀ n : ℕ,
    (extremalNumber n (rootedPower T (Fin t)) : ℝ) ≤ A * (n : ℝ) ^ (1+(x:ℝ))

attribute [instance] RootWitness.finR RootWitness.finU RootWitness.hasRoot

namespace RootWitness
variable {x : ℚ} (W : RootWitness x)

lemma posU : 0 < Nat.card W.U := by
  obtain ⟨u, v, h⟩ := W.interior
  let _ : Nonempty W.U := ⟨u⟩
  exact Nat.card_pos

lemma posE : 0 < Nat.card W.T.edgeSet := by
  classical
  obtain ⟨u,v,h⟩ := W.interior
  let _ : Nonempty W.T.edgeSet := ⟨⟨s(.inr u,.inr v),h⟩⟩
  exact Nat.card_pos

lemma card_le (hx : 0 ≤ x) : Nat.card W.U ≤ Nat.card W.T.edgeSet := by
  have h : (Nat.card W.U : ℚ) ≤ (Nat.card W.T.edgeSet : ℚ) := by
    rw [W.shape]
    have h' : 1-x ≤ (1:ℚ) := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (Nat.card W.T.edgeSet) : (0:ℚ) ≤ _)
  exact_mod_cast h

lemma ratio : 2 - (Nat.card W.U : ℝ) / Nat.card W.T.edgeSet = 1 + (x:ℝ) := by
  have h : (Nat.card W.U : ℝ) = (1-(x:ℝ))*(Nat.card W.T.edgeSet : ℝ) := by exact_mod_cast W.shape
  have hn : (Nat.card W.T.edgeSet : ℝ) ≠ 0 := by exact_mod_cast W.posE.ne'
  rw [h, mul_div_cancel_right₀ _ hn]; ring

/-- The arithmetical and uniform upper-bound parts of extending the template.
The input graph paths have length `m+1`. -/
noncomputable def step (m : ℕ) (hx : x < 1)
    (col' : Anchor.Vertex W.T m → Bool)
    (hp' : ∀ ⦃v w⦄, (Anchor.graph W.T W.c m).Adj v w → col' v ≠ col' w)
    (hr' : ∀ r s : Anchor.Roots W.R, ¬(Anchor.graph W.T W.c m).Adj (.inl r) (.inl s))
    (hi' : ∃ u v : Anchor.FreeV W.T m, (Anchor.graph W.T W.c m).Adj (.inr u) (.inr v))
    (hc' : (Anchor.graph W.T W.c m).Preconnected)
    (he' : Nat.card (Anchor.graph W.T W.c m).edgeSet = Nat.card W.U + (m+1)*Nat.card W.T.edgeSet)
    (hu' : ∀ t : ℕ, 0 < t → ∃ A : ℝ, ∀ n : ℕ,
      (extremalNumber n (rootedPower (Anchor.graph W.T W.c m) (Fin t)) : ℝ)
        ≤ A * (n:ℝ) ^ (1+((m:ℝ)+2-(x:ℝ))⁻¹)) : RootWitness ((m:ℚ)+2-x)⁻¹ := by
  classical
  refine { R := Anchor.Roots W.R, U := Anchor.FreeV W.T m, T := Anchor.graph W.T W.c m,
           c := col', proper := hp', roots := hr', interior := hi', conn := hc',
           shape := ?_, upper := ?_ }
  · rw [he']
    change (Nat.card (W.U ⊕ W.T.edgeSet × Fin m) : ℚ) = _
    simp only [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [W.shape]
    have hn : (m:ℚ)+2-x ≠ 0 := by have := (Nat.cast_nonneg m : (0:ℚ) ≤ _); linarith
    field_simp
    ring
  · push_cast
    exact hu'

/-- Relabel a suitable power of a certified template to `Fin q`. The lower
bound can be supplied at any power, even if its index was not stated positive. -/
theorem realize
    (h : ∃ t : ℕ, (fun n : ℕ ↦ (n : ℝ) ^ (2-(Nat.card W.U : ℝ)/Nat.card W.T.edgeSet))
          =O[atTop] (fun n : ℕ ↦ (extremalNumber n (rootedPower W.T (Fin t)) : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^(1+(x:ℝ))) := by
  obtain ⟨t, hl⟩ := h
  have hb : W.T.IsBipartite := by
    refine ⟨⟨fun v ↦ if W.c v then 1 else 0, ?_⟩⟩
    intro v w hvw
    have hh := W.proper hvw
    cases h₁ : W.c v <;> cases h₂ : W.c w <;> simp_all
  have cpy : rootedPower W.T (Fin t) ⊑ rootedPower W.T (Fin (t+1)) := ⟨rootedPowerCopy W.T (Fin.castSuccEmb (n := t))⟩
  refine rpow_witness_of_uniform_bound (rootedPower W.T (Fin (t+1))) _ (rootedPower_isBipartite hb) (W.upper _ (Nat.succ_pos _)) ?_
  rw [W.ratio] at hl
  exact hl.trans <| isBigO_of_le atTop fun n ↦ by
    simp only [Real.norm_natCast]
    exact_mod_cast cpy.extremalNumber_le (n := n)

end RootWitness
end Erdos571

