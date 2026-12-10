import Submission.GenericRootedFiniteness
import Submission.RootedLowerAssembly
import Submission.FrameworkBase11

/-!
# Extremal lower bounds for balanced rooted graphs

Generic rooted-copy finiteness supplies a uniform nonzero coefficient certificate.
Random polynomial graphs over finite fields then give the all-vertex-count lower
bound for every sufficiently large rooted power.
-/

namespace Erdos571.BalancedRootedLower

open Filter SimpleGraph MvPolynomial RootedCopyGerms

open scoped Classical in
/-- A balanced rooted graph has the random-algebraic lower bound at all vertex
sizes, for all sufficiently large numbers of petals. -/
theorem eventual_lower_of_balanced
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hR : ∃ v, v ∉ R) (hG : ∀ v, ∃ w, G.Adj v w)
    (a b : ℕ) (hb : 0 < b) (hab : a ≤ b)
    (hbalanced : BalancedUnion.HasDensity a b R Finset.univ G.edgeFinset) :
    ∀ᶠ t : ℕ in atTop,
      Asymptotics.IsBigO atTop
        (fun n : ℕ => (n : ℝ) ^ ((2 - (a : ℚ) / b : ℚ) : ℝ))
        (fun n : ℕ => (extremalNumber n (RootedPower.graph G (R : Set V) (Fin t)) : ℝ)) := by
  classical
  let d := (b * R.card + 1) * G.edgeFinset.card + 1
  have hd : 1 ≤ d := by dsimp [d]; omega
  obtain ⟨Q, hQ, m, hm⟩ := GenericRootedFiniteness.exists_rooted_copy_certificate
    (κ := Fin a) (η := Fin b)
    (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))
    G (R : Set V)
    (by simpa only [Fintype.card_fin, Finset.toFinset_coe] using hbalanced) d
    (by
      simp only [Fintype.card_fin, Finset.toFinset_coe]
      dsimp [d]
      omega)
  exact LowerAssembly31.eventual_lower_of_rooted_certificate G (R : Set V)
    hR hG a b d m hb hab hd Q hQ hm

end Erdos571.BalancedRootedLower

namespace Erdos571.RealizationFramework11.RootedBipartiteData

/-- The lower-bound input to the rational-exponent realization framework. -/
theorem hasLower (D : RootedBipartiteData) : D.HasLower := by
  apply BalancedRootedLower.eventual_lower_of_balanced D.graph D.roots
    ?_ D.no_isolated D.a D.b D.b_pos D.a_le_b D.balanced
  obtain ⟨v, hv⟩ := D.left_nonroot
  exact ⟨Sum.inl v, hv⟩

end Erdos571.RealizationFramework11.RootedBipartiteData
