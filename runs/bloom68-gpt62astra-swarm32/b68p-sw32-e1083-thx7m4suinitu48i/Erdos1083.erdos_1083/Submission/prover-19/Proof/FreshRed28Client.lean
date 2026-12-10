import Submission.Proof.Work.FreshRed28
import Submission.Proof.Work.SplitEndpoint32

/-! # Concrete client of the fresh-section adapter on the actual split red chart -/

noncomputable section
namespace Erdos1083.FreshRed28Client

open FreshRed28 SplitShore32 SplitEndpoint32 PolarClaims5 ResectionReadout8 RQE Module Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {d e : ℕ} {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)}
  (s : Shore B X Y e) (hd : finrank ℝ V = 2*d+2) (hr : finrank ℝ s.g.ker = width d e + 1)







theorem literal_point (i : X) : point s hd i.val = site s (nativeChart s hr) i := point_val s hd i









universe v




theorem exists_fresh_points (N d e m : ℕ) :
    ∃ B' : ℕ, ∀ (k : Subfield ℝ) [Countable k] (Z : Set (Fin N → ℝ)),
      (∀ j, HasFormat (RingHom.id ℝ) (Z ∩ {x | x j = 1}) m) →
      ∃ K : Subfield ℝ, k ≤ K ∧ Countable K ∧
        ∀ (h : ℕ), (∀ j, RealRank.dim (Z ∩ {x | x j = 1}) ≤ h) →
        ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
          (b : Basis (Fin N) ℝ E) (B : LinearMap.BilinForm ℝ E), B.IsSymm →
          ∀ (hd : finrank ℝ E = 2*d+2) (X Y : Finset (Space E)),
          (∀ U ∈ X, finrank ℝ U = e+1) → e < finrank ℝ E →
          ∃ s : Shore B X Y e, AlgebraicIndependent K (cutMatrix b s.g) ∧
          ∃ S : Set (Pt (width d e)), RealRank.dim S ≤ h-e ∧
            HasFormat (RingHom.id ℝ) S B' ∧ RealRank.BoundedProjectionDicts ℝ S B' ∧
            ∀ T : Set (Space E), T ⊆ (X : Set (Space E)) →
              (∀ U ∈ T, b.equivFun '' (U : Set E) ⊆ Z) → point s hd '' T ⊆ S := by
  obtain ⟨B', H⟩ := exists_fresh_shore (Fin N) e (width d e) m
  refine ⟨B', fun k _ Z hz ↦ ?_⟩
  obtain ⟨K, hle, hc, go⟩ := H k Z hz
  refine ⟨K, hle, hc, ?_⟩
  intro h hdim E _ _ _ b B hB hd X Y hX he
  have hn : finrank ℝ E - e - 1 = width d e := by unfold width; omega
  obtain ⟨s, hi, hr, S, hs, fmt, covers⟩ := go h hdim b B hB X Y hX he hn
  refine ⟨s, hi, S, hs, fmt.1, fmt.2, ?_⟩
  rintro T hT hZ _ ⟨U, hU, rfl⟩
  let i : X := ⟨U, hT hU⟩
  exact literal_point s hd hr i ▸ covers i (hZ U hU)

end Erdos1083.FreshRed28Client
