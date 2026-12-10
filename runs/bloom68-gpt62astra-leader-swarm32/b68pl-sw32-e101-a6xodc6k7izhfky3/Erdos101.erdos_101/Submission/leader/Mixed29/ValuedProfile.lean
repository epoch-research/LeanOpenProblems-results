import Submission.Mixed29.Profile
import Submission.TagPrep26

/-! A characteristic-zero valued four-web has a complex affine profile for its actual residue mask. -/
namespace Erdos101.Mixed29
open Matrix
universe k

open Classical in
/-- Use the marked coordinate of the prepared integral rows as the horizon for the common
plane degeneration. The fields, the value group, and the horizon covector are arbitrary. -/
theorem valued_profile {K : Type k} {Γ V I E : Type*} [Field K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype V] [Fintype I] [Nonempty I] [DecidableEq I]
    {S : Finset E} {p : Fin 4 → E → V} {q : V → I → K} (W : Trace S p q)
    (nq : ∀ i, q i ≠ 0) (v : Valuation K Γ) [CharZero (IsLocalRing.ResidueField v.integer)]
    (T : Matrix I I K) (hT : IsUnit T) (u : I → IsLocalRing.ResidueField v.integer) (hu : u ≠ 0) :
    Nonempty (Profile q (fun i => decide (u ⬝ᵥ LocalGauge26.reduced v (T *ᵥ q i) = 0)) S p) := by
  classical
  obtain ⟨M, h, hn, hm, h₂, h₃⟩ := IntegralWeb26.tag_data v q nq T hT u hu
  obtain ⟨N, hN⟩ := UChart.affine_residue_sequence.{k,k,_,_} V I
  obtain ⟨X⟩ := hN (IsLocalRing.residue v.integer) M h (Or.inl ringChar.eq_zero) hn
  exact ⟨of_plane W _ (IsLocalRing.residue v.integer) M h
    (fun i => (hm i).trans (by simp)) h₂ h₃ X⟩

end Erdos101.Mixed29
#print axioms Erdos101.Mixed29.valued_profile
