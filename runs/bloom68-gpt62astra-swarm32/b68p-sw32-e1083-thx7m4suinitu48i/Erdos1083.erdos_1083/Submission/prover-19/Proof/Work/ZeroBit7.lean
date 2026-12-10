import Submission.Proof.Work.SplitRoot32

/-! # A nonempty zero-order roster on a native split chart has null type -/
namespace Erdos1083.ZeroBit7
open PolarClaims5 PolarForest32 SplitRoot32 QuadraticMap
open Module (finrank)

private theorem zero_rank {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (U : Space V) (h : RealCanon B 0 U) : finrank ℝ U = 1 := by
  rcases h with ⟨_,hu⟩ | ⟨⟨g⟩,hu⟩
  · exact hu
  · have ht := (g.finrank_range_ge (QuadricCore.restrict_symm B hs U)).trans (LinearMap.finrank_range_le (B.restrict U))
    omega

variable {d e f L δ θ : ℕ} {i : SplitInput RealCanon d e f L} {X Y : Finset (Space i.A.V)}

theorem red (T : Charts i X Y δ θ) (hx : X.Nonempty) (he : e=0) : δ=0 := by
  obtain ⟨u,hu⟩ := hx
  subst e
  have h := zero_rank _ ⟨associated_isSymm ℝ i.A.Q⟩ u (i.hX.mem_carrier u (T.red_original hu))
  have h' := T.red_rank u hu
  omega

theorem blue (T : Charts i X Y δ θ) (hy : Y.Nonempty) (hf : f=0) : θ=0 := by
  obtain ⟨v,hv⟩ := hy
  subst f
  have h := zero_rank _ ⟨associated_isSymm ℝ i.A.Q⟩ v (i.hY.mem_carrier v (T.blue_original hv))
  have h' := T.blue_rank v hv
  omega
end Erdos1083.ZeroBit7
