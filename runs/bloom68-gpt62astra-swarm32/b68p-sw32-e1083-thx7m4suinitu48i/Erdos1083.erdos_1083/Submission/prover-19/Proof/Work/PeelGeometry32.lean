import Submission.Proof.Work.PolarPeelMark32
import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.CanonicalPromote

/-! # Proper cuts for the actual polar peel

A failed pairing on two subspaces supplies one covector which cuts the tested space
properly and vanishes on every incident subspace. A canonical hyperplane section needs
at most two lower-order carriers; an ordinary linear section needs at most one. These
statements concern the entire subspaces, independently of any finite edge selection.
-/

namespace Erdos1083.PolarPeel32
open PolarClaims5 Finset

section Canonical
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

/-- Nested real canonical carriers of the same intrinsic order agree. -/
theorem unique_realCanon (hs : B.IsSymm) : Unique (RealCanon B) := by
  intro i U J hU hJ hle
  exact QuadricCore.Carrier.eq_of_le_of_same_order hU hJ hs hle

/-- Tag each actual piece of the canonical section with its intrinsic order. -/
theorem hyperCut_realCanon (hs : B.IsSymm) : HyperCut (RealCanon B) 2 := by
  classical
  intro q J hJ ℓ hℓ
  obtain ⟨S, hcard, hS, hcover⟩ := QuadricCore.Carrier.hyperplane_pieces hJ hs hℓ
  let tag (K : Space V) : ℕ × Space V := (QuadricCore.geomOrder B K, K)
  have tagged {K : Space V} (hK : K ∈ S) :
      QuadricCore.geomOrder B K < q ∧ RealCanon B (QuadricCore.geomOrder B K) K := by
    obtain ⟨_, k, hk, hC⟩ := hS K hK
    rw [hC.geomOrder_eq]
    exact ⟨hk, hC⟩
  refine ⟨S.image tag, card_image_le.trans hcard, ?_, ?_⟩
  · intro t ht
    obtain ⟨K, hK, rfl⟩ := mem_image.mp ht
    exact tagged hK
  · intro j U hU hUJ hUker
    obtain ⟨K, hK, hUK⟩ := hcover j U hU (le_inf hUJ hUker)
    exact ⟨tag K, mem_image_of_mem _ hK,
      QuadricCore.Carrier.order_le_of_le hU (tagged hK).2 hs hUK, hUK⟩

end Canonical

/-- Use precisely `J ⊓ ℓ.ker` when it has positive vector rank. When the rank is
zero, no projective carrier can survive, so the covering family is empty. -/
theorem hyperCut_linear {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    HyperCut (LinearCarrier (V := V)) 1 := by
  classical
  intro q J hJ ℓ hℓ
  let K : Space V := J ⊓ ℓ.ker
  have hlt : K < J := inf_lt_left.mpr hℓ
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  change Module.finrank ℝ J = q + 1 at hJ
  by_cases hz : Module.finrank ℝ K = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro j U hU hUJ hUker
    have := Submodule.finrank_mono (show U ≤ K from le_inf hUJ hUker)
    change Module.finrank ℝ U = j + 1 at hU
    omega
  · let t : ℕ × Space V := (Module.finrank ℝ K - 1, K)
    refine ⟨{t}, by simp, ?_, ?_⟩
    · intro s hs
      obtain rfl := mem_singleton.mp hs
      change Module.finrank ℝ K - 1 < q ∧ Module.finrank ℝ K = Module.finrank ℝ K - 1 + 1
      omega
    · intro j U hU hUJ hUker
      have hUK : U ≤ K := le_inf hUJ hUker
      have := Submodule.finrank_mono hUK
      change Module.finrank ℝ U = j + 1 at hU
      exact ⟨t, mem_singleton_self _, (by change j ≤ Module.finrank ℝ K - 1; omega), hUK⟩

section Detection
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- One nonzero paired entry provides a detector in either orientation. -/
private theorem detects_pairing (A : V →ₗ[ℝ] Dual W) {F : Space V → Space W → Prop}
    (hf : ∀ U S, F U S ↔ ∀ u ∈ U, ∀ s ∈ S, A u s = 0) :
    Detects F ∧ Detects (flip F) := by
  constructor
  · intro J S hn
    rw [hf] at hn
    push Not at hn
    obtain ⟨u, hu, s, hs, hne⟩ := hn
    exact ⟨A.flip s, fun h => hne (h hu), fun U hU v hv => (hf U S).mp hU v hv s hs⟩
  · intro J S hn
    change ¬ F S J at hn
    rw [hf] at hn
    push Not at hn
    obtain ⟨s, hs, u, hu, hne⟩ := hn
    exact ⟨A s, fun h => hne (h hu), fun U hU v hv => (hf S U).mp hU s hs v hv⟩

/-- Test on the left side of the given form, without interchanging its entries. -/
theorem detects_perp (B : LinearMap.BilinForm ℝ V) : Detects (Perp B) :=
  (detects_pairing B (perp_iff B)).1

/-- Test on the right side; the detector does not need symmetry either. -/
theorem detects_flip_perp (B : LinearMap.BilinForm ℝ V) : Detects (flip (Perp B)) :=
  (detects_pairing B (perp_iff B)).2

/-- A vector on which a red covector fails gives evaluation on the red dual space. -/
theorem detects_annihilates : Detects (Annihilates (V := V)) :=
  (detects_pairing (LinearMap.id : Dual V →ₗ[ℝ] Dual V) annihilates_iff).1

/-- On the blue side the failing red covector is itself the detector. -/
theorem detects_flip_annihilates : Detects (flip (Annihilates (V := V))) :=
  (detects_pairing (LinearMap.id : Dual V →ₗ[ℝ] Dual V) annihilates_iff).2

end Detection

section Laws
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V} {p e : ℕ}

theorem cutLaw_perp (hs : B.IsSymm) : CutLaw (RealCanon B) p e (Perp B) 2 :=
  cutLaw_of_hyperCut (hyperCut_realCanon hs) (detects_perp B)

theorem cutLaw_flip_perp (hs : B.IsSymm) : CutLaw (RealCanon B) p e (flip (Perp B)) 2 :=
  cutLaw_of_hyperCut (hyperCut_realCanon hs) (detects_flip_perp B)

theorem cutLaw_annihilates : CutLaw LinearCarrier p e (Annihilates (V := V)) 1 :=
  cutLaw_of_hyperCut hyperCut_linear detects_annihilates

theorem cutLaw_flip_annihilates (hs : B.IsSymm) :
    CutLaw (RealCanon B) p e (flip (Annihilates (V := V))) 2 :=
  cutLaw_of_hyperCut (hyperCut_realCanon hs) detects_flip_annihilates

end Laws
end Erdos1083.PolarPeel32
