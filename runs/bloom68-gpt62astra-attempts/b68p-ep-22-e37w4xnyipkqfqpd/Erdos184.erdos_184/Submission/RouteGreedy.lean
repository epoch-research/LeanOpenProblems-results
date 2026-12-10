import Submission.RoutePack
import Submission.RoutePrune

/-! # One fresh slice halves the number of pending demands -/

namespace EG.Routing
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- This holds for *every* stopped batch, regardless of how feasible pairs and simple
paths were selected. The deletion budget contains only paths from this pass. -/
theorem Stopped.halves {E : Edges V} {Q : Finset V} {I : Finset ℕ} {a b : ℕ → V}
    {n D : ℕ} {α u : ℝ} (s : Stopped E Q (lengthBound n α) I a b)
    (hQn : Q.card ≤ n) (hα : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hcut : Cut E Q α u)
    (hfit : 10 * (lengthBound n α : ℝ) * D ≤ α*u)
    (ht : Terminals I a b Q) (hd : LoadBound I a b Q D) : 2*(I \ s.routed).card ≤ I.card := by
  let ℓ := lengthBound n α
  let F := used s.routed s.paths
  let R := I \ s.routed
  change 10 * (ℓ:ℝ) * D ≤ α*u at hfit
  have hFN : F.card ≤ ℓ * I.card := s.batch.used_le.trans (Nat.mul_le_mul_left _ (card_le_card s.subset))
  have hF : sz F ≤ (ℓ:ℝ)*sz I := by
    simp only [EG.sz,ElementaryBucketSampling.sz]; exact_mod_cast hFN
  have htot : 2*sz I ≤ sz Q * D := by
    simp only [EG.sz,ElementaryBucketSampling.sz]; exact_mod_cast twice_card_le ht hd
  have hℓ : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hQ : 0 ≤ sz Q := Nat.cast_nonneg _
  have hz : sz F/u ≤ α*sz Q/20 := by
    apply (div_le_iff₀ hu).mpr
    nlinarith only [hF, mul_le_mul_of_nonneg_left htot hℓ, mul_le_mul_of_nonneg_right hfit hQ]
  obtain ⟨P,hPQ,hP,hshort⟩ := shortPaths_after_deletion E F Q hQn hα hα1 hu hcut hz
  have hhit (i : ℕ) (hi : i ∈ R) : a i ∈ P ∨ b i ∈ P := by
    by_contra! hmiss
    obtain ⟨ha,hb⟩ := ht i (mem_sdiff.mp hi).1
    obtain ⟨l,hl⟩ := hshort _ (mem_sdiff.mpr ⟨ha,hmiss.1⟩) _ (mem_sdiff.mpr ⟨hb,hmiss.2⟩)
    exact s.stuck i hi ⟨l,hl.mono Subset.rfl sdiff_subset⟩
  have hr : sz R ≤ sz P * D := by
    simp only [EG.sz,ElementaryBucketSampling.sz]; exact_mod_cast card_le_of_touching hd (sdiff_subset : R ⊆ I) hPQ hhit
  have hP' := (le_div_iff₀ hu).mp hP
  have hfit' : 2*(ℓ:ℝ)*D ≤ u := by
    nlinarith only [hfit, mul_le_mul_of_nonneg_right hα1 hu.le, mul_nonneg hℓ hD]
  have hh : 2*sz R ≤ sz I := by
    apply (mul_le_mul_iff_left₀ hu).mp
    nlinarith only [mul_le_mul_of_nonneg_right hr hu.le, mul_le_mul_of_nonneg_right hP' hD,
      mul_le_mul_of_nonneg_right hF hD, mul_le_mul_of_nonneg_right hfit' (show 0 ≤ sz I from Nat.cast_nonneg _)]
  change 2*R.card ≤ I.card
  simp only [EG.sz,ElementaryBucketSampling.sz] at hh
  exact_mod_cast hh

/-- The one-slice result, packaged as an edge-disjoint family on the routed indices. -/
theorem greedy_halving {E : Edges V} {Q : Finset V} {I : Finset ℕ} {a b : ℕ → V}
    {n D : ℕ} {α u : ℝ} (hQn : Q.card ≤ n) (hα : 0 < α) (hα1 : α ≤ 1)
    (hu : 0 < u) (hcut : Cut E Q α u) (hfit : 10 * (lengthBound n α : ℝ) * D ≤ α*u)
    (ht : Terminals I a b Q) (hd : LoadBound I a b Q D) :
    ∃ J ⊆ I, 2*(I \ J).card ≤ I.card ∧ ∃ f, Batch E Q (lengthBound n α) J a b f := by
  let s := greedyBatch E Q (lengthBound n α) I a b
  exact ⟨s.routed,s.subset,s.halves hQn hα hα1 hu hcut hfit ht hd,s.paths,s.batch⟩

end
end EG.Routing
