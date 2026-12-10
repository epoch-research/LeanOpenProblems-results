import Submission.Weighting
import Submission.DenseCore
import Submission.RestrictCut

/-! ## Heavy-degree core localized in a small-neighborhood region -/

namespace EG184
open SimpleGraph EGReduction Erdos184.Cut Erdos184.Weighting
open scoped Classical

variable {V : Type*} [Fintype V]

lemma degWithin_eq {G : SimpleGraph V} {v : V} {P : Finset V}
    (hN : G.neighborFinset v ⊆ P) : degWithin G P v = G.degree v := by
  classical
  unfold degWithin degree
  congr 1; ext u
  exact ⟨fun hu ↦ (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2,
    fun hu ↦ Finset.mem_filter.mpr ⟨hN hu, (G.mem_neighborFinset v u).mp hu⟩⟩

lemma inside_degree_eq {G : SimpleGraph V} {v : V} {K : Finset V} (hv : v ∈ K) :
    (inside G K).degree v = degWithin G K v := by
  classical
  unfold degWithin degree
  congr 1; ext u
  simp [inside_adj, hv, and_comm]

/-- When an endpoint set is large but has small total weight, extract a dense core
    and a substantial marked set in it whose full neighborhoods are captured locally. -/
theorem weighted_core {G : SimpleGraph V} {R P S : Finset V}
    (hR : R.Nonempty) (hRP : R ⊆ P) (hsize : P.card ≤ 8 * R.card)
    (hn : ∀ v ∈ R, G.neighborFinset v ⊆ P)
    (hSR : S ⊆ R) (hSlarge : R.card ≤ 2 * S.card)
    (hdeg : ∀ v ∈ S, threshold R.card ≤ G.degree v) :
    ∃ K ⊆ P, ∃ T ⊆ K, T.Nonempty ∧ T ⊆ R ∧ P.card ≤ 32*T.card ∧
      (∀ v ∈ K, (K.card : ℝ)^q ≤ (inside G K).degree v) := by
  classical
  let u : ℝ := (16 * (R.card : ℝ))^q
  have hr : 0 < R.card := Finset.card_pos.mpr hR
  have hu : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 16*R.card by omega))
    (by norm_num [q])
  let l : ℕ := ⌈u⌉₊
  have hl₀ : 0 < l := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hu)
  have hceil : (l:ℝ) ≤ u+1 := (Nat.ceil_lt_add_one (by linarith : 0≤u)).le
  have hhigh v (hv : v ∈ S) : 64*l ≤ degWithin G P v := by
    rw [degWithin_eq (hn v (hSR hv))]
    have h := hdeg v hv
    change 1000*u ≤ _ at h
    exact_mod_cast (show 64*(l:ℝ) ≤ G.degree v by linarith)
  have hscale : 4*l*P.card ≤ 64*l*S.card := by
    have hSP : P.card ≤ 16 * S.card := by omega
    nlinarith [Nat.mul_le_mul_left (4*l) hSP]
  obtain ⟨K, hKP, hmin, hLarge⟩ := denseCore G P S (hSR.trans hRP) (64*l) l
    (by omega) hhigh hscale
  have hT : 0 < (S ∩ K).card := by omega
  refine ⟨K,hKP,S∩K,Finset.inter_subset_right,Finset.card_pos.mp hT,Finset.inter_subset_left.trans hSR,by omega,?_⟩
  intro v hv
  rw [inside_degree_eq hv]
  have hkp : K.card ≤ P.card := Finset.card_le_card hKP
  have hk : (K.card:ℝ) ≤ 16 * R.card := by exact_mod_cast (show K.card ≤ 16 * R.card by omega)
  exact (Real.rpow_le_rpow (by positivity) hk (by norm_num [q])).trans
    ((Nat.le_ceil u).trans (Nat.cast_le.mpr <| hmin v hv))

end EG184
