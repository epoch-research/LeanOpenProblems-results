import Submission.BlockLayers
import Submission.SampleRanks

/-! # Rank certificates for large-cut blocks -/
namespace Erdos184Aux
open SimpleGraph Finset Erdos184Prep
open scoped Classical

private noncomputable def reachRank {V : Type*} (N : ℕ → Finset V) (z : V) : ℕ :=
  if h : ∃ t, z ∈ N t then Nat.find h else 0

private lemma reachRank_le {V : Type*} {N : ℕ → Finset V} {z : V} {j : ℕ} (hm : z ∈ N j) :
    reachRank N z ≤ j := by
  have h : ∃ t, z ∈ N t := ⟨_, hm⟩
  rw [reachRank, dif_pos h]
  exact Nat.find_min' _ hm

private lemma mem_rank {V : Type*} {N : ℕ → Finset V} {z : V} {j : ℕ} (hm : z ∈ N j) :
    z ∈ N (reachRank N z) := by
  have h : ∃ t, z ∈ N t := ⟨_, hm⟩
  rw [reachRank, dif_pos h]
  exact Nat.find_spec h

/-- The large-cut bound and the internal degree condition give rank certificates
in the terminal blocks. The search is deterministic: use the first layer time. -/
noncomputable def searchRanks_of_large_cuts {V K : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : V → K) (E : Finset V) (a s L : ℕ)
    (hn : Fintype.card V < L * s)
    (hdeg : ∀ v ∈ E, a + s ≤ (G.neighborFinset v ∩ univ.filter (fun w ↦ f w = f v)).card)
    (hcut : ∀ i : K, ∀ A ⊆ univ.filter (fun w ↦ f w = i), a ≤ A.card →
      a ≤ ((univ.filter (fun w ↦ f w = i)) \ A).card →
      2 * Fintype.card V * s ≤ (G.interedges A ((univ.filter (fun w ↦ f w = i)) \ A)).card) :
    SearchRanks G f E s L := by
  classical
  let B (x : V) := univ.filter (fun w ↦ f w = f x)
  let N (x : V) := blockLayer G (B x) s x
  have hdeg' (x : V) (hx : x ∈ E) : a + s ≤ (blockNb G (B x) x).card := by
    apply (hdeg x hx).trans_eq
    apply congrArg Finset.card
    ext w
    simp [B, and_comm]
  have mono (x : V) : Monotone (N x) := blockLayer_mono _ _ _ _
  refine ⟨fun x ↦ N x L, fun x ↦ reachRank (N x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x _ z hz
    have hm := blockLayer_subset G (B x) s x L hz
    exact (mem_filter.mp hm).2
  · intro x _ z hz
    exact reachRank_le hz
  · intro x _ z hz hr
    have h := mem_rank hz
    rw [hr] at h
    exact ((mem_blockNb _ _ _ _).mp h).2.symm
  · intro x _ z hz hr
    let t := reachRank (N x) z - 1
    have hsuc : reachRank (N x) z = t+1 := by dsimp [t]; omega
    have hz' := mem_rank hz
    rw [hsuc] at hz'
    have hn' : z ∉ N x t := fun hm ↦ by have hle := reachRank_le hm; omega
    have hpre := blockLayer_predecessors (G := G) hz' hn'
    apply hpre.trans (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨hN, hA⟩ := (mem_blockNb _ _ _ _).mp hw
    have hth := reachRank_le hz
    exact Finset.mem_filter.mpr ⟨mono x (by omega : t ≤ L) hN, hA,
      (reachRank_le hN).trans_lt (by omega)⟩
  · intro x hx y hy heq
    have hd := hdeg' x hx
    have hre := blockLayer_reaches (G := G) (x := x) (q := s) (by omega : a ≤ (blockNb G (B x) x).card)
      (hcut (f x)) hn
    have hyB := hdeg' y hy
    have hB : B y = B x := by dsimp [B]; rw [heq]
    rw [hB] at hyB
    exact blockLayer_last_quota hre hyB

end Erdos184Aux
