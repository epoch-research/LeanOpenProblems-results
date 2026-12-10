import Submission.CleanAbundance
import Submission.SubpathCount
import Submission.PathLower

/-! # From negligible heavy endpoint pairs to many clean long paths -/

namespace Erdos571.CleanAbund

open SimpleGraph

/-- Negligibility of the paths projecting to an endpoint pair with many admissible paths,
uniformly in each almost regular host not containing the forbidden graph. -/
def FewExceptional {W : Type*} (k K : ℕ) (H' : SimpleGraph W) : Prop :=
  ∀ j, 2 ≤ j → j ≤ k → ∀ B r, ∃ C e : ℕ, ∀ {U : Type} [Fintype U] [Nonempty U]
    (G : SimpleGraph U) [DecidableRel G.Adj], G.IsBipartite → H'.Free G →
    ∀ d : ℕ, e ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    ∀ S : Finset (Fin (j+1) → U), (∀ p ∈ S, PathCount.IsWalk G p ∧ Function.Injective p) →
      bounded S (j-1) B → r*(exceptional S C).card ≤ Fintype.card U*d^j

/-- Under the short heavy-family estimates there are many long paths, simultaneously clean
on all segments of edge-length at most `k`. -/
theorem clean_of_few {W : Type*} {k K : ℕ} {H' : SimpleGraph W} (hc : FewExceptional k K H') :
    ∃ B D Q : ℕ, 0 < B ∧ 0 < Q ∧ ∀ {U : Type} [Fintype U] [Nonempty U]
      (G : SimpleGraph U) [DecidableRel G.Adj], G.IsBipartite → H'.Free G →
      ∀ d : ℕ, D ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
      ∃ S : Finset (Fin (k+2+1) → U), (∀ p ∈ S, PathCount.IsWalk G p ∧ Function.Injective p) ∧
        bounded S k B ∧ Fintype.card U*d^(k+2) ≤ Q*S.card := by
  classical
  let eta (j B r : ℕ) (C e : ℕ) := ∀ {U : Type} [Fintype U] [Nonempty U]
    (G : SimpleGraph U) [DecidableRel G.Adj], G.IsBipartite → H'.Free G →
    ∀ d : ℕ, e ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    ∀ S : Finset (Fin (j+1) → U), (∀ p ∈ S, PathCount.IsWalk G p ∧ Function.Injective p) →
      bounded S (j-1) B → r*(exceptional S C).card ≤ Fintype.card U*d^j
  have h : ∀ j B r : ℕ, ∃ C e : ℕ, 2 ≤ j → j ≤ k → eta j B r C e := by
    intro j B r
    by_cases hj : 2 ≤ j ∧ j ≤ k
    · obtain ⟨C,e,hjk⟩ := hc j hj.1 hj.2 B r
      exact ⟨C,e,fun _ _ => hjk⟩
    · exact ⟨0,0,fun ha hb => (hj ⟨ha,hb⟩).elim⟩
  choose cut deg hh using h
  obtain ⟨B,e,Q,hB,hQ,hUniform⟩ := uniform.{0} k (k+2) K (2^(k+2)) (by omega) cut deg
  refine ⟨B, max e (2*(k+2)), Q, hB, hQ, ?_⟩
  intro U _ _ G _ hb hf d hd hdeg
  let P := PathCount.simplePathSet G
  have hpath {j : ℕ} {p : Fin (j+1) → U} (hp : p ∈ P j) : PathCount.IsWalk G p ∧
      Function.Injective p := (PathCount.mem_simplePathSet ..).mp hp
  have hzero : 2*(k+2) ≤ d := (le_max_right ..).trans hd
  have hdata : HostData k (k+2) K (2^(k+2)) (Fintype.card U) d cut deg P := by
    constructor
    · exact PathCount.initial_path_lower G (k+2) d hzero (fun v => by convert! (hdeg v).1)
    · intro a j ha p hp
      apply (PathCount.mem_simplePathSet ..).mpr
      exact ⟨(hpath hp).1.slice a j ha, PathCount.slice_injective (hpath hp).2 a j ha⟩
    · intro a j ha S hS F hF
      exact PathCount.card_le_of_slice G ha (fun v => by convert! (hdeg v).2) S F
        (fun p hp => (hpath (hS hp)).1) hF
    · intro j hj hk B r hlarge S hS hbnd
      exact (hh j B r hj hk) G hb hf d hlarge hdeg S (fun p hp => hpath (hS hp)) hbnd
  obtain ⟨S,hS,hs1,hs2⟩ := hUniform P hdata ((le_max_left ..).trans hd)
  exact ⟨S,fun p hp => hpath (hS hp),hs1,hs2⟩

end Erdos571.CleanAbund
