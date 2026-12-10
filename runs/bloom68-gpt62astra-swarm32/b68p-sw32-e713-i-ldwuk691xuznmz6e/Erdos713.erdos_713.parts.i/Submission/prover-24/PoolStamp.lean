import Submission.Reservoir
import Submission.ReservoirLift

/-! # Reservoir extraction to seeded embedding, with optional row pruning -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos713.Reservoir

universe u v w
variable {V : Type u} {P : Type v} {T : Type w} [Fintype V] [Fintype P] [Fintype T]
  {G : SimpleGraph V} [DecidableRel G.Adj] {p u m : ℕ} (S : GraphPools G p u)

lemma GraphPools.edgesAt {U' : V → Finset V} (hU : ∀ a, U' a ⊆ S.U a) (a : V) :
    ReservoirLift.EdgesAt G U' S.D S.W a :=
  ⟨fun x hx ↦ (G.mem_neighborFinset a x).mp (S.usub a (hU a hx)),
   fun z hz ↦ (G.mem_neighborFinset a z).mp (S.dsub a hz),
   fun x _ z _ w hw ↦ S.edges a x z w hw⟩

lemma GraphPools.listsAt {U' : V → Finset V} (hU : ∀ a, U' a ⊆ S.U a) (a : V) :
    ReservoirLift.ListsAt U' S.D S.W a :=
  ⟨fun x hx ↦ S.five a x (hU a hx), fun x hx ↦ S.clear a x (hU a hx), fun x hx ↦ S.within a x (hU a hx)⟩

lemma GraphPools.load' {U' : V → Finset V} (hU : ∀ a, U' a ⊆ S.U a) {a x : V} (hx : x ∈ U' a) :
    (ReservoirLift.conflicts U' (ReservoirLift.mask S.D S.W) a x).card ≤ u := by
  apply (Finset.card_le_card ?_).trans (S.conflict a x (hU a hx))
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hy,hw⟩
  exact Finset.mem_filter.mpr ⟨hU a hy, fun h ↦ hw h.symm⟩

/-- After graph-level pool extraction and core seed selection, the free host is impossible.
    Pool pruning `U'⊆U` is entirely arbitrary. -/
theorem GraphPools.contains_of_seed {U' : V → Finset V} (hU : ∀ a, U' a ⊆ S.U a)
    {inc : P → T → Prop} {slot : P → T → Fin m}
    (s : ReservoirLift.Seed inc G U' (ReservoirLift.mask S.D S.W))
    (slots : ReservoirLift.SlotsInjective inc slot)
    (hroom : ∀ i, ReservoirLift.baseSize P T m + m*u ≤ (U' (s.anchor i)).card)
    (hsize : m + (m+1)*ReservoirLift.graphSize P T m ≤ p) :
    ReservoirLift.graph inc slot ⊑ G := by
  have hrD (i : P) : m+(m+1)*ReservoirLift.graphSize P T m ≤ (S.D (s.anchor i)).card := by
    have hpPos : 0 < ReservoirLift.baseSize P T m := by
      apply Fintype.card_pos_iff.mpr
      exact ⟨(.inl (.inl i) : ReservoirLift.BaseKey P T m)⟩
    have hm : 0 < (U' (s.anchor i)).card := hpPos.trans_le ((Nat.le_add_right ..).trans (hroom i))
    rw [S.dcard _ <| (Finset.card_pos.mp hm).mono (hU _)]
    exact hsize
  obtain ⟨o,_⟩ := ReservoirLift.lift s slots (fun i ↦ S.edgesAt hU (s.anchor i))
    (fun i ↦ S.listsAt hU (s.anchor i)) hroom (fun _ _ hx ↦ S.load' hU hx) hrD
  exact ⟨o.copy⟩

/-- Keep only rows large enough to fill unused active slots. -/
noncomputable def GraphPools.prune (k : ℕ) (a : V) := if k ≤ (S.U a).card then S.U a else ∅
lemma GraphPools.prune_sub (k : ℕ) (a : V) : S.prune k a ⊆ S.U a := by
  unfold prune; split_ifs <;> simp
lemma GraphPools.prune_room {k : ℕ} {a : V} (h : (S.prune k a).Nonempty) : k ≤ (S.prune k a).card := by
  unfold prune at *; split_ifs at * <;> simp_all
lemma GraphPools.sum_le_pruned (k : ℕ) : (∑ a, (S.U a).card) ≤ (∑ a, (S.prune k a).card) + (Fintype.card V)*k := by
  have h (a : V) : (S.U a).card ≤ (S.prune k a).card + k := by unfold prune; split_ifs <;> simp_all; omega
  simpa [sum_add_distrib] using Finset.sum_le_sum (s:=univ) (fun a _ ↦ h a)

end Erdos713.Reservoir
