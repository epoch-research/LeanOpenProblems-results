import Submission.Claims
import Submission.Capped.Step

/-! # Capped trimming for an edge-disjoint family of paths

The forbidden set consists only of connectors used so far. The invariant
charges their actual incidence counts on `D` and covers every primary edge
at a currently eligible port. Eligibility can only decrease as paths are
processed. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG
universe u
namespace Capped
variable {V : Type u} {G : SimpleGraph V}

open Classical in
private structure State (S : Finset (PathPiece G)) (D : Finset V) (K : ES V) (B L : ℕ) where
  pack : Pack G
  F : ES V
  sub : F ⊆ K
  size : F.card ≤ S.card * L
  cap : ∀ z ∈ D, load F z ≤ B
  charge : (∑ z ∈ D, load F z) ≤ 2 * S.card
  cost : pack.parts.card ≤ 3 * S.card
  used : pack.used ⊆ S.biUnion PathE ∪ F
  covers : ∀ e ∈ S.biUnion PathE, Hits (eligible D F B) e → e ∈ pack.used

private def initial (D : Finset V) (K : ES V) (B L : ℕ) : State (G := G) ∅ D K B L where
  pack := Pack.empty G
  F := ∅
  sub := empty_subset _
  size := by simp
  cap := by simp [load]
  charge := by simp [load]
  cost := by simp
  used := by simp
  covers := by simp

open Classical in
private def push {S : Finset (PathPiece G)} {p : PathPiece G} {D : Finset V}
    {K : ES V} {B L : ℕ} (a : State S D K B L) (b : Step p D K a.F B L) (hp : p ∉ S)
    (hSp : Disjoint (S.biUnion PathE) (PathE p)) (hSK : Disjoint (S.biUnion PathE) K)
    (hpK : Disjoint (PathE p) K) : State (insert p S) D K B L := by
  have hsep : Disjoint a.pack.used b.pack.used := by
    apply Disjoint.mono a.used b.used
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hSp, hSK.mono_right (b.fresh_sub.trans sdiff_subset)⟩,
       disjoint_union_right.mpr ⟨(hpK.mono_right a.sub).symm, disjoint_sdiff.mono_right b.fresh_sub⟩⟩
  refine ⟨a.pack.join b.pack hsep, a.F ∪ b.fresh, union_subset a.sub (b.fresh_sub.trans sdiff_subset),
          ?_, b.cap, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ a.F.card + b.fresh.card := card_union_le ..
      _ ≤ S.card * L + L := Nat.add_le_add a.size b.length_bound
      _ = _ := by simp [card_insert_of_notMem hp, Nat.add_mul]
  · calc
      _ ≤ ∑ z ∈ D, (load a.F z + load b.fresh z) := sum_le_sum fun z _ => load_union_le ..
      _ = _ := sum_add_distrib
      _ ≤ 2 * S.card + 2 := Nat.add_le_add a.charge b.charge
      _ = _ := by simp [card_insert_of_notMem hp, Nat.mul_add]
  · calc
      _ ≤ a.pack.parts.card + b.pack.parts.card := a.pack.card_join b.pack hsep
      _ ≤ 3 * S.card + 3 := Nat.add_le_add a.cost b.cost
      _ = _ := by simp [card_insert_of_notMem hp, Nat.mul_add]
  · rw [Pack.used_join, biUnion_insert]
    exact union_subset (a.used.trans (union_subset_union subset_union_right subset_union_left))
      (b.used.trans (union_subset_union subset_union_left subset_union_right))
  · intro e he ⟨z, hz, hze⟩
    -- A port eligible after this call was also eligible before the call.
    have hh : Hits (eligible D a.F B) e := ⟨z, eligible_anti subset_union_left hz, hze⟩
    rw [biUnion_insert] at he
    rw [Pack.used_join]
    exact (mem_union.mp he).elim (fun h => mem_union_right _ (b.covers e h hh))
      (fun h => mem_union_left _ (a.covers e h hh))

end Capped

open Capped in
/-- Capped sequential closure, with at most three pieces and at most two
port incidences charged per input path. -/
theorem cap_claim : CapClaim.{u} := by
  classical
  intro V _ G P D K B L _hB hd hK route
  have process (S : Finset (PathPiece G)) : S ⊆ P → Nonempty (State S D K B L) := by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨initial D K B L⟩
    | @insert p S hp ih =>
      intro hSP'
      obtain ⟨hpP, hSP⟩ := insert_subset_iff.mp hSP'
      obtain ⟨a⟩ := ih hSP
      have hpK := hK.mono_left (subset_biUnion_of_mem PathE hpP)
      have hSK := hK.mono_left (biUnion_subset_biUnion_of_subset_left PathE hSP)
      have hSp : Disjoint (S.biUnion PathE) (PathE p) := by
        apply Finset.disjoint_left.mpr
        intro e he hep
        obtain ⟨r, hr, her⟩ := mem_biUnion.mp he
        have hrp : r ≠ p := fun h => hp (h ▸ hr)
        exact Set.disjoint_left.mp (hd (hSP hr) hpP hrp) (List.mem_toFinset.mp her)
          (List.mem_toFinset.mp hep)
      have hsize := a.size.trans (Nat.mul_le_mul_right L (card_le_card hSP))
      obtain ⟨b⟩ := one_path p D K a.F B L hpK a.cap fun x hxp y hyp hx hy hxy =>
        route p hpP x hxp y hyp (mem_eligible.mp hx).1 (mem_eligible.mp hy).1 hxy a.F a.sub
          hsize (mem_eligible.mp hx).2 (mem_eligible.mp hy).2
      exact ⟨push a b hp hSp hSK hpK⟩
  obtain ⟨a⟩ := process P Subset.rfl
  let Y := D.filter fun x => B ≤ load a.F x
  have hYD : Y ⊆ D := filter_subset ..
  have hpay : B * Y.card ≤ 2 * P.card := calc
    _ = ∑ _x ∈ Y, B := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ Y, load a.F x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x ∈ D, load a.F x := sum_le_sum_of_subset hYD
    _ ≤ _ := a.charge
  refine ⟨a.pack, a.F, Y, a.sub, a.size, a.cap, hYD, hpay, a.cost, a.used, ?_⟩
  intro e he ⟨x, hx, hxe⟩
  obtain ⟨hxD, hxY⟩ := mem_sdiff.mp hx
  have hl : load a.F x < B := lt_of_not_ge (fun h => hxY (mem_filter.mpr ⟨hxD, h⟩))
  exact a.covers e he ⟨x, mem_eligible.mpr ⟨hxD, hl⟩, hxe⟩

end EG
