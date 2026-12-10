import Submission.PathFamilyOrientation
import Submission.PathFamilyRanks

/-! Link incoming edges to the outgoing edge one block lower in the same slot. -/
namespace EG.PF
open Finset

variable {E : ES} {S : VS}

private theorem between_of_slot (h : On E S) {e f : E} {a b : Bool}
    (hp : slot e (!a) = slot f b) (hw : width f < width e) :
    Inside (vertex e a) (vertex e (!a)) (vertex f (!b)) := by
  have he := (h _ e.property).1
  have hf := (h _ f.property).1
  cases a <;> cases b <;> simp [slot, vertex, Inside, width] at * <;> omega

/-- Build a partial, one-to-one successor relation. With widths ranked in
increasing order, every turn goes from block `j+1` to block `j`. -/
theorem routing (h : On E S) : Nonempty (Routing E S) := by
  classical
  obtain ⟨d, ho, hi⟩ := orient (block (E := E)) (fun e he => Bool.false_ne_true (congrArg (fun b : Block => b.1.1) he)) (block_cap h)
  let outB (i : E) := block i (d i)
  let inB (i : E) := block i (!(d i))
  let R (i j : E) := inB i = ((outB j).1, (outB j).2 + 1)
  have hslot {i j} (ht : R i j) : slot i (!(d i)) = slot j (d j) := congrArg Prod.fst ht
  have shrink {i j} (ht : R i j) : width j < width i := by
    have hb : rank i (!(d i)) / 2 = rank j (d j) / 2 + 1 := congrArg Prod.snd ht
    exact (rank_lt_iff (hslot ht).symm).mp (by omega)
  have occupied (e : E) (s : Bool) : 2 * (block e s).2 < (widths E (block e s).1).card := by
    have := rank_lt_size e s
    change 2 * (rank e s / 2) < (widths E (slot e s)).card; omega
  -- If the next larger block is full it provides a predecessor.
  have source_limit {i} (his : i ∈ sources R) : (widths E (outB i).1).card ≤ 2*(outB i).2 + 3 := by
    by_contra! H
    have hO : Function.Injective (fun e : E => block e (!(!(d e)))) := by simpa only [Bool.not_not] using ho
    obtain ⟨j, hj⟩ := full_chosen (fun e => !(d e)) hO (outB i).1 ((outB i).2+1) (by omega)
    exact mem_sources.mp his j hj
  -- Every block below an occupied block is full, so a sink uses block zero.
  have sink_zero {i} (his : i ∈ sinks R) : (inB i).2 = 0 := by
    by_contra H
    have hb : 2*(inB i).2 < (widths E (inB i).1).card := occupied i _
    obtain ⟨j, hj⟩ := full_chosen d hi (inB i).1 ((inB i).2-1) (by omega)
    apply mem_sinks.mp his j
    change outB j = _ at hj
    change inB i = ((outB j).1, (outB j).2+1)
    rw [hj]; exact Prod.ext rfl (by dsimp; omega)
  have hv (i : E) (s : Bool) : vertex i s ∈ S := by
    cases s with
    | false => exact (h _ i.property).2.1
    | true => exact (h _ i.property).2.2
  refine ⟨{
    src := fun i => vertex i (d i)
    dst := fun i => vertex i (!(d i))
    src_mem := fun i => hv i _
    dst_mem := fun i => hv i _
    diff := ?_
    edge_eq := ?_
    turn := R
    next_uniq := ?_
    prev_uniq := fun ht ht' => hi (ht.trans ht'.symm)
    fit := fun ht => congrArg Prod.snd (hslot ht)
    inside := fun ht => between_of_slot h (hslot ht) (shrink ht)
    shrink := shrink
    start_bound := ?_
    end_bound := ?_ }⟩
  · intro i
    have hh := (h _ i.property).1
    cases d i <;> simp [vertex] <;> omega
  · intro i
    have hh := (h _ i.property).1.le
    cases d i <;> simp [vertex, ed, min_eq_left hh, min_eq_right hh, max_eq_left hh, max_eq_right hh]
  · intro i j k h1 h2
    have H := h1.symm.trans h2
    have hs := congrArg Prod.fst H
    have hn := congrArg Prod.snd H
    exact ho (Prod.ext hs (Nat.succ.inj hn))
  · -- At a fixed vertex, the side and parity of the block identify a source:
    -- only the largest and second-largest block can supply one.
    intro x
    let code (i : E) : Bool × Fin 2 := (d i, ⟨(outB i).2 % 2, Nat.mod_lt _ (by decide)⟩)
    refine (card_le_card_of_injOn (t := univ) code (fun i _ => mem_univ _) ?_).trans (by simp)
    intro i hI j hJ heq
    obtain ⟨hsi, hix⟩ := mem_filter.mp hI
    obtain ⟨hsj, hjx⟩ := mem_filter.mp hJ
    have hsides := congrArg Prod.fst heq
    have hs : (outB i).1 = (outB j).1 := Prod.ext hsides (hix.trans hjx.symm)
    have hsize := congrArg (fun k => (widths E k).card) hs
    have hp : (outB i).2 % 2 = (outB j).2 % 2 := congrArg (fun c : Bool × Fin 2 => c.2.val) heq
    have hki : 2*(outB i).2 < (widths E (outB i).1).card := occupied i _
    have hkj : 2*(outB j).2 < (widths E (outB j).1).card := occupied j _
    have hli := source_limit hsi
    have hlj := source_limit hsj
    apply ho (Prod.ext hs ?_)
    change (outB i).2 = (outB j).2; omega
  · intro x
    refine (card_le_card_of_injOn (t := univ) (fun i => !(d i)) (fun i _ => mem_univ _) ?_).trans (by simp)
    intro i hI j hJ heq
    obtain ⟨hsi, hix⟩ := mem_filter.mp hI
    obtain ⟨hsj, hjx⟩ := mem_filter.mp hJ
    exact hi (Prod.ext (Prod.ext heq (hix.trans hjx.symm)) ((sink_zero hsi).trans (sink_zero hsj).symm))

end EG.PF
