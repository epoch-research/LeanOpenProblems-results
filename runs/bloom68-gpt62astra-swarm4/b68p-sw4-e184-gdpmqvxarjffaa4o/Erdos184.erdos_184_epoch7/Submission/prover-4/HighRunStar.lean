import Submission.HighStageDefs
import Submission.HighClosure

/-! # Closing the short star paths in one routing batch -/

namespace EG.High

open Finset SimpleGraph

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}

private theorem absorb_factor {a r : ℕ} (ha : a ≤ r) (k : ℕ) : a * r^k ≤ r^(k+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ ha

set_option exponentiation.threshold 1040 in
private theorem star_job_bounds {lab : V → K} {L : Finset K} {C : K → Finset V}
    {H : K → SimpleGraph V} (paths : StarPaths lab L C H) {r : ℕ}
    (hr : 64 ≤ r) (hmax : Fintype.card V ≤ r^1001) (hZ : ∑ q ∈ L, (C q).card ≤ r^416) :
    Fintype.card (Fin paths.n) ≤ r^1038 ∧
    (∀ z : V, (univ.filter fun i => (paths.path i).start = z ∨ (paths.path i).stop = z).card ≤ r^680) ∧
    ∀ i, (interior (paths.path i)).card ≤ r^450 := by
  have hrpos : 0 < r := by omega
  refine ⟨?_, ?_, ?_⟩
  · calc
      Fintype.card (Fin paths.n) = paths.n := Fintype.card_fin _
      _ ≤ 3 * Fintype.card V := paths.count_le
      _ ≤ 3 * r^1001 := Nat.mul_le_mul_left _ hmax
      _ ≤ r^1002 := absorb_factor (by omega) 1001
      _ ≤ r^1038 := Nat.pow_le_pow_right hrpos (by decide)
  · intro z
    calc
      _ ≤ 3 := paths.ends_le z
      _ ≤ r^1 := by rw [pow_one]; omega
      _ ≤ r^680 := Nat.pow_le_pow_right hrpos (by decide)
  · intro i
    calc
      (interior (paths.path i)).card ≤ (paths.path i).walk.support.toFinset.card :=
        card_le_card fun _ hz => List.mem_toFinset.mpr (mem_interior.mp hz).1
      _ ≤ (paths.path i).walk.support.length := List.toFinset_card_le _
      _ = (paths.path i).walk.length + 1 := Walk.length_support _
      _ ≤ 2 * r^416 + 2 := by have := paths.length_le i; omega
      _ ≤ 4 * r^416 := by have := Nat.one_le_pow 416 r hrpos; omega
      _ ≤ r^417 := absorb_factor (by omega) 416
      _ ≤ r^450 := Nat.pow_le_pow_right hrpos (by decide)

set_option exponentiation.threshold 1040 in
private theorem star_bad_budget {r Z : ℕ} (hr : 64 ≤ r) (hZ : Z ≤ r^416) :
    3 * Z * (2 * Z + 1) ≤ r^1000 := by
  have hrpos : 0 < r := by omega
  have hone := Nat.one_le_pow 416 r hrpos
  have hscale : 3 * r^416 ≤ r^417 := absorb_factor (by omega) 416
  calc
    _ ≤ r^417 * r^417 := Nat.mul_le_mul ((Nat.mul_le_mul_left _ hZ).trans hscale)
      ((show 2 * Z + 1 ≤ 3 * r^416 by omega).trans hscale)
    _ = r^(417+417) := (Nat.pow_add ..).symm
    _ ≤ r^1000 := Nat.pow_le_pow_right hrpos (by decide)

omit [Fintype V] in
/-- Add one packet per new edge without changing the rest of a packing. -/
private theorem extend_by_singletons {goal : SimpleGraph V} {P : Finset (Finset (Sym2 V))}
    {B : Finset (Sym2 V)} (hP : IsPacking goal P) (hB : (↑B : Set (Sym2 V)) ⊆ goal.edgeSet)
    (hd : Disjoint B (packed P)) :
    ∃ Q, IsPacking goal Q ∧ Q.card ≤ P.card + B.card ∧ packed Q = packed P ∪ B := by
  let S := B.image (singleton : Sym2 V → Finset (Sym2 V))
  refine ⟨P ∪ S, ⟨?_, ?_⟩, (card_union_le ..).trans (Nat.add_le_add_left card_image_le _), ?_⟩
  · intro E hE
    rcases mem_union.mp hE with hp | hs
    · exact hP.1 E hp
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hs
      refine ⟨.inl (card_singleton _), ?_⟩
      intro f hf
      exact (mem_singleton.mp hf).symm ▸ hB he
  · rw [coe_union]
    refine hP.2.union (pairwiseDisjoint_range_singleton.subset coe_image_subset_range) ?_
    intro E hE F hF _
    obtain ⟨e, he, rfl⟩ := mem_image.mp hF
    refine disjoint_singleton_right.mpr fun hin => disjoint_left.mp hd he ?_
    simp only [packed, mem_biUnion, id_eq]
    exact ⟨E, hE, hin⟩
  · ext e
    simp only [packed, S, union_biUnion, image_biUnion, id_eq, biUnion_singleton_eq_self, mem_union]

/-- Close all the good star paths with a single oracle call, and pack the bad edges
as singletons. Only non-star edges are charged to the fresh local footprint. -/
theorem runStar (G goal : SimpleGraph V) (lab : V → K) (L : Finset K) (R : Finset V)
    (C : K → Finset V) (H : K → SimpleGraph V) (paths : StarPaths lab L C H)
    (r t : ℕ) (U : Finset (Sym2 V)) (St : ℕ → Finset (Sym2 V) → Prop)
    (hr : 64 ≤ r) (hmin : r^1000 ≤ Fintype.card V) (hmax : Fintype.card V ≤ r^1001)
    (hZ : ∑ q ∈ L, (C q).card ≤ r^416) (hroute : BatchOracle.{u,v,0} G lab L R r St)
    (ht : t ≤ 10) (hU : St t U) (hstar : ∀ q ∈ L, H q ≤ goal)
    (hcross : ∀ q ∈ L, ∀ e ∈ (H q).edgeSet, ¬(Sym2.map lab e).IsDiag)
    (hloc : ∀ e ∈ G.edgeSet, e ∉ U → LocalEdge lab R univ e → e ∈ goal.edgeSet) :
    Nonempty (StarResult H goal lab L R U t St) := by
  obtain ⟨hcount, hload, hwidth⟩ := star_job_bounds paths hr hmax hZ
  obtain ⟨A, hcon, hgraph, hmono, hfeet, hclear, hdis, hstate⟩ :=
    hroute (J := Fin paths.n) (fun i => (paths.path i).start) (fun i => (paths.path i).stop)
      (fun i => interior (paths.path i)) t U ht hU hcount hload hwidth
      (fun i => (paths.end_labels i).1.symm ▸ paths.tag_mem i)
      (fun i => (paths.end_labels i).1.trans (paths.end_labels i).2.symm)
  let old (e : Sym2 V) := ∃ q ∈ L, e ∈ (H q).edgeSet
  have primary (i) {e} (he : e ∈ pe (paths.path i)) : old e :=
    ⟨paths.tag i, paths.tag_mem i, paths.edge_subset i he⟩
  have oldReal {e} (he : old e) : e ∈ goal.edgeSet := by
    obtain ⟨q, hq, heq⟩ := he
    exact edgeSet_mono (hstar q hq) heq
  have nonmono {e} (he : old e) : ¬(Sym2.map lab e).IsDiag := by
    obtain ⟨q, hq, heq⟩ := he
    exact hcross q hq e heq
  have fresh (i) {e} (he : e ∈ A i) : e ∉ U := disjoint_left.mp (hclear i) he
  have localA (i) {e} (he : e ∈ A i) : LocalEdge lab R univ e :=
    ⟨(hmono i e he).1, (hmono i e he).2, fun z _ => .inr (mem_univ z)⟩
  have sep (i) : Disjoint (interior (paths.path i)) (feet (A i)) := by
    refine disjoint_left.mpr fun z hz hf => ?_
    rcases hfeet i z hf with hs | hend | hW
    · exact (mem_interior.mp hz).2.1 hs
    · exact (mem_interior.mp hz).2.2 hend
    · exact (mem_sdiff.mp hW).2 hz
  have primary_aux (i j) : Disjoint (pe (paths.path i)) (A j) :=
    disjoint_left.mpr fun _ hp ha => nonmono (primary i hp) (localA j ha).1
  have rowReal (i) : (↑(pe (paths.path i) ∪ A i) : Set (Sym2 V)) ⊆ goal.edgeSet := by
    intro e he
    rcases mem_union.mp he with hp | ha
    · exact oldReal (primary i hp)
    · exact hloc e (hgraph i ha) (fresh i ha) (localA i ha)
  have rowDisj (i j) (hij : i ≠ j) :
      Disjoint (pe (paths.path i) ∪ A i) (pe (paths.path j) ∪ A j) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨paths.disj hij, primary_aux i j⟩,
        disjoint_union_right.mpr ⟨(primary_aux j i).symm, hdis i j hij⟩⟩
  obtain ⟨P, hP, countP, coversP, withinRows⟩ := exists_packing_of_reachable_of_decidableEq
    goal paths.path A paths.nontrivial hcon (fun i => primary_aux i i) sep rowReal rowDisj

  have badOld {e} (he : e ∈ paths.B) : old e := (paths.cover e).mpr (.inl he)
  have badApart : Disjoint paths.B (packed P) := by
    refine disjoint_left.mpr fun e hb hp => ?_
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (withinRows hp)
    rcases mem_union.mp hi with hprim | ha
    · exact disjoint_left.mp (paths.bad_disjoint i) hb hprim
    · exact nonmono (badOld hb) (localA i ha).1
  obtain ⟨Q, hQ, countQ, unionQ⟩ := extend_by_singletons hP (fun _ he => oldReal (badOld he)) badApart
  refine ⟨{ P := Q
            used := U ∪ univ.biUnion A
            state := hstate
            old_subset := subset_union_left
            packing := hQ
            count := ?_
            covers := ?_
            locates := ?_ }⟩
  · have hn : P.card ≤ 3 * Fintype.card V :=
      countP.trans (by simpa only [Fintype.card_fin] using paths.count_le)
    have hb := paths.bad_le.trans ((star_bad_budget hr hZ).trans hmin)
    calc
      Q.card ≤ P.card + paths.B.card := countQ
      _ ≤ 3 * Fintype.card V + Fintype.card V := Nat.add_le_add hn hb
      _ = 4 * Fintype.card V := (Nat.succ_mul 3 _).symm
  · intro q hq e he
    rw [unionQ]
    rcases (paths.cover e).mp ⟨q, hq, he⟩ with hb | ⟨i, hi⟩
    · exact mem_union_right _ hb
    · exact mem_union_left _ (coversP i hi)
  · intro e he
    rw [unionQ] at he
    rcases mem_union.mp he with hp | hb
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp (withinRows hp)
      rcases mem_union.mp hi with hprim | ha
      · exact .inl (primary i hprim)
      · exact .inr ⟨mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, ha⟩),
          fresh i ha⟩, localA i ha⟩
    · exact .inl (badOld hb)

end EG.High

/-- info: 'EG.High.runStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.runStar
