import Submission.EarPack

/-!
# Packing the paired boundary spokes

`EG.boundaryPlan` leaves exactly the odd spokes of `EarExtract` unprocessed. A region is an
actual part of the partition, not an arbitrary `Finset V`. In particular the region inclusion
needed by `EarPlan.execute` on `X` is just `fun c => P.subset c.property`.

`EG.boundaryPlanSharp` bounds jobs by the number of pairs and charges the unpaired ports and
the routed endpoints *together* against their original port incidences. Neither result needs a
finite ambient vertex type, a nonempty partition, or a positive capacity. The equality instance
can be the one used to form `P`, or chosen locally by `classical` (`EG.boundaryPlanClassical`).
-/

namespace EG

open Finset EarExtract

variable {V : Type*} [DecidableEq V]

/-- Tag by the **ordered** pair of endpoint blocks. Attaching the input indices means the tags
are total without choosing a default part (there may be no parts). -/
private theorem packParts {I : Type*} {X : Finset V} (P : Finpartition X)
    (J : Finset I) (A : I → Segment V) {R F : ℕ} (hR : 0 < R) (hF : 0 < F)
    (ha : ∀ i ∈ J, (A i).Short ∧ (A i).src ∈ X ∧ (A i).dst ∈ X)
    (hc : ∀ i ∈ J, (EarColor.conflicts J (fun j => (A j).support) i).card ≤ F) :
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧
      p.edges = ∑ i ∈ J, (↑(A i).edges : Multiset (Sym2 V)) ∧
      p.cost ≤ 4 * (P.parts.card ^ 2 * F + J.card / R) ∧ p.jobs ≤ J.card ∧
      ∀ v, p.load v ≤ endCount J A v := by
  let tag (i : ↥J) : ↥P.parts × ↥P.parts :=
    (⟨P.part (A i).src, P.part_mem.mpr (ha i i.property).2.1⟩,
     ⟨P.part (A i).dst, P.part_mem.mpr (ha i i.property).2.2⟩)
  obtain ⟨p, hp, he, hk, hn, hl⟩ := EarPlan.packInstance
    (Subtype.val : ↥P.parts → Finset V) J.attach (fun i => A i.val) univ tag
    Prod.fst Prod.snd (fun _ => F) R hR (fun _ _ => hF) (fun _ _ => mem_univ _)
    (fun i _ => ⟨(ha i i.property).1, P.mem_part (ha i i.property).2.1,
      P.mem_part (ha i i.property).2.2⟩) (by
      intro t _ i _
      -- Forgetting the membership proof injects the class conflicts into all conflicts at `i`.
      apply le_trans _ (hc i i.property)
      exact card_le_card_of_injOn Subtype.val (fun j hj =>
        EarColor.mem_conflicts.mpr ⟨j.property, (EarColor.mem_conflicts.mp hj).2⟩)
        Subtype.val_injective.injOn)
  refine ⟨p, hp, he.trans (sum_attach J (fun i => (↑(A i).edges : Multiset (Sym2 V)))),
    ?_, hn.trans_eq card_attach, ?_⟩
  · simpa [pow_two] using hk
  · intro v
    apply (hl v).trans_eq
    simp only [endCount, card_filter]
    exact congrArg₂ (· + ·) (sum_attach J (fun i => if (A i).src = v then 1 else 0))
      (sum_attach J (fun i => if (A i).dst = v then 1 else 0))

/-- The full (closed) conflict count is at most `2 * R + R`: each end is charged only as an
endpoint and the unique midpoint only as a midpoint, since the roles are disjoint globally. -/
private theorem boundary_conflicts {Y X : Finset V} {N : V → Finset V} {R : ℕ}
    (hd : Disjoint Y X) (hN : ∀ y ∈ Y, N y ⊆ X)
    (he : ∀ v, (Y.filter fun y => v ∈ N y).card ≤ R)
    (hm : ∀ y ∈ Y, (N y).card / 2 ≤ R) (i : Index N) (hi : i ∈ indices Y N) :
    (EarColor.conflicts (indices Y N) (fun j => (ear id N j).support) i).card ≤ 3 * R := by
  let J := indices Y N
  let A := ear id N
  obtain ⟨hs, hsep⟩ := separated (c := id) hd (fun _ hy => hy) hN
  have end_bound (v : V) (hv : ∀ j ∈ J, v ∉ (A j).mid) :
      EarColor.load J (fun j => (A j).support) v ≤ R := by
    rw [EarColor.load_eq_endLoad J A hv, EarColor.endLoad,
      ← endCount_eq_either J A v (fun j _ => endpoints_ne id N j)]
    exact (endCount_le Y id N v).trans (he v)
  have mid_bound (v : V) (hv : v ∈ (A i).mid) :
      EarColor.load J (fun j => (A j).support) v ≤ R := by
    rw [EarColor.load_eq_midLoad J A (fun j hj =>
      ⟨fun e => (hsep j hj i hi).1 (e ▸ hv), fun e => (hsep j hj i hi).2 (e ▸ hv)⟩)]
    obtain rfl : v = i.1 := by simpa only [A, ear_mid, List.mem_singleton, id_eq] using hv
    have hy := mem_indices.mp hi
    exact (mid_count_at N (Set.injOn_id _) hy).le.trans (hm i.1 hy)
  exact (EarColor.segment_conflicts_le J A i (hs i hi).2
    (end_bound _ (fun j hj => (hsep i hi j hj).1))
    (end_bound _ (fun j hj => (hsep i hi j hj).2)) mid_bound).trans_eq (by omega)

/-- Sharp accounting before replacing the number of pairs by the number of original spokes.
Only labels in `Y` are constrained, and the midpoint hypothesis counts *pairs*, not spokes. -/
theorem boundaryPlanSharp {Y X : Finset V} (P : Finpartition X) (N : V → Finset V) {R : ℕ}
    (hd : Disjoint Y X) (hN : ∀ y ∈ Y, N y ⊆ X)
    (he : ∀ v, (Y.filter fun y => v ∈ N y).card ≤ R)
    (hm : ∀ y ∈ Y, (N y).card / 2 ≤ R) :
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧
      p.edges + leftEdges Y id N = spokes Y id N ∧
      p.cost ≤ 4 * (P.parts.card ^ 2 * (3 * R) + (indices Y N).card / R) ∧
      p.jobs ≤ (indices Y N).card ∧ ∀ v,
        p.load v + ((leftLabels Y N).filter fun y => port id N y = v).card ≤
          (Y.filter fun y => v ∈ N y).card := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have hJ : indices Y N = ∅ := card_eq_zero.mp (by
      rw [card_indices]
      exact sum_eq_zero fun y hy => Nat.eq_zero_of_le_zero (hm y hy))
    refine ⟨EarPlan.empty, EarPlan.ok_empty .., ?_, by simp, by simp, ?_⟩
    · simpa [hJ] using edges_partition Y id N
    · intro v
      simpa [hJ, endCount] using (endpoint_balance Y id N v).le
  · have ha (i : Index N) (hi : i ∈ indices Y N) :
        (ear id N i).Short ∧ (ear id N i).src ∈ X ∧ (ear id N i).dst ∈ X := by
      have hy := mem_indices.mp hi
      obtain ⟨hx, hz⟩ := endpoints_mem id N i
      exact ⟨ear_short id N i (fun h => disjoint_left.mp hd hy (hN _ hy h)),
        hN _ hy hx, hN _ hy hz⟩
    obtain ⟨p, hp, hE, hk, hn, hl⟩ := packParts P (indices Y N) (ear id N) hR
      (show 0 < 3 * R by omega) ha (boundary_conflicts hd hN he hm)
    refine ⟨p, hp, ?_, hk, hn, ?_⟩
    · rw [hE, edges_partition]
    · intro v
      exact (Nat.add_le_add_right (hl v) _).trans_eq (endpoint_balance Y id N v)

/-- A boundary plan usable directly with the routing and leftover-contraction interfaces.
There are no cluster labels other than the actual members of `P.parts`. -/
theorem boundaryPlan {Y X : Finset V} (P : Finpartition X) (N : V → Finset V) {R : ℕ}
    (hd : Disjoint Y X) (hN : ∀ y ∈ Y, N y ⊆ X)
    (he : ∀ v, (Y.filter fun y => v ∈ N y).card ≤ R)
    (hm : ∀ y ∈ Y, (N y).card ≤ 2 * R) :
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧
      p.edges + leftEdges Y id N = spokes Y id N ∧
      p.cost ≤ 4 * (P.parts.card ^ 2 * (3 * R + 1) + (spokes Y id N).card / R) ∧
      p.jobs ≤ (spokes Y id N).card ∧ ∀ v, p.load v ≤ (Y.filter fun y => v ∈ N y).card := by
  obtain ⟨p, hp, hE, hk, hn, hl⟩ := boundaryPlanSharp P N hd hN he (fun y hy => by
    have := hm y hy; omega)
  have hc := card_indices_le Y id N
  refine ⟨p, hp, hE, hk.trans (Nat.mul_le_mul_left 4 (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.div_le_div_right hc))), hn.trans hc, ?_⟩
  intro v
  exact (Nat.le_add_right ..).trans (hl v)

open scoped Classical in
/-- Formulation for a partition formed using classical decidability. This version has no
instance arguments at all. Use `boundaryPlan` to keep a different instance already in use. -/
theorem boundaryPlanClassical {W : Type*} {Y X : Finset W} (P : Finpartition X)
    (N : W → Finset W) {R : ℕ} (hd : Disjoint Y X) (hN : ∀ y ∈ Y, N y ⊆ X)
    (he : ∀ v, (Y.filter fun y => v ∈ N y).card ≤ R)
    (hm : ∀ y ∈ Y, (N y).card ≤ 2 * R) :
    ∃ p : EarPlan W ↥P.parts, p.OK Subtype.val R ∧
      p.edges + leftEdges Y id N = spokes Y id N ∧
      p.cost ≤ 4 * (P.parts.card ^ 2 * (3 * R + 1) + (spokes Y id N).card / R) ∧
      p.jobs ≤ (spokes Y id N).card ∧ ∀ v, p.load v ≤ (Y.filter fun y => v ∈ N y).card :=
  boundaryPlan P N hd hN he hm

end EG
