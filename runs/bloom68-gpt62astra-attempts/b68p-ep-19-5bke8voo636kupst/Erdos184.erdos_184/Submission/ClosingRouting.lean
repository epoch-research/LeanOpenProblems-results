import Submission.ClosingCycle

/-! Enumerate the links by (packet, position), route all packets in one pass, then
charge a single simple cycle to each part of the original partition. -/

namespace EG.Closing
open Finset

/-- Forgetting the cyclic order, charging each link just to its left end already
bounds the total number of requests. -/
theorem card_links_le {ι : Type*} {I : Finset ι} {L : Vert} {D : ℕ} (l : ι → Link)
    (hL : ∀ j ∈ I, (l j).left ∈ L)
    (hD : ∀ x ∈ L, Packets.endLoad I (fun j => (l j).left) (fun j => (l j).right) x ≤ D) :
    I.card ≤ L.card * D := by
  classical
  calc I.card = ∑ x ∈ L, (I.filter fun j => (l j).left = x).card := card_eq_sum_card_fiberwise hL
       _ ≤ ∑ _ ∈ L, D := sum_le_sum fun x hx => (card_le_card
         (monotone_filter_right I fun _ _ h => Or.inl h)).trans (hD x hx)
       _ = _ := by simp

/-- One route per link: permuting just the left ends does not change the total
number of occurrences. Distinct ends convert that sum exactly into `endLoad`. -/
private theorem occurrences {ι τ : Type*} [Fintype τ] {I : Finset ι} (e : τ ≃ I)
    (next : Equiv.Perm τ) (l : ι → Link) (hd : ∀ j ∈ I, (l j).left ≠ (l j).right) (x : ℕ) :
    routeOccurrences univ (fun j => (l (e j)).right) (fun j => (l (e (next j))).left) x =
      Packets.endLoad I (fun j => (l j).left) (fun j => (l j).right) x := by
  classical
  let r (j : ι) := if x = (l j).right then 1 else 0
  let f (j : ι) := if x = (l j).left then 1 else 0
  change (∑ j, (r (e j) + f (e (next j)))) = _
  rw [sum_add_distrib, Equiv.sum_comp next (fun j => f (e j)), ← sum_add_distrib,
    e.sum_comp (fun j => r j + f j), sum_coe_sort I (fun j => r j + f j), Packets.endLoad, card_filter]
  apply sum_congr rfl
  intro j hj
  have := hd j hj
  dsimp only [r, f]
  split_ifs <;> grind

/-- Run the `Fin t` router on an equivalent index type without changing any of
its occurrence counts, packet sizes, or reservoir accounting. -/
private theorem finite_routes {τ κ : Type*} [Fintype τ] [DecidableEq κ] {t : ℕ} (e : Fin t ≃ τ)
    {A H : Vert} {a : ℝ} {D B : ℕ} {J : Edges} (budget : ClusterBudget A H a D B)
    (dense : CutDense J A a) (u v : τ → ℕ) (label : τ → κ)
    (ends : ∀ j, u j ∈ A \ H ∧ v j ∈ A \ H) (load : ∀ x, routeOccurrences univ u v x ≤ D)
    (size : ∀ j, (univ.filter fun i => label i = label j).card ≤ B) (ht : t ≤ A.card * D) :
    ∃ p : τ → List ℕ, (∀ i, RoutePath J (A \ H) (routingLength a) (u i) (v i) (p i)) ∧
      RouteUsage p (a * A.card) ∧ ∀ i j, i ≠ j → label i = label j →
        Disjoint ({u i, v i} : Vert) {u j, v j} → Disjoint (p i).toFinset (p j).toFinset := by
  classical
  have load' (x) : routeOccurrences univ (u ∘ e) (v ∘ e) x ≤ D := by
    exact (e.sum_comp _).le.trans (load x)
  have size' (j) : (routePacket (label ∘ e) j).card ≤ B := by
    apply le_trans _ (size (e j))
    unfold routePacket
    rw [card_filter, card_filter]
    exact (e.sum_comp (fun i => if label i = label (e j) then 1 else 0)).le
  have ht' : (t : ℝ) ≤ (A.card : ℝ) * D := by exact_mod_cast ht
  obtain ⟨q, hq, usage, sep⟩ := route_packets_standard dense budget.apos budget.power
    (u ∘ e) (v ∘ e) (label ∘ e) H (fun i => ends (e i)) load' size' budget.rw_bound
    ((mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)).trans budget.total_bound)
  let p (j : τ) := q (e.symm j)
  have total : routeUsed univ p = routeUsed univ q := by
    ext x
    simp only [routeUsed, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨_,h⟩, fun ⟨j,h⟩ => ⟨e j, by simpa [p] using h⟩⟩
  refine ⟨p, fun j => ?_, ⟨fun i j hij => usage.disjoint (e.symm.injective.ne hij), ?_⟩, ?_⟩
  · simpa [p] using (hq (e.symm j)).mono Subset.rfl (sdiff_subset_sdiff Subset.rfl subset_union_left)
  · rw [total]; exact usage.degree_le
  · intro i j hij hlabel hends
    exact sep.disjoint_of_disjoint_ends (e.symm.injective.ne hij) (by simpa using hlabel) (by simpa using hends)

variable {ι : Type*} [DecidableEq ι] {I : Finset ι}

private abbrev Slot (P : Finpartition I) := (k : P.parts) × Fin k.val.card

/-- The two enumeration equivalences: first index within the part, then forget the
part. This is bijective regardless of the sizes or the number of parts. -/
private noncomputable def original (P : Finpartition I) : Slot P ≃ I :=
  (Equiv.sigmaCongrRight (fun k : P.parts => k.val.equivFin.symm)).trans P.equivSigmaParts.symm

/-- The general closing construction. The disjointness from `inside J (A \\ H)`
is imposed only on the original link edges, not on their vertex sets. -/
theorem close_packets {A H : Vert} {a : ℝ} {J : Edges} {D B : ℕ}
    (budget : ClusterBudget A H a D B) (dense : CutDense J A a)
    (l : ι → Link) (P : Finpartition I) (pack : Packets.IsPacketting P (fun j => (l j).foot) B)
    (ends : ∀ j ∈ I, (l j).left ∈ A \ H ∧ (l j).right ∈ A \ H ∧ (l j).left ≠ (l j).right)
    (outside : ∀ j ∈ I, ∀ x ∈ (l j).center.toList, x ∉ A \ H)
    (hD : ∀ x ∈ A \ H, Packets.endLoad I (fun j => (l j).left) (fun j => (l j).right) x ≤ D)
    (uniqueEdges : (I : Set ι).PairwiseDisjoint (fun j => (l j).edges))
    (fresh : ∀ j ∈ I, Disjoint (l j).edges (inside J (A \ H))) :
    ∃ U, Uses J (A \ H) U (a * A.card / 10) ∧ cost (I.biUnion (fun j => (l j).edges) ∪ U) ≤ P.parts.card := by
  classical
  let o := original P
  let link (j : Slot P) := l (o j)
  let next : Equiv.Perm (Slot P) := Equiv.sigmaCongrRight (fun k => finRotate k.val.card)
  let u (j : Slot P) := (link j).right
  let v (j : Slot P) := (link (next j)).left
  have hEnds (j : Slot P) := ends _ (o j).property
  have occ (x) : routeOccurrences univ u v x ≤ D := by
    rw [occurrences o next l (fun i hi => (ends i hi).2.2)]
    by_cases hx : x ∈ A \ H
    · exact hD x hx
    · suffices (I.filter fun j => (l j).left = x ∨ (l j).right = x) = ∅ by simp [Packets.endLoad, this]
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi, h | h⟩ := mem_filter.mp hi
      · exact hx (h ▸ (ends i hi).1)
      · exact hx (h ▸ (ends i hi).2.1)
  have cap (j : Slot P) : (univ.filter fun i : Slot P => i.1 = j.1).card ≤ B := by
    apply le_trans _ (pack.size _ j.1.property)
    rw [card_filter, Fintype.sum_sigma, sum_eq_single j.1]
    · simp
    · intro b _ hne; simp [hne]
    · simp
  have ht := (card_links_le l (fun i hi => (ends i hi).1) hD).trans
    (Nat.mul_le_mul_right D (card_le_card (sdiff_subset : A \ H ⊆ A)))
  obtain ⟨p, path, usage, separated⟩ := finite_routes (I.equivFin.symm.trans o.symm) budget dense u v
    Sigma.fst (fun j => ⟨(hEnds j).2.1, (hEnds (next j)).1⟩) occ cap ht
  let used := routeUsed univ p
  have hUses : Uses J (A \ H) used (a * A.card / 10) :=
    ⟨routeUsed_subset_inside (fun i _ => path i), usage.degree_le⟩
  have cross (i j : Slot P) : Disjoint (link i).edges (pathE (p j)) :=
    (fresh _ (o i).property).mono_right (path j).edges_inside
  have old (i j : Slot P) (hij : i ≠ j) : Disjoint (link i).edges (link j).edges :=
    uniqueEdges (o i).property (o j).property ((Subtype.val_injective.comp o.injective).ne hij)
  let piece (k : P.parts) := univ.biUnion fun i : Fin k.val.card =>
    (link ⟨k,i⟩).edges ∪ pathE (p ⟨k,i⟩)
  have simple (k : P.parts) : Piece (piece k) := by
    let f (i : Fin k.val.card) := link ⟨k,i⟩
    have ind : Pairwise fun i j => Disjoint (f i).foot (f j).foot := by
      intro i j hij
      have mem (a : Fin k.val.card) : (o ⟨k,a⟩).val ∈ k.val := (k.val.equivFin.symm a).property
      apply pack.independent _ k.property (mem i) (mem j)
      exact (Subtype.val_injective.comp k.val.equivFin.symm.injective).ne hij
    have lr (i) : (f i).left ≠ (f i).right := (hEnds ⟨k,i⟩).2.2
    obtain ⟨rr, ll, rl⟩ := terminal_injections f ind lr
    have dis : Pairwise (fun i j : Fin k.val.card => Disjoint (p ⟨k,i⟩).toFinset (p ⟨k,j⟩).toFinset) := by
      intro i j hij
      apply separated ⟨k,i⟩ ⟨k,j⟩ (by simpa using hij) rfl
      change Disjoint ({(f i).right, (f (finRotate _ i)).left} : Vert) {(f j).right, (f (finRotate _ j)).left}
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      have hrr := rr.ne hij
      have hll := ll.ne ((finRotate _).injective.ne hij)
      exact hx.elim (fun hi => hy.elim (fun hj => hrr (hi.symm.trans hj))
        (fun hj => rl _ _ (hi.symm.trans hj))) (fun hi => hy.elim
        (fun hj => rl _ _ (hj.symm.trans hi)) (fun hj => hll (hi.symm.trans hj)))
    obtain ⟨vs, nd, len, he⟩ := close_cycle (card_pos.mpr (P.nonempty_of_mem_parts k.property)) f
      (fun i => p ⟨k,i⟩) (fun i => path ⟨k,i⟩) ind lr (fun i => outside _ (o ⟨k,i⟩).property) dis
      (fun i => cross _ _)
    exact Or.inr ⟨vs, nd, len, he.symm⟩
  have disPieces : (↑(univ : Finset P.parts) : Set P.parts).PairwiseDisjoint piece := by
    intro k _ m _ hkm
    apply (disjoint_biUnion_left ..).mpr
    intro i _
    apply (disjoint_biUnion_right ..).mpr
    intro j _
    have ne : (⟨k,i⟩ : Slot P) ≠ ⟨m,j⟩ := fun h => hkm (congrArg Sigma.fst h)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨old _ _ ne, cross _ _⟩,
      disjoint_union_right.mpr ⟨(cross _ _).symm, usage.disjoint ne⟩⟩
  have total : univ.biUnion piece = I.biUnion (fun j => (l j).edges) ∪ used := by
    ext x
    simp only [piece, used, routeUsed, mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨k, i, h | h⟩
      · exact Or.inl ⟨_, (o ⟨k,i⟩).property, h⟩
      · exact Or.inr ⟨_,h⟩
    · rintro (⟨i, hi, h⟩ | ⟨⟨k,j⟩,h⟩)
      · obtain ⟨⟨k,j⟩, hj⟩ := o.surjective ⟨i,hi⟩
        exact ⟨k,j,Or.inl (by simpa [link, hj] using h)⟩
      · exact ⟨k,j,Or.inr h⟩
  refine ⟨used, hUses, ?_⟩
  rw [← total]
  exact (cost_biUnion_le univ piece disPieces).trans ((sum_le_sum (fun k _ => cost_piece_le_one (simple k))).trans
    (by simp))

end EG.Closing
