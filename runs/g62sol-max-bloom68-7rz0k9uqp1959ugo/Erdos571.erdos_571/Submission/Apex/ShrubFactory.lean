import Submission.Apex.LeafPruning

/-!
# The finite shrub factory for a heavy-path relation

The input relation is arbitrary. Its witnesses are counted as distinct
ordered paths, with no positioning or colouring hypotheses. Only the final
shrubs and the surviving common neighbour reservoir must be disjoint.
-/

namespace Apex

open Finset Function SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

variable {V : Type*}

namespace BadRelation

/-- Right vertices with scaled degree at least the size of the left reservoir. -/
noncomputable def popular (R : V → V → Prop) (X Y : Finset V) (D : ℕ) : Finset V :=
  Y.filter (fun y ↦ X.card ≤ D * (X.filter (fun x ↦ R x y)).card)

/-- Trimming low-degree right vertices preserves a large right neighbourhood at
some left vertex. All normalizations are explicit integer inequalities. -/
theorem exists_many_popular (R : V → V → Prop) (X Y : Finset V) {C N : ℕ}
    (hX : X.Nonempty) (hY : Y.card ≤ N)
    (hmin : ∀ x ∈ X, N ≤ C * (Y.filter (R x)).card) :
    ∃ x ∈ X, N ≤ (2*C) * ((popular R X Y (2*C)).filter (R x)).card := by
  let deg (y : V) := (X.filter (fun x ↦ R x y)).card
  let good (y : V) := X.card ≤ (2*C) * deg y
  let A := popular R X Y (2*C)
  let B := Y.filter (fun y ↦ ¬ good y)
  have htotal : X.card * N ≤ C * ∑ y ∈ Y, deg y := calc
    _ = ∑ _x ∈ X, N := by simp
    _ ≤ ∑ x ∈ X, C * (Y.filter (R x)).card := sum_le_sum hmin
    _ = _ := by rw [← mul_sum, sum_card_filter_comm]
  have hbad : (2*C) * ∑ y ∈ B, deg y ≤ X.card * N := calc
    _ = ∑ y ∈ B, (2*C) * deg y := mul_sum ..
    _ ≤ ∑ _y ∈ B, X.card := sum_le_sum fun y hy ↦ le_of_not_ge (mem_filter.mp hy).2
    _ = X.card * B.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ _)).trans hY)
  by_contra! h
  have hgood : (2*C) * ∑ y ∈ A, deg y < X.card * N := calc
    _ = ∑ x ∈ X, (2*C) * (A.filter (R x)).card := by
      rw [← mul_sum, sum_card_filter_comm]
    _ < ∑ _x ∈ X, N := sum_lt_sum_of_nonempty hX h
    _ = _ := by simp
  have hsplit : (2*C) * ∑ y ∈ Y, deg y =
      (2*C) * ∑ y ∈ A, deg y + (2*C) * ∑ y ∈ B, deg y := by
    rw [← Nat.mul_add]
    exact congrArg (fun n : ℕ ↦ (2*C) * n) (sum_filter_add_sum_filter_not Y good deg).symm
  have htwice := Nat.mul_le_mul_left 2 htotal
  rw [← Nat.mul_assoc 2 C (∑ y ∈ Y, deg y), hsplit,
    show 2 * (X.card * N) = X.card * N + X.card * N by ring] at htwice
  omega

/-- Union of disjoint endpoint fibres. No disjointness of their vertices as
paths is needed here, only distinct endpoints. -/
theorem exists_path_family {G : SimpleGraph V} {x : V} {j M : ℕ} {Y : Finset V}
    (hsupply : ∀ y ∈ Y, ∃ P : Finset (List V), M ≤ P.card ∧
      ∀ p ∈ P, PathFrom G x j p ∧ p.getLastD x = y) :
    ∃ P : Finset (List V), Y.card * M ≤ P.card ∧
      ∀ p ∈ P, PathFrom G x j p ∧ p.getLastD x ∈ Y := by
  choose Q hQ using hsupply
  let B (y : V) := if hy : y ∈ Y then Q y hy else ∅
  have hB (y : V) (hy : y ∈ Y) : M ≤ (B y).card ∧
      ∀ p ∈ B y, PathFrom G x j p ∧ p.getLastD x = y := by
    simpa only [B, dif_pos hy] using hQ y hy
  have hsep : (Y : Set V).PairwiseDisjoint B := by
    intro y hy z hz hne
    refine Finset.disjoint_left.mpr fun p py pz ↦ hne ?_
    exact ((hB y hy).2 p py).2.symm.trans ((hB z hz).2 p pz).2
  refine ⟨Y.biUnion B, ?_, ?_⟩
  · rw [card_biUnion hsep]
    simpa using (sum_le_sum fun y hy ↦ (hB y hy).1)
  · intro p hp
    obtain ⟨y,hy,py⟩ := mem_biUnion.mp hp
    exact ⟨((hB y hy).2 p py).1, ((hB y hy).2 p py).2 ▸ hy⟩

end BadRelation

namespace Shrub

private theorem tail_last_eq_append {p q : List V} (x z : V) (hq : q ≠ []) :
    (p ++ q).getLastD x = q.getLastD z := by
  cases e : q.getLast? with
  | none => exact (hq (List.getLast?_eq_none_iff.mp e)).elim
  | some v => simp [List.getLastD_eq_getLast?, List.getLast?_append, e]

private theorem last_mem_cons (x : V) (p : List V) : p.getLastD x ∈ x :: p := by
  induction p generalizing x with
  | nil => simp
  | cons y p ih => exact List.mem_cons_of_mem x (by simpa only [List.getLastD_cons] using ih y)

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An abundant path family whose endpoints are popular yields a shrub of any
positive depth up to the path length. It avoids a prescribed set. The final
reservoir is disjoint from the shrub and loses at most the displayed additive
constant on top of the multiplicative thinning. -/
theorem exists_of_popular_paths {Δ j i h s D : ℕ} (hΔ₀ : 0 < Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hi₀ : 0 < i) (hi : i ≤ j)
    (hwide : (2*D) * i * (s-1) < h) (X Y W : Finset V) (hX : X.Nonempty)
    (R : V → V → Prop) {x : V} (hx : x ∉ W) (P : Finset (List V))
    (hP : ∀ p ∈ P, PathFrom G x j p)
    (hpopular : ∀ p ∈ P, p.getLastD x ∈ Y ∧
      X.card ≤ D * (X.filter (fun z ↦ R z (p.getLastD x))).card)
    (hmass : (j * W.card + threshold h i) * Δ^(j-1) ≤ P.card) :
    ∃ S : Shrub G s i, ∃ X' : Finset V, Disjoint S.used W ∧ X' ⊆ X ∧
      Disjoint X' S.used ∧
      X.card ≤ (2*D * Fintype.card (Pruning h s i)) * (X'.card + Site.size s i) ∧
      ∀ t, S.leaf t ∈ Y ∧ ∀ z ∈ X', R z (S.leaf t) := by
  let bad (p : List V) := ∃ v ∈ W, v ∈ p
  let A := P.filter (fun p ↦ ¬ bad p)
  have hbound : (P.filter bad).card ≤ j * W.card * Δ^(j-1) :=
    PathFrom.card_meets_le hΔ j hP W
  have hremain : threshold h i * Δ^(j-1) ≤ A.card := by
    have hsum : (P.filter bad).card + A.card = P.card := card_filter_add_card_filter_not bad
    rw [Nat.add_mul] at hmass
    omega
  have hsplit : j-i+i = j := by omega
  have hmatch : Δ^(j-i) * (threshold h i * Δ^(i-1)) = threshold h i * Δ^(j-1) := calc
    _ = threshold h i * (Δ^(j-i) * Δ^(i-1)) := by ring
    _ = _ := by rw [← pow_add, show j-i+(i-1) = j-1 by omega]
  have hm := Nat.mul_pos (threshold_pos h i) (Nat.pow_pos hΔ₀ (n := i-1))
  obtain ⟨pre,Q,_,hQ,hsub⟩ := PathFrom.exists_suffix_family hΔ₀ hm hΔ (j-i) i
    (fun p hp ↦ hsplit ▸ hP p (mem_filter.mp hp).1) (hmatch ▸ hremain)
  have hh : 0 < h := Nat.zero_lt_of_lt hwide
  obtain ⟨T,htop,htail⟩ := exists_of_many_paths hΔ₀ hΔ hh i (fun p hp ↦ (hsub p hp).2) hQ
  have hfull (t : Thread h i) : pre ++ T.tail t ∈ A := (hsub _ (htail t)).1
  have hleaf (t : Thread h i) : T.leaf t ∈ Y ∧
      X.card ≤ D * (X.filter (fun z ↦ R z (T.leaf t))).card := by
    have hne : T.tail t ≠ [] := by
      have hl := ((hsub _ (htail t)).2).length_eq
      intro e
      simp [e] at hl
      omega
    have hlast := (tail_last_eq_append (p := pre) x T.top hne).trans (T.tail_getLastD t)
    simpa only [hlast] using hpopular _ (mem_filter.mp (hfull t)).1
  have havoid : Disjoint T.used W := by
    obtain ⟨q,hq⟩ := card_pos.mp (hm.trans_le hQ)
    refine Finset.disjoint_left.mpr fun v hv hvW ↦ ?_
    obtain ⟨t,ht⟩ := T.exists_track_mem hh hv
    rcases List.mem_cons.mp ht with he | ht'
    · rw [htop] at he
      subst v
      rcases List.mem_cons.mp (last_mem_cons x pre) with e | hp
      · exact hx (e ▸ hvW)
      · exact (mem_filter.mp (hsub q hq).1).2 ⟨_, hvW, List.mem_append_left _ hp⟩
    · exact (mem_filter.mp (hfull t)).2 ⟨v,hvW,List.mem_append_right _ ht'⟩
  obtain ⟨c,U,hUX,hsize,hcommon⟩ := Pruning.exists_common hwide X hX
    (fun z t ↦ R z (T.leaf t)) (fun t ↦ (hleaf t).2)
  let S := T.prune c
  let X' := U \ S.used
  refine ⟨S,X',havoid.mono_left (T.prune_used_subset c),sdiff_subset.trans hUX,sdiff_disjoint,?_,?_⟩
  · apply hsize.trans (Nat.mul_le_mul_left _ _)
    simpa only [X', card_used] using (card_le_card_sdiff_add_card (s := U) (t := S.used))
  · intro t
    refine ⟨by simpa only [S, prune_leaf] using (hleaf (c.thread t)).1, ?_⟩
    intro z hz
    simpa only [S, prune_leaf] using hcommon z (sdiff_subset hz) t

/-- Fully packaged shrub extraction from a dense relation with heavy path
fibres. This does not require the reservoirs `X,Y` to be disjoint. -/
theorem exists_of_dense_bad_relation {Δ j i h s C M : ℕ} (hΔ₀ : 0 < Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hi₀ : 0 < i) (hi : i ≤ j)
    (hwide : (2*(2*C)) * i * (s-1) < h) (X Y W : Finset V) (hX : X.Nonempty)
    (hY : Y.card ≤ Δ^(j-1)) (hXW : Disjoint X W) (R : V → V → Prop)
    (hmin : ∀ x ∈ X, Δ^(j-1) ≤ C * (Y.filter (R x)).card)
    (hpack : ∀ x ∈ X, ∀ y ∈ Y, R x y → ∃ P : Finset (List V), M ≤ P.card ∧
      ∀ p ∈ P, PathFrom G x j p ∧ p.getLastD x = y)
    (hM : (2*C) * (j * W.card + threshold h i) ≤ M) :
    ∃ S : Shrub G s i, ∃ X' : Finset V, Disjoint S.used W ∧ X' ⊆ X ∧
      Disjoint X' S.used ∧
      X.card ≤ (2*(2*C) * Fintype.card (Pruning h s i)) * (X'.card + Site.size s i) ∧
      ∀ t, S.leaf t ∈ Y ∧ ∀ z ∈ X', R z (S.leaf t) := by
  obtain ⟨x,hx,hxdeg⟩ := BadRelation.exists_many_popular R X Y hX hY hmin
  let A := (BadRelation.popular R X Y (2*C)).filter (R x)
  have hA (y : V) (hy : y ∈ A) : y ∈ Y ∧ X.card ≤ (2*C) * (X.filter (fun z ↦ R z y)).card ∧ R x y := by
    have e₁ := mem_filter.mp hy
    have e₂ := mem_filter.mp e₁.1
    exact ⟨e₂.1, e₂.2, e₁.2⟩
  obtain ⟨P,hP,hpath⟩ := BadRelation.exists_path_family
    (Y := A) (fun y hy ↦ hpack x hx y (hA y hy).1 (hA y hy).2.2)
  have hmass : (j * W.card + threshold h i) * Δ^(j-1) ≤ P.card := calc
    _ ≤ (j * W.card + threshold h i) * ((2*C) * A.card) := Nat.mul_le_mul_left _ hxdeg
    _ = A.card * ((2*C) * (j * W.card + threshold h i)) := by ring
    _ ≤ A.card * M := Nat.mul_le_mul_left _ hM
    _ ≤ P.card := hP
  exact exists_of_popular_paths hΔ₀ hΔ hi₀ hi hwide X Y W hX R
    (Finset.disjoint_left.mp hXW hx) P (fun p hp ↦ (hpath p hp).1)
    (fun p hp ↦ ⟨(hA _ (hpath p hp).2).1, (hA _ (hpath p hp).2).2.1⟩) hmass

end Shrub

end Apex
