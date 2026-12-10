import Submission.BipGrid

/-!
# Splitting a closed grid trail into simple cycles

Cutting at two occurrences of a row (respectively a column) means cutting just before
(respectively just after) those occurrences. All internal steps are unchanged. The two
boundary steps preserve the blue edge multiset and can create at most one new descent.
-/

namespace Erdos184.Bip

variable {α β γ A B : Type*}

/-- Cyclic adjacent pairs, including the closing step. -/
private def cyclicSteps (f : α → α → β) (L : List α) : List β :=
  List.zipWith f L (L.rotate 1)

private theorem cyclicSteps_rotate (f : α → α → β) (L : List α) (k : ℕ) :
    cyclicSteps f (L.rotate k) = (cyclicSteps f L).rotate k := by
  simpa only [cyclicSteps, List.rotate_rotate, Nat.add_comm k 1] using
    (List.zipWith_rotate_distrib f L (L.rotate 1) k (by simp)).symm

private abbrev blueStep (x y : A × B) : A × B := (y.1, x.2)

private theorem edges_rotate (L : List (A × B)) (k : ℕ) :
    gridEdges (L.rotate k) = gridEdges L := by
  change (L.rotate k : Multiset (A × B)) + (cyclicSteps blueStep (L.rotate k) : Multiset (A × B)) =
    (L : Multiset (A × B)) + (cyclicSteps blueStep L : Multiset (A × B))
  rw [cyclicSteps_rotate]
  exact congrArg₂ (· + ·) (Multiset.coe_eq_coe.mpr (L.rotate_perm k))
    (Multiset.coe_eq_coe.mpr ((cyclicSteps blueStep L).rotate_perm k))

private theorem loopCost_rotate [LinearOrder α] (L : List α) (k : ℕ) :
    loopCost (L.rotate k) = loopCost L := by
  change (cyclicSteps stepCost (L.rotate k)).sum = (cyclicSteps stepCost L).sum
  rw [cyclicSteps_rotate]
  exact ((cyclicSteps stepCost L).rotate_perm k).sum_eq

private theorem wind_rotate [LinearOrder A] [LinearOrder B] (L : List (A × B)) (k : ℕ) :
    gridWind (L.rotate k) = gridWind L := by
  simp only [gridWind, List.map_rotate, loopCost_rotate]

/-- All steps strictly internal to `x :: s`. -/
private def internalSteps (f : α → α → β) (x : α) (s : List α) : List β :=
  List.zipWith f (x :: s) s

private def lastAt (x : α) (s : List α) : α := (x :: s).getLast (by simp)

/-- Walking the list `x :: s` and then taking a step to `z`. -/
private theorem zip_to_end (f : α → α → β) (x : α) (s : List α) (z : α) :
    List.zipWith f (x :: s) (s ++ [z]) = internalSteps f x s ++ [f (lastAt x s) z] := by
  induction s generalizing x with
  | nil => rfl
  | cons y s ih =>
    simpa only [List.cons_append, List.zipWith_cons_cons, internalSteps, lastAt,
      List.getLast_cons_cons] using congrArg (List.cons (f x y)) (ih y)

private theorem cyclicSteps_cons (f : α → α → β) (x : α) (s : List α) :
    cyclicSteps f (x :: s) = internalSteps f x s ++ [f (lastAt x s) x] := by
  simpa [cyclicSteps] using zip_to_end f x s x

private theorem cyclicSteps_append (f : α → α → β) (x y : α) (s t : List α) :
    cyclicSteps f ((x :: s) ++ (y :: t)) =
      (internalSteps f x s ++ [f (lastAt x s) y]) ++ (internalSteps f y t ++ [f (lastAt y t) x]) := by
  have hr : ((x :: s) ++ (y :: t)).rotate 1 = (s ++ [y]) ++ (t ++ [x]) := by
    simp [List.append_assoc]
  rw [cyclicSteps, hr, List.zipWith_append (show (x :: s).length = (s ++ [y]).length by simp),
    zip_to_end, zip_to_end]

private theorem edges_cut (x y : A × B) (s t : List (A × B))
    (h : x.1 = y.1 ∨ (lastAt x s).2 = (lastAt y t).2) :
    gridEdges ((x :: s) ++ (y :: t)) = gridEdges (x :: s) + gridEdges (y :: t) := by
  change ((x :: s) ++ (y :: t) : Multiset (A × B)) + (cyclicSteps blueStep ((x :: s) ++ (y :: t)) : Multiset (A × B)) =
    ((x :: s : Multiset (A × B)) + (cyclicSteps blueStep (x :: s) : Multiset (A × B))) +
    ((y :: t : Multiset (A × B)) + (cyclicSteps blueStep (y :: t) : Multiset (A × B)))
  rw [cyclicSteps_append, cyclicSteps_cons, cyclicSteps_cons]
  simp only [← Multiset.coe_add, blueStep]
  rcases h with h | h <;> rw [h] <;> ac_rfl

private theorem loopCost_map [LinearOrder γ] (g : α → γ) (L : List α) :
    loopCost (L.map g) = (cyclicSteps (fun p q => stepCost (g p) (g q)) L).sum := by
  simp only [loopCost, cyclicSteps, ← List.map_rotate, List.zipWith_map]

/-- Rewiring two transitions can create at most one new descent on one coordinate. -/
private theorem switch_cost [LinearOrder α] (p q x y : α) :
    stepCost p x + stepCost q y ≤ stepCost p y + stepCost q x + 1 := by
  unfold stepCost
  split_ifs <;> first | decide | order

private theorem wind_cut [LinearOrder A] [LinearOrder B] (x y : A × B) (s t : List (A × B))
    (h : x.1 = y.1 ∨ (lastAt x s).2 = (lastAt y t).2) :
    gridWind (x :: s) + gridWind (y :: t) ≤ gridWind ((x :: s) ++ (y :: t)) + 1 := by
  simp only [gridWind, loopCost_map, cyclicSteps_append, cyclicSteps_cons, List.sum_append,
    List.sum_singleton]
  rcases h with h | h
  · rw [h]
    have := switch_cost (lastAt x s).2 (lastAt y t).2 x.2 y.2
    omega
  · rw [h]
    have := switch_cost (lastAt x s).1 (lastAt y t).1 x.1 y.1
    omega

/-- Exhibit two occurrences of an equal image, in their order along the list. -/
private theorem duplicate_decomp (g : α → β) {L : List α} (h : ¬ (L.map g).Nodup) :
    ∃ (p q w : List α) (x y : α), L = p ++ x :: (q ++ y :: w) ∧ g x = g y := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases hm : g a ∈ L.map g
    · obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      obtain ⟨q, w, rfl, _⟩ := List.eq_append_cons_of_mem hb
      exact ⟨[], q, w, a, b, rfl, he.symm⟩
    · obtain ⟨p, q, w, x, y, rfl, he⟩ := ih (by simpa [hm] using h)
      exact ⟨a :: p, q, w, x, y, rfl, he⟩

private theorem end_as_cons (p : List α) (y : α) :
    ∃ x s, p ++ [y] = x :: s ∧ lastAt x s = y := by
  cases p with
  | nil => exact ⟨y, [], rfl, rfl⟩
  | cons x s =>
    refine ⟨x, s ++ [y], rfl, ?_⟩
    exact List.getLast_concat (l := x :: s) (a := y)

/-- A repeated first projection gives two pieces with equal initial rows; a repeated
second projection gives two pieces with equal terminal columns. -/
private theorem find_cut {L : List (A × B)}
    (h : ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup) :
    ∃ (x y : A × B) (s t : List (A × B)), L.IsRotated ((x :: s) ++ (y :: t)) ∧
      (x.1 = y.1 ∨ (lastAt x s).2 = (lastAt y t).2) := by
  rcases h with h | h
  · obtain ⟨p, q, w, x, y, rfl, he⟩ := duplicate_decomp Prod.fst h
    refine ⟨x, y, q, w ++ p, ⟨p.length, ?_⟩, Or.inl he⟩
    rw [List.rotate_append_length_eq]
    simp [List.append_assoc]
  · obtain ⟨p, q, w, x, y, rfl, he⟩ := duplicate_decomp Prod.snd h
    obtain ⟨u, s, hu, hlastU⟩ := end_as_cons q y
    obtain ⟨v, t, hv, hlastV⟩ := end_as_cons (w ++ p) x
    refine ⟨u, v, s, t, ⟨(p ++ [x]).length, ?_⟩, Or.inr (by rwa [hlastU, hlastV, eq_comm])⟩
    rw [← hu, ← hv]
    have hh : p ++ x :: (q ++ y :: w) = (p ++ [x]) ++ ((q ++ [y]) ++ w) := by
      simp [List.append_assoc]
    rw [hh, List.rotate_append_length_eq]
    simp [List.append_assoc]

private theorem le_of_step_zero [LinearOrder α] {x y : α} (h : stepCost x y = 0) : x ≤ y := by
  by_contra! hlt
  simp [stepCost, hlt] at h

/-- If a linear path has winding zero, its endpoints are in increasing order. -/
private theorem le_of_path_zero [LinearOrder α] (a : α) (s : List α) (z : α)
    (h : (List.zipWith stepCost (a :: s) (s ++ [z])).sum = 0) : a ≤ z := by
  induction s generalizing a with
  | nil => exact le_of_step_zero (by simpa using h)
  | cons b s ih =>
    change stepCost a b + (List.zipWith stepCost (b :: s) (s ++ [z])).sum = 0 at h
    exact (le_of_step_zero (x := a) (y := b) (by omega)).trans (ih b (by omega))

private theorem loopCost_pos [LinearOrder α] {L : List α} (hd : L.Nodup) (hl : 2 ≤ L.length) :
    1 ≤ loopCost L := by
  match L with
  | [] | [_] => simp at hl
  | a :: b :: s =>
    have hab : a ≠ b := fun he => (List.nodup_cons.mp hd).1 (by simp [he])
    by_contra! hz
    rw [loopCost, List.zipWith_rotate_one, List.sum_cons] at hz
    have h₁ := le_of_step_zero (x := a) (y := b) (by omega)
    exact hab (h₁.antisymm (le_of_path_zero b s a (by omega)))

private theorem two_le_length {L : List (A × B)} (hn : (gridEdges L).Nodup) (hne : L ≠ []) :
    2 ≤ L.length := by
  match L with
  | [] => exact (hne rfl).elim
  | [x] => simp [gridEdges, cyclicGridBlue] at hn
  | _ :: _ :: _ => simp

/-- Split an edge-simple nonempty closed grid trail into simple grid cycles, keeping
all edge multiplicities. Each cut increases the total winding by at most one. -/
theorem split_grid_loop [LinearOrder A] [LinearOrder B] (L : List (A × B))
    (hn : (gridEdges L).Nodup) (hne : L ≠ []) :
    ∃ F : Multiset (List (A × B)), (∀ l ∈ F, gridSimple l) ∧
      (F.map gridEdges).sum = gridEdges L ∧ F.card + 1 ≤ gridWind L := by
  classical
  by_cases hs : gridSimple L
  · refine ⟨{L}, by simpa using hs, by simp, ?_⟩
    obtain ⟨hl, hr, hc⟩ := hs
    have h₁ := loopCost_pos hr (by simpa using hl)
    have h₂ := loopCost_pos hc (by simpa using hl)
    simpa only [Multiset.card_singleton, gridWind] using Nat.add_le_add h₁ h₂
  · have hl := two_le_length hn hne
    have hrep : ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup := by
      by_contra! h
      exact hs ⟨hl, h.1, h.2⟩
    obtain ⟨x, y, s, t, ⟨k, hrot⟩, hcut⟩ := find_cut hrep
    have he : gridEdges L = gridEdges (x :: s) + gridEdges (y :: t) := by
      rw [← edges_rotate L k, hrot, edges_cut x y s t hcut]
    have hw : gridWind (x :: s) + gridWind (y :: t) ≤ gridWind L + 1 := by
      rw [← wind_rotate L k, hrot]
      exact wind_cut x y s t hcut
    rw [he, Multiset.nodup_add] at hn
    obtain ⟨F, hF, heF, hwF⟩ := split_grid_loop (x :: s) hn.1 (by simp)
    obtain ⟨G, hG, heG, hwG⟩ := split_grid_loop (y :: t) hn.2.1 (by simp)
    refine ⟨F + G, fun l hm => (Multiset.mem_add.mp hm).elim (hF l) (hG l), ?_, ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add, heF, heG, he]
    · rw [Multiset.card_add]
      omega
termination_by L.length
decreasing_by
  all_goals
    have hlen := congrArg List.length hrot
    simp only [List.length_rotate, List.length_append, List.length_cons] at hlen ⊢
    omega

end Erdos184.Bip
