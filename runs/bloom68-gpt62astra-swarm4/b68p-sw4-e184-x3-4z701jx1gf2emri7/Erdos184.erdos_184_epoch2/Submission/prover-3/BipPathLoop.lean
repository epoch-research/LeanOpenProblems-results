import Submission.BipPathsDefs

/-!
# Projecting a closed grid trail to simple paths

Read the red cells with rows in `V` and columns in `Vᵒᵈ`. A run with both coordinates
strictly increasing gives a single path: in `V`, each new pair prepended to the run lies
strictly outside the interval containing the old path. At a break we keep the intervening
blue edge as a one-edge path. We also keep the closing blue edge as a one-edge path.
-/

namespace Erdos184.Bip

variable {V : Type*}

private abbrev Cell (V : Type*) := V × Vᵒᵈ
private abbrev high (x : Cell V) : V := OrderDual.ofDual x.2
private abbrev blue (x y : Cell V) : Cell V := (y.1, x.2)
private abbrev project (x : Cell V) : Sym2 V := s(x.1, high x)

/-- Read the reds `x :: t`, including one last blue step to the row of `z`. -/
private def trailEdges (x : Cell V) (t : List (Cell V)) (z : Cell V) : Multiset (Cell V) :=
  (x :: t : Multiset _) + (List.zipWith blue (x :: t) (t ++ [z]) : Multiset _)

private theorem trailEdges_nil (x z : Cell V) : trailEdges x [] z = x ::ₘ {blue x z} := rfl

private theorem trailEdges_cons (x y : Cell V) (t : List (Cell V)) (z : Cell V) :
    trailEdges x (y :: t) z = x ::ₘ blue x y ::ₘ trailEdges y t z := by
  change (x ::ₘ (y :: t : Multiset _)) +
    (blue x y ::ₘ (List.zipWith blue (y :: t) (t ++ [z]) : Multiset _)) = _
  rw [Multiset.cons_add, Multiset.add_cons]
  rfl

private theorem gridEdges_eq_trail (x : Cell V) (t : List (Cell V)) :
    gridEdges (x :: t) = trailEdges x t x := by
  simp only [gridEdges, cyclicGridBlue, trailEdges, List.rotate_cons_succ, List.rotate_zero]

private theorem head_mem_trail (x : Cell V) (t : List (Cell V)) (z : Cell V) :
    x ∈ trailEdges x t z := Multiset.mem_add.mpr (.inl (by simp))

/-- The first blue cell differs from the red on either side of it. -/
private theorem adjacent_ne {x y : Cell V} {t : List (Cell V)} {z : Cell V}
    (hn : (trailEdges x (y :: t) z).Nodup) : x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  rw [trailEdges_cons, Multiset.nodup_cons, Multiset.nodup_cons] at hn
  constructor
  · intro h
    exact hn.1 (Multiset.mem_cons.mpr (.inl (Prod.ext h rfl)))
  · intro h
    have he : blue x y = y := Prod.ext rfl h
    exact hn.2.1 (he.symm ▸ head_mem_trail y t z)

/-- Cost on one coordinate of the same linear traversal, including the last step. -/
private def costTo {α β : Type*} [LinearOrder β] (g : α → β) (x : α) (t : List α)
    (z : α) : ℕ :=
  (List.zipWith (fun a b => stepCost (g a) (g b)) (x :: t) (t ++ [z])).sum

private theorem costTo_cons {α β : Type*} [LinearOrder β] (g : α → β) (x y : α)
    (t : List α) (z : α) : costTo g x (y :: t) z = stepCost (g x) (g y) + costTo g y t z := rfl

private theorem loopCost_eq_costTo {α β : Type*} [LinearOrder β] (g : α → β) (x : α)
    (t : List α) : loopCost ((x :: t).map g) = costTo g x t x := by
  simp only [loopCost, costTo, ← List.map_rotate, List.zipWith_map, List.rotate_cons_succ,
    List.rotate_zero]

private theorem le_of_zero_step {α : Type*} [LinearOrder α] {a b : α} (h : stepCost a b = 0) :
    a ≤ b := by
  by_contra! hlt
  simp [stepCost, hlt] at h

private theorem le_of_costTo_zero {α β : Type*} [LinearOrder β] (g : α → β) (x : α)
    (t : List α) (z : α) (h : costTo g x t z = 0) : g x ≤ g z := by
  induction t generalizing x with
  | nil => exact le_of_zero_step h
  | cons y t ih =>
    rw [costTo_cons] at h
    exact (le_of_zero_step (a := g x) (b := g y) (by omega)).trans (ih y (by omega))

private theorem multi_pair (a b : V) : pathMulti [a, b] = {s(a,b)} := rfl

private theorem multi_prepend (a b c : V) (r : List V) :
    pathMulti (a :: b :: c :: r) = s(a,b) ::ₘ s(c,b) ::ₘ pathMulti (c :: r) := by
  rw [Sym2.eq_swap (a := c) (b := b)]
  rfl

variable [LinearOrder V]

private theorem good_pair {a b : V} (h : a < b) : goodPath [a, b] := by simp [goodPath, h.ne]

/-- The unfinished run starts at the row of `x`, and all its vertices lie between
that row and the high endpoint of `x`. -/
private structure RunHead (x : Cell V) (r : List V) : Prop where
  good : goodPath (x.1 :: r)
  bounds : ∀ v ∈ x.1 :: r, x.1 ≤ v ∧ v ≤ high x

private theorem run_pair {x : Cell V} (hx : x.1 < high x) : RunHead x [high x] :=
  ⟨good_pair hx, by simp [hx.le]⟩

private theorem run_prepend {x y : Cell V} {r : List V} (h : RunHead y r) (hx : x.1 < high x)
    (hs : x.1 < y.1 ∧ x.2 < y.2) : RunHead x (high x :: y.1 :: r) := by
  have interior (v : V) (hv : v ∈ y.1 :: r) : x.1 < v ∧ v < high x :=
    ⟨hs.1.trans_le (h.bounds v hv).1, (h.bounds v hv).2.trans_lt hs.2.ofDual⟩
  constructor
  · refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, h.good.1⟩⟩, by simp⟩
    · intro hm
      rcases List.mem_cons.mp hm with he | hv
      · exact hx.ne he
      · exact lt_irrefl _ (interior _ hv).1
    · intro hv
      exact lt_irrefl _ (interior _ hv).2
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨le_rfl, hx.le⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨hx.le, le_rfl⟩
    · exact ⟨(interior _ hv).1.le, (interior _ hv).2.le⟩

/-- Cover a linear traversal, distinguishing its first run from the other paths `P`.
In the base case `P` consists just of the closing blue edge. Breaking an internal
transition adds two paths to `P` and costs at least one descent. -/
private theorem cover_trail (x : Cell V) (t : List (Cell V)) (z : Cell V)
    (hn : (trailEdges x t z).Nodup) (hlt : ∀ e ∈ trailEdges x t z, e.1 < high e) :
    ∃ (r : List V) (P : Multiset (List V)), RunHead x r ∧ (∀ p ∈ P, goodPath p) ∧
      pathMulti (x.1 :: r) + (P.map pathMulti).sum = (trailEdges x t z).map project ∧
      P.card ≤ 2 * (costTo Prod.fst x t z + costTo Prod.snd x t z) + 1 := by
  induction t generalizing x with
  | nil =>
    have hx := hlt x (head_mem_trail x [] z)
    have hb := hlt (blue x z) (by simp [trailEdges_nil])
    refine ⟨[high x], {[z.1, high x]}, run_pair hx, ?_, ?_, ?_⟩
    · simpa using good_pair hb
    · simp only [trailEdges_nil, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_singleton,
        multi_pair, Multiset.singleton_add]
    · rw [Multiset.card_singleton]
      omega
  | cons y t ih =>
    have hne := adjacent_ne hn
    rw [trailEdges_cons] at hn hlt
    have hy := (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hn).2).2
    obtain ⟨r, P, hr, hp, he, hc⟩ := ih y hy
      (fun e hm => hlt e (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hm)))
    have hx := hlt x (Multiset.mem_cons_self _ _)
    by_cases hs : x.1 < y.1 ∧ x.2 < y.2
    · refine ⟨high x :: y.1 :: r, P, run_prepend hr hx hs, hp, ?_, ?_⟩
      · simp only [multi_prepend, trailEdges_cons, Multiset.map_cons, Multiset.cons_add, he]
      · simp only [costTo_cons]
        omega
    · have hb := hlt (blue x y) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hcost : 1 ≤ stepCost x.1 y.1 + stepCost x.2 y.2 := by
        by_contra! hz
        exact hs ⟨lt_of_le_of_ne (le_of_zero_step (by omega)) hne.1,
          lt_of_le_of_ne (le_of_zero_step (by omega)) hne.2⟩
      refine ⟨[high x], [y.1, high x] ::ₘ (y.1 :: r) ::ₘ P, run_pair hx, ?_, ?_, ?_⟩
      · exact Multiset.forall_mem_cons.mpr
          ⟨good_pair hb, Multiset.forall_mem_cons.mpr ⟨hr.good, hp⟩⟩
      · simp only [trailEdges_cons, Multiset.map_cons, Multiset.sum_cons, multi_pair, he,
          Multiset.singleton_add]
      · simp only [Multiset.card_cons, costTo_cons]
        omega

/-- A closed edge-simple trail has a row descent. Otherwise the first two rows
would satisfy inequalities in both directions, although their shared blue step
forces them to be distinct. -/
private theorem closed_row_pos {x : Cell V} {t : List (Cell V)} (hn : (trailEdges x t x).Nodup) :
    1 ≤ costTo Prod.fst x t x := by
  cases t with
  | nil => simp [trailEdges_nil, blue] at hn
  | cons y t =>
    have hxy := (adjacent_ne hn).1
    by_contra! hz
    rw [costTo_cons] at hz
    exact hxy (le_antisymm (le_of_zero_step (by omega))
      (le_of_costTo_zero Prod.fst y t x (by omega)))

/-- Project a nonempty edge-simple grid loop consisting of lower-high pairs to
simple paths, with multiplicities preserved and at most four paths per unit of winding. -/
theorem grid_loop_to_paths (L : List (V × Vᵒᵈ)) (hne : L ≠ []) (hn : (gridEdges L).Nodup)
    (hlt : ∀ e ∈ gridEdges L, e.1 < OrderDual.ofDual e.2) :
    ∃ P : Multiset (List V), (∀ p ∈ P, goodPath p) ∧
      (P.map pathMulti).sum = (gridEdges L).map (fun e => s(e.1, OrderDual.ofDual e.2)) ∧
      P.card ≤ 4 * gridWind L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons x t =>
    rw [gridEdges_eq_trail] at hn hlt ⊢
    obtain ⟨r, P, hr, hp, he, hc⟩ := cover_trail x t x hn hlt
    refine ⟨(x.1 :: r) ::ₘ P, Multiset.forall_mem_cons.mpr ⟨hr.good, hp⟩, ?_, ?_⟩
    · simpa only [Multiset.map_cons, Multiset.sum_cons] using he
    · simp only [Multiset.card_cons, gridWind, loopCost_eq_costTo]
      -- Counting the first run gives `2 * wind + 2`; the positive row winding absorbs the `2`.
      have hpos := closed_row_pos hn
      omega

end Erdos184.Bip
