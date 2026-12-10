import Submission.Graph.Basic

/-!
# A linear partition into simple paths

We store one path rooted at each vertex, allowing singleton vertex lists while the
partition is under construction. In addition there is an active path. To move its
root from `v` to `u` along a new edge `uv`, we would like to extend the active path.
If `u` already occurs on it, reverse the prefix before `u`. This uses `uv` in place
of `ux`, where `x` preceded `u`, and gives a simple path rooted at `x`. Store it
there and use the old reserved path at `x` to continue with the freed edge `ux`.
The paths have disjoint edges, so the switch consumes a fresh reserve each time.

Whenever there is no unused edge incident to the active root, its path can be
set aside and that root retired. Thus at most one extra path per vertex is needed.
-/

namespace CyclePartition

namespace PathPartition

private abbrev EdgeBag := Multiset (Sym2 ℕ)

/-- Edge multiset: multiplicities track both coverage and edge-disjointness. -/
private def bag (l : List ℕ) : EdgeBag := ↑(links l)

@[simp] private theorem bag_nil : bag [] = 0 := rfl

@[simp] private theorem bag_one (v : ℕ) : bag [v] = 0 := rfl

private theorem bag_step (x y : ℕ) (p : List ℕ) :
    bag (x :: y :: p) = {s(x,y)} + bag (y :: p) := by
  simp [bag, Multiset.singleton_add]

private theorem bag_glue (p : List ℕ) (x : ℕ) (q : List ℕ) :
    bag (p ++ x :: q) = bag (p ++ [x]) + bag (x :: q) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp [bag_step]
    | cons b p =>
      simp only [List.cons_append, bag_step] at ih ⊢
      rw [ih]; abel

private theorem bag_cross (p : List ℕ) (x u : ℕ) (q : List ℕ) :
    bag ((p ++ [x]) ++ u :: q) = bag (p ++ [x]) + {s(u,x)} + bag (u :: q) := by
  rw [List.append_assoc]
  change bag (p ++ x :: u :: q) = _
  rw [bag_glue, bag_step, Sym2.eq_swap (a := x) (b := u)]
  abel

private theorem bag_reverse (p : List ℕ) : bag p.reverse = bag p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      rw [List.reverse_cons, List.reverse_cons]
      rw [bag_cross, ← List.reverse_cons, ih, bag_step a b]
      simp [add_comm]

/-- Reverse the prefix before `u`. The new connecting edge and the freed edge are
accounted for *with multiplicity* in the last identity. -/
private theorem rotate_path {u v : ℕ} {p : List ℕ} (hne : u ≠ v)
    (hn : (v :: p).Nodup) (hu : u ∈ v :: p) :
    ∃ x q, u ≠ x ∧ (x :: q).Nodup ∧ s(u,x) ∈ bag (v :: p) ∧
      ({s(u,x)} : EdgeBag) + bag (x :: q) = {s(u,v)} + bag (v :: p) := by
  obtain ⟨a, b, rfl, _⟩ := List.eq_append_cons_of_mem ((List.mem_cons.mp hu).resolve_left hne)
  change ((v :: a) ++ u :: b).Nodup at hn
  change ∃ x q, u ≠ x ∧ (x :: q).Nodup ∧ s(u,x) ∈ bag ((v :: a) ++ u :: b) ∧ _
  obtain h | ⟨c, x, hc⟩ := List.eq_nil_or_concat' (v :: a)
  · cases h
  have hr : (v :: a).reverse = x :: c.reverse := by simp [hc, List.reverse_append]
  have hq : ((v :: a).reverse ++ u :: b).Nodup :=
    ((List.reverse_perm (v :: a)).append_right _).nodup_iff.mpr hn
  rw [hr, List.cons_append] at hq
  refine ⟨x, c.reverse ++ u :: b, ?_, hq, ?_, ?_⟩
  · rintro rfl
    exact (List.nodup_cons.mp hq).1 List.mem_append_cons_self
  · rw [hc, bag_cross]
    simp
  · have h_old : bag ((v :: a) ++ u :: b) =
        bag (v :: a) + {s(u,x)} + bag (u :: b) := by rw [hc, bag_cross]
    have h_new : bag ((v :: a).reverse ++ u :: b) =
        bag (v :: a) + {s(u,v)} + bag (u :: b) := by
      rw [List.reverse_cons, bag_cross, ← List.reverse_cons, bag_reverse]
    change {s(u,x)} + bag ((x :: c.reverse) ++ u :: b) = {s(u,v)} + bag ((v :: a) ++ u :: b)
    rw [← hr, h_new, h_old]
    abel

/-- `r x` is the tail of the path reserved at `x`. -/
private def bank (T : Vertices) (r : ℕ → List ℕ) : EdgeBag :=
  ∑ x ∈ T, bag (x :: r x)

private theorem bank_erase {T : Vertices} {x : ℕ} (r : ℕ → List ℕ) (hx : x ∈ T) :
    bag (x :: r x) + bank (T.erase x) r = bank T r :=
  T.add_sum_erase (fun y => bag (y :: r y)) hx

private theorem bank_replace {T : Vertices} {x : ℕ} (r : ℕ → List ℕ) (q : List ℕ)
    (hx : x ∈ T) : bank T (Function.update r x q) = bag (x :: q) + bank (T.erase x) r := by
  rw [← bank_erase _ hx, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]

/-- Add an edge at the active root, leaving a new active path at its other end.
`T` contains the roots of the as-yet unused reserves for this augmentation. -/
private theorem augment (T : Vertices) (u v : ℕ) (p : List ℕ) (r : ℕ → List ℕ)
    (huv : u ≠ v) (hp : (v :: p).Nodup) (hr : ∀ y ∈ T, (y :: r y).Nodup)
    (hn : (({s(u,v)} : EdgeBag) + (bag (v :: p) + bank T r)).Nodup)
    (ht : ∀ y, s(u,y) ∈ bag (v :: p) + bank T r → y ∈ T) :
    ∃ p' r', (u :: p').Nodup ∧ (∀ y ∈ T, (y :: r' y).Nodup) ∧
      bag (u :: p') + bank T r' = {s(u,v)} + (bag (v :: p) + bank T r) := by
  classical
  by_cases hu : u ∈ v :: p
  · obtain ⟨x, q, hux, hq, hxP, hflip⟩ := rotate_path huv hp hu
    have hPB := Multiset.nodup_add.mp (Multiset.nodup_add.mp hn).2.1
    have hxT : x ∈ T := ht x (Multiset.mem_add.mpr (Or.inl hxP))
    have hxB : s(u,x) ∉ bank T r := Multiset.disjoint_left.mp hPB.2.2 hxP
    have hbank := bank_erase r hxT
    have hn' : (({s(u,x)} : EdgeBag) + (bag (x :: r x) + bank (T.erase x) r)).Nodup := by
      rw [hbank, Multiset.singleton_add]
      exact Multiset.nodup_cons.mpr ⟨hxB, hPB.2.1⟩
    have ht' : ∀ y, s(u,y) ∈ bag (x :: r x) + bank (T.erase x) r → y ∈ T.erase x := by
      rw [hbank]
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, ht y (Multiset.mem_add.mpr (Or.inr hy))⟩
      rintro rfl
      exact hxB hy
    obtain ⟨p', r', hp', hr', heq⟩ := augment (T.erase x) u x (r x) r hux (hr x hxT)
      (fun y hy => hr y (Finset.mem_of_mem_erase hy)) hn' ht'
    refine ⟨p', Function.update r' x q, hp', ?_, ?_⟩
    · intro y hy
      by_cases h : y = x
      · subst y; simpa using hq
      · rw [Function.update_of_ne h]
        exact hr' y (Finset.mem_erase.mpr ⟨h, hy⟩)
    · calc
        _ = bag (x :: q) + (bag (u :: p') + bank (T.erase x) r') := by
          rw [bank_replace _ _ hxT]; abel
        _ = bag (x :: q) + ({s(u,x)} + bank T r) := by rw [heq, hbank]
        _ = ({s(u,x)} + bag (x :: q)) + bank T r := by abel
        _ = _ := by rw [hflip]; abel
  · refine ⟨v :: p, r, List.nodup_cons.mpr ⟨hu, hp⟩, hr, ?_⟩
    rw [bag_step]; abel
termination_by T.card
decreasing_by exact Finset.card_erase_lt_of_mem hxT

private def bags (ps : List (List ℕ)) : EdgeBag := (ps.map bag).sum

@[simp] private theorem bags_nil : bags [] = 0 := rfl

private theorem bags_cons (p : List ℕ) (ps : List (List ℕ)) :
    bags (p :: ps) = bag p + bags ps := rfl

/-- `F` denotes unused edges, and `T` contains the vertices not yet retired. The
ambient `E` bounds the multiset of all edges involved, ensuring no edge is reused. -/
private theorem finish_paths (S : Vertices) (E : Edges) (hE : On S E)
    (T : Vertices) (F : Edges) (v : ℕ) (p : List ℕ) (r : ℕ → List ℕ)
    (hF : On T F) (hv : v ∈ T) (hp : (v :: p).Nodup) (hr : ∀ y ∈ S, (y :: r y).Nodup)
    (hsub : F.val + (bag (v :: p) + bank S r) ≤ E.val) :
    ∃ ps, (∀ l ∈ ps, l.Nodup) ∧ bags ps = F.val + (bag (v :: p) + bank S r) ∧
      ps.length ≤ S.card + T.card := by
  classical
  by_cases hempty : F = ∅
  · subst F
    refine ⟨(v :: p) :: S.toList.map (fun y => y :: r y), ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hm
      · exact hp
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
        exact hr y (Finset.mem_toList.mp hy)
    · simp [bags, List.map_map, Function.comp_def, Finset.sum_map_toList, bank]
    · have := Finset.card_pos.mpr ⟨v, hv⟩
      simp only [List.length_cons, List.length_map, Finset.length_toList]
      omega
  by_cases hmove : ∃ u, s(u,v) ∈ F
  · obtain ⟨u, he⟩ := hmove
    have herase : ({s(u,v)} : EdgeBag) + (F.erase s(u,v)).val = F.val := by
      rw [Multiset.singleton_add, Finset.erase_val]
      exact Multiset.cons_erase he
    have hkeep (B : EdgeBag) : (F.erase s(u,v)).val + ({s(u,v)} + B) = F.val + B := by
      rw [← herase]; abel
    have hsm : ({s(u,v)} : EdgeBag) + (bag (v :: p) + bank S r) ≤ E.val := by
      refine (Multiset.le_add_left _ (F.erase s(u,v)).val).trans ?_
      rwa [hkeep]
    have ht (y : ℕ) (hy : s(u,y) ∈ bag (v :: p) + bank S r) : y ∈ S :=
      (hE (Multiset.mem_of_le hsub (Multiset.mem_add.mpr (Or.inr hy)))).2.2
    obtain ⟨p', r', hp', hr', heq⟩ := augment S u v p r (hF he).1 hp hr
      (Multiset.nodup_of_le hsm E.nodup) ht
    have htot : (F.erase s(u,v)).val + (bag (u :: p') + bank S r') =
        F.val + (bag (v :: p) + bank S r) := by rw [heq, hkeep]
    obtain ⟨ps, hps, heqs, hsize⟩ := finish_paths S E hE T (F.erase s(u,v)) u p' r'
      (fun _ _ h => hF (Finset.mem_of_mem_erase h)) (hF he).2.1 hp' hr' (htot ▸ hsub)
    exact ⟨ps, hps, heqs.trans htot, hsize⟩
  · have hret : On (T.erase v) F := by
      intro a b hab
      obtain ⟨hn, ha, hb⟩ := hF hab
      refine ⟨hn, Finset.mem_erase.mpr ⟨?_, ha⟩, Finset.mem_erase.mpr ⟨?_, hb⟩⟩
      · rintro rfl; apply hmove; exact ⟨b, by rwa [Sym2.eq_swap]⟩
      · rintro rfl; exact hmove ⟨a, hab⟩
    obtain ⟨x, y, he⟩ := Sym2.exists.mp (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hdrop : F.val + (bag (x :: []) + bank S r) ≤ E.val := by
      simpa using (add_le_add_right (Multiset.le_add_left (bank S r) (bag (v :: p))) F.val).trans hsub
    obtain ⟨ps, hps, heqs, hsize⟩ := finish_paths S E hE (T.erase v) F x [] r hret
      (hret he).2.1 (by simp) hr hdrop
    refine ⟨(v :: p) :: ps, ?_, ?_, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hm
      · exact hp
      · exact hps l hm
    · rw [bags_cons, heqs, bag_one, zero_add]; abel
    · have := Finset.card_erase_lt_of_mem hv
      simp only [List.length_cons]; omega
termination_by F.card + T.card
decreasing_by
  · exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem he) _
  · exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hv) _

private theorem bag_short {l : List ℕ} (h : ¬ 2 ≤ l.length) : bag l = 0 := by
  cases l with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil => rfl
    | cons y l => simp at h

private theorem filter_bags (ps : List (List ℕ)) :
    bags (ps.filter fun l => decide (2 ≤ l.length)) = bags ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : 2 ≤ p.length
    · simp [h, bags_cons, ih]
    · simp [h, bags_cons, bag_short h, ih]

private theorem mem_bag (e : Sym2 ℕ) (l : List ℕ) : e ∈ bag l ↔ e ∈ pathEdges l := by
  simp [bag, pathEdges]

private theorem mem_bags (e : Sym2 ℕ) (ps : List (List ℕ)) :
    e ∈ bags ps ↔ ∃ p ∈ ps.map pathEdges, e ∈ p := by
  induction ps with
  | nil => simp
  | cons l ps ih => simp [bags_cons, Multiset.mem_add, mem_bag, ih]

private theorem pairwise_of_nodup (ps : List (List ℕ)) (hn : (bags ps).Nodup) :
    (ps.map pathEdges).Pairwise Disjoint := by
  induction ps with
  | nil => simp
  | cons l ps ih =>
    rw [bags_cons, Multiset.nodup_add] at hn
    refine List.pairwise_cons.mpr ⟨?_, ih hn.2.1⟩
    intro p hp
    refine Finset.disjoint_left.mpr fun {e} he hep => ?_
    exact Multiset.disjoint_left.mp hn.2.2 ((mem_bag e l).mpr he)
      ((mem_bags e ps).mpr ⟨p, hp, hep⟩)

private theorem splits_of_bags {ps : List (List ℕ)} {E : Edges} (h : bags ps = E.val) :
    Splits E (ps.map pathEdges) := by
  refine ⟨pairwise_of_nodup ps (h ▸ E.nodup), fun e => ?_⟩
  change e ∈ E.val ↔ _
  rw [← h]
  exact mem_bags e ps

end PathPartition

open PathPartition in
/-- Every simple graph on `S` admits an edge partition into at most `2 * S.card`
nontrivial simple paths. -/
theorem path_partition (S : Vertices) (E : Edges) (hE : On S E) :
    ∃ paths : List (List ℕ), Splits E (paths.map pathEdges) ∧
      (∀ l ∈ paths, l.Nodup ∧ 2 ≤ l.length) ∧ paths.length ≤ 2 * S.card := by
  classical
  by_cases hempty : E = ∅
  · subst E
    exact ⟨[], by simp [Splits], by simp, by simp⟩
  obtain ⟨x, y, he⟩ := Sym2.exists.mp (Finset.nonempty_iff_ne_empty.mpr hempty)
  have h0 : bank S (fun _ => []) = 0 := by simp [bank]
  obtain ⟨ps, hps, heqs, hsize⟩ := finish_paths S E hE S E x [] (fun _ => []) hE
    (hE he).2.1 (by simp) (by simp) (by simp [h0])
  refine ⟨ps.filter (fun l => decide (2 ≤ l.length)), splits_of_bags ?_, ?_, ?_⟩
  · rw [filter_bags, heqs]; simp [h0]
  · intro l hl
    obtain ⟨hm, hlen⟩ := List.mem_filter.mp hl
    exact ⟨hps l hm, of_decide_eq_true hlen⟩
  · have := List.length_filter_le (fun (l : List ℕ) => decide (2 ≤ l.length)) ps
    omega

/-- Uniform linear bound for partitions into simple paths and legal cycles. In fact
the path-only partition suffices, so the cycle list may be chosen empty. -/
theorem path_cycle_partition :
    ∃ K : ℕ, ∀ (S : Vertices) (E : Edges), On S E →
      ∃ paths : List (List ℕ), ∃ cycles : List Edges,
        Splits E ((paths.map pathEdges) ++ cycles) ∧
        (∀ l ∈ paths, l.Nodup ∧ 2 ≤ l.length) ∧
        (∀ p ∈ cycles, Legal p) ∧ paths.length + cycles.length ≤ K * S.card := by
  refine ⟨2, ?_⟩
  intro S E hE
  obtain ⟨ps, hsplit, hps, hsize⟩ := path_partition S E hE
  exact ⟨ps, [], by simpa using hsplit, hps, by simp, by simpa using hsize⟩

end CyclePartition
