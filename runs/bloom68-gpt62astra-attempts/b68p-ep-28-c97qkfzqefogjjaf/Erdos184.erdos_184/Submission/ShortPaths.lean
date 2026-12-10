import Submission.Stages

/-! # One- and two-edge rods for the sparse remainder

Orient the graph toward larger degrees, then pair tails separately at each head and in
each class. Pairing preserves the oriented list of edge occurrences up to reversal of
the second edge. Only an unpaired tail adds a terminal at the head.
-/

namespace EG.Route
namespace ShortPaths

open Filter

variable {V : Type*} [DecidableEq V] {W X : Finset V} {F : ES V} {P : Finset (Finset V)}

/-- A choice of exactly one arc per edge, with degrees nondecreasing along arcs. -/
private structure Orientation (F : ES V) where
  arc : V → V → Prop
  edge : ∀ {x y}, arc x y → s(x,y) ∈ F
  total : ∀ {x y}, s(x,y) ∈ F → arc x y ∨ arc y x
  asymm : ∀ {x y}, arc x y → ¬ arc y x
  increasing : ∀ {x y}, arc x y → deg F x ≤ deg F y

/-- Break equal-degree ties using a classical linear order local to this construction. -/
private noncomputable def orient (hG : Good W F) : Orientation F := by
  let d := deg F
  letI : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let r (x y : V) := d x < d y ∨ d x = d y ∧ x < y
  refine ⟨fun x y => s(x,y) ∈ F ∧ r x y, fun h => h.1, ?_, ?_, ?_⟩
  · intro x y he
    have he' : s(y,x) ∈ F := Sym2.eq_swap ▸ he
    rcases lt_trichotomy (d x) (d y) with h | h | h
    · exact Or.inl ⟨he, Or.inl h⟩
    · rcases lt_or_gt_of_ne (hG x y he).1 with hxy | hyx
      · exact Or.inl ⟨he, Or.inr ⟨h, hxy⟩⟩
      · exact Or.inr ⟨he', Or.inr ⟨h.symm, hyx⟩⟩
    · exact Or.inr ⟨he', Or.inl h⟩
  · rintro x y ⟨_, h⟩ ⟨_, h'⟩
    rcases h with h | ⟨h, hxy⟩ <;> rcases h' with h' | ⟨h', hyx⟩ <;>
      first | omega | exact lt_asymm hxy hyx
  · rintro x y ⟨_, h | ⟨h, _⟩⟩ <;> exact h.le

open scoped Classical in
private noncomputable def outgoing (o : Orientation F) (W : Finset V) (x : V) := W.filter (o.arc x)

open scoped Classical in
private noncomputable def incoming (o : Orientation F) (W : Finset V) (y : V) := W.filter (o.arc · y)

/-- If there are `k` outgoing neighbors then each has degree at least `deg F x ≥ k`.
Counting these incidences by their edges bounds `k²` by `2 * F.card`. -/
private theorem outgoing_le (hG : Good W F) (o : Orientation F) (x : V) :
    (outgoing o W x).card ≤ ⌈Real.sqrt (2 * (F.card : ℝ))⌉₊ := by
  classical
  let O := outgoing o W x
  have hd : O.card ≤ deg F x := by
    rw [← Potential.card_nb hG]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyW, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyW, o.edge hxy⟩
  let r (v : V) (e : Sym2 V) := v ∈ e
  have hs : O.card ^ 2 ≤ 2 * F.card := calc
    O.card ^ 2 = ∑ _y ∈ O, O.card := by simp [pow_two]
    _ ≤ ∑ y ∈ O, deg F y :=
      Finset.sum_le_sum fun _ hy => hd.trans (o.increasing (Finset.mem_filter.mp hy).2)
    _ = ∑ e ∈ F, (Finset.bipartiteBelow r O e).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _e ∈ F, 2 := by
      apply Finset.sum_le_sum
      intro e _
      have hsub : Finset.bipartiteBelow r O e ⊆ e.toFinset := fun _ hv =>
        Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      exact (Finset.card_le_card hsub).trans (by rw [Sym2.card_toFinset]; split <;> decide)
    _ = 2 * F.card := by simp [Nat.mul_comm]
  have hs' : (O.card : ℝ) ^ 2 ≤ 2 * (F.card : ℝ) := by exact_mod_cast hs
  exact Nat.cast_le.mp ((Real.le_sqrt_of_sq_le hs').trans (Nat.le_ceil _))

/-- An unordered edge cannot occur at two different heads. -/
private theorem heads_eq (o : Orientation F) {a b h k : V}
    (ha : o.arc a h) (hb : o.arc b k) (he : s(a,h) = s(b,k)) : h = k := by
  rcases Sym2.eq_iff.mp he with same | ⟨rfl, rfl⟩
  · exact same.2
  · exact (o.asymm ha hb).elim

private theorem oriented_edges (hG : Good W F) (o : Orientation F) :
    (W.toList.flatMap fun h => (incoming o W h).toList.map fun a => s(a,h)).Perm F.toList := by
  classical
  apply (List.perm_ext_iff_of_nodup ?_ F.nodup_toList).mpr
  · intro e
    constructor
    · intro he
      obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hh
      exact Finset.mem_toList.mpr (o.edge (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2)
    · intro he
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab := Finset.mem_toList.mp he
        obtain ⟨_, ha, hb⟩ := hG a b hab
        rcases o.total hab with hr | hr
        · exact List.mem_flatMap.mpr ⟨b, Finset.mem_toList.mpr hb, List.mem_map.mpr
            ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨ha, hr⟩), rfl⟩⟩
        · exact List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha, List.mem_map.mpr
            ⟨b, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hb, hr⟩), Sym2.eq_swap⟩⟩
  · refine List.nodup_flatMap.mpr
      ⟨fun h _ => (Finset.nodup_toList _).map (fun _ _ eq => Sym2.congr_left.mp eq), W.nodup_toList.imp ?_⟩
    intro h k hne e he he'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp he'
    exact hne (heads_eq o (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2 eq.symm)

/-- The numerical slack is uniform in the graph and its partition. -/
private theorem eventually_budget : ∀ᶠ n : ℕ in atTop, ∀ {m q : ℕ},
    (m : ℝ) ≤ (n : ℝ) ^ (1.56 : ℝ) → (q : ℝ) ≤ (n : ℝ) ^ (0.02 : ℝ) →
    ⌈Real.sqrt (2 * (m : ℝ))⌉₊ + q ≤ scale n 0.79 := by
  filter_upwards [eventually_ge_atTop 1,
    Classes.eventually_mul_rpow_le 4 (show (0.78 : ℝ) < 0.79 by norm_num)] with n hn hgap
  intro m q hm hq
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let t := (n : ℝ) ^ (0.78 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hn' (by norm_num)
  have hs : t ^ 2 = (n : ℝ) ^ (1.56 : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hm' : Real.sqrt (2 * (m : ℝ)) ≤ 2 * t := by
    apply Real.sqrt_le_iff.mpr
    rw [← hs] at hm
    exact ⟨by linarith, by nlinarith [sq_nonneg t]⟩
  have hq' : (q : ℝ) ≤ t := hq.trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add]
  apply le_trans _ (Nat.le_ceil _)
  change 4 * t ≤ _ at hgap
  linarith only [hm', hq', ht, hgap, Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (m : ℝ)))]

/-- Consecutive incoming neighbors form a two-edge rod. The last, odd neighbor (if
there is one) gives a single edge whose second terminal is the head itself. -/
private def pairAt (h : V) : List V → List (Rod V)
  | [] => []
  | [a] => [⟨a, [], h⟩]
  | a :: b :: l => ⟨a, [h], b⟩ :: pairAt h l

omit [DecidableEq V] in
private theorem pairAt_edges (h : V) (l : List V) :
    (pairAt h l).flatMap Rod.edgeList = l.map fun a => s(a,h) := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b l ih _ =>
    change s(a,h) :: s(h,b) :: (pairAt h l).flatMap Rod.edgeList = s(a,h) :: s(b,h) :: _
    rw [ih, Sym2.eq_swap (a := h) (b := b)]

private theorem pairAt_load (h x : V) (l : List V) :
    ((pairAt h l).flatMap Rod.ends).count x ≤ l.count x + if h = x then 1 else 0 := by
  induction l using List.twoStepInduction with
  | nil => simp [pairAt]
  | singleton a => simp [pairAt, Rod.ends, List.count_cons, Nat.add_comm]
  | cons_cons a b l ih _ =>
    change (a :: b :: (pairAt h l).flatMap Rod.ends).count x ≤ _
    simp only [List.count_cons]
    omega

private structure Valid (W : Finset V) (P : Finset (Finset V)) (p : Rod V) : Prop where
  simple : p.word.Nodup
  supported : ∀ x ∈ p.word, x ∈ W
  short : p.mid.length ≤ 1
  same : p.mid ≠ [] → Same P p.a p.z

omit [DecidableEq V] in
private theorem pairAt_valid {h : V} {C : Finset V} (hh : h ∈ W) (hC : C ∈ P) (l : List V)
    (hn : l.Nodup) (ok : ∀ a ∈ l, a ≠ h ∧ a ∈ W ∧ a ∈ C) :
    ∀ p ∈ pairAt h l, Valid W P p := by
  induction l using List.twoStepInduction with
  | nil => simp [pairAt]
  | singleton a =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨hne, ha, _⟩ := ok a (.head _)
    exact ⟨by simp [Rod.word, hne], by simp [Rod.word, ha, hh], by simp, by simp⟩
  | cons_cons a b l ih _ =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨h₁, ha, haC⟩ := ok a (.head _)
      obtain ⟨h₂, hb, hbC⟩ := ok b (.tail _ (.head _))
      have hab : a ≠ b := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
      exact ⟨by simp [Rod.word, h₁, hab, h₂.symm], by simp [Rod.word, ha, hb, hh],
        by simp, fun _ => ⟨C, hC, haC, hbC⟩⟩
    · exact ih hn.tail.tail (fun x hx => ok x (.tail _ (.tail _ hx))) p hp

/-- Grouping a finite set of tails by the partition preserves each tail exactly once. -/
private theorem class_split (hP : Classes.IsPartitionOf X P) {I : Finset V} (hI : I ⊆ X) :
    (P.toList.flatMap fun C => (I ∩ C).toList).Perm I.toList := by
  apply (List.perm_ext_iff_of_nodup ?_ I.nodup_toList).mpr
  · intro x
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_inter]
    constructor
    · rintro ⟨C, _, hx, _⟩; exact hx
    · intro hx
      obtain ⟨hC, hxC⟩ := hP.classOf_spec (hI hx)
      exact ⟨_, hC, hx, hxC⟩
  · refine List.nodup_flatMap.mpr ⟨fun C _ => Finset.nodup_toList _, ?_⟩
    apply List.Pairwise.imp_of_mem _ P.nodup_toList
    intro C D hC hD hne x hx hx'
    exact Finset.disjoint_left.mp (hP.disjoint C (Finset.mem_toList.mp hC) D (Finset.mem_toList.mp hD) hne)
      (Finset.mem_inter.mp (Finset.mem_toList.mp hx)).2 (Finset.mem_inter.mp (Finset.mem_toList.mp hx')).2

private noncomputable def rodsAt (P : Finset (Finset V)) (h : V) (I : Finset V) :=
  P.toList.flatMap fun C => pairAt h (I ∩ C).toList

private theorem rodsAt_edges (hP : Classes.IsPartitionOf X P) {I : Finset V} (hI : I ⊆ X) (h : V) :
    ((rodsAt P h I).flatMap Rod.edgeList).Perm (I.toList.map fun a => s(a,h)) := by
  simpa only [rodsAt, List.flatMap_assoc, pairAt_edges, List.map_flatMap] using
    (class_split hP hI).map (fun a => s(a,h))

private theorem count_blocks {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → List β) (x : β) :
    (s.toList.flatMap f).count x = ∑ i ∈ s, (f i).count x :=
  List.count_flatMap.trans (Finset.sum_map_toList _ _)

private theorem rodsAt_load (hP : Classes.IsPartitionOf X P) {I : Finset V} (hI : I ⊆ X) (h x : V) :
    ((rodsAt P h I).flatMap Rod.ends).count x ≤
      (if x ∈ I then 1 else 0) + if h = x then P.card else 0 := by
  have hc := (class_split hP hI).count_eq x
  simp only [count_blocks, I.nodup_toList.count, Finset.mem_toList] at hc
  rw [rodsAt, List.flatMap_assoc, count_blocks]
  calc
    _ ≤ ∑ C ∈ P, ((I ∩ C).toList.count x + if h = x then 1 else 0) :=
      Finset.sum_le_sum fun C _ => pairAt_load h x _
    _ = _ := by rw [Finset.sum_add_distrib, hc]; by_cases he : h = x <;> simp [he]

private noncomputable def rods (W : Finset V) (P : Finset (Finset V)) (o : Orientation F) :=
  W.toList.flatMap fun h => rodsAt P h (incoming o W h)

private theorem rods_valid (hG : Good W F) (o : Orientation F) {p : Rod V} (hp : p ∈ rods W P o) :
    Valid W P p := by
  classical
  obtain ⟨h, hh, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨C, hC, hp⟩ := List.mem_flatMap.mp hp
  apply pairAt_valid (Finset.mem_toList.mp hh) (Finset.mem_toList.mp hC) _ (Finset.nodup_toList _) _ p hp
  intro a ha
  obtain ⟨hi, haC⟩ := Finset.mem_inter.mp (Finset.mem_toList.mp ha)
  obtain ⟨haW, hr⟩ := Finset.mem_filter.mp hi
  exact ⟨(hG a h (o.edge hr)).1, haW, haC⟩

private theorem rods_partition (hG : Good W F) (hWX : W ⊆ X) (hP : Classes.IsPartitionOf X P)
    (o : Orientation F) : ((rods W P o).flatMap Rod.edgeList).Perm F.toList := by
  classical
  rw [rods, List.flatMap_assoc]
  apply List.Perm.trans _ (oriented_edges hG o)
  exact List.Perm.flatMap_left _ fun h _ => rodsAt_edges hP ((Finset.filter_subset ..).trans hWX) h

/-- Each occurrence of `x` as a tail costs one outgoing edge; only the groups at
head `x` itself can contribute more, and each such group contributes at most one. -/
private theorem rods_load (hG : Good W F) (hWX : W ⊆ X) (hP : Classes.IsPartitionOf X P)
    (o : Orientation F) (x : V) :
    ((rods W P o).flatMap Rod.ends).count x ≤ (outgoing o W x).card + P.card := by
  classical
  have hi (h : V) : x ∈ incoming o W h ↔ o.arc x h :=
    Finset.mem_filter.trans (and_iff_right_of_imp fun hr => (hG x h (o.edge hr)).2.1)
  rw [rods, List.flatMap_assoc, count_blocks]
  calc
    _ ≤ ∑ h ∈ W, ((if o.arc x h then 1 else 0) + if h = x then P.card else 0) := by
      apply Finset.sum_le_sum
      intro h _
      have hI : incoming o W h ⊆ X := (Finset.filter_subset ..).trans hWX
      simpa only [hi] using rodsAt_load hP hI h x
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_ite_eq']
      by_cases hx : x ∈ W <;> simp [outgoing, hx]

/-- For a fixed center, charge a rod to its first edge. The selected edges are
an actual sublist of the edge partition, so their first endpoints do not repeat. -/
private theorem centers_le {ps : List (Rod V)} (hd : (ps.flatMap Rod.edgeList).Nodup)
    (hs : ∀ p ∈ ps, p.mid.length ≤ 1) (C : Finset V) (v : V) :
    (ps.filter fun p => decide (p.a ∈ C ∧ v ∈ p.mid)).length ≤ C.card := by
  let qs := ps.filter fun p => decide (p.a ∈ C ∧ v ∈ p.mid)
  have mem {p : Rod V} (hp : p ∈ qs) : p ∈ ps ∧ p.a ∈ C ∧ v ∈ p.mid := by
    simpa [qs] using hp
  have first {p : Rod V} (hp : p ∈ qs) : s(p.a,v) ∈ p.edgeList := by
    obtain ⟨hp', _, hv⟩ := mem hp
    have hl := hs p hp'
    cases hm : p.mid with
    | nil => simp [hm] at hv
    | cons h l =>
      have he : l = [] := by simpa [hm] using hl
      subst l
      obtain rfl : v = h := by simpa [hm] using hv
      simp [Rod.edgeList, Rod.word, hm, links]
  have sub : (qs.map (fun p => s(p.a,v))).Sublist (ps.flatMap Rod.edgeList) := by
    rw [List.map_eq_flatMap]
    exact (List.Sublist.flatMap_right qs (fun p hp => List.singleton_sublist.mpr (first hp))).trans
      (List.filter_sublist.flatMap Rod.edgeList)
  have hn : (qs.map Rod.a).Nodup := by
    apply List.Nodup.of_map (fun a => s(a,v))
    simpa only [List.map_map, Function.comp_def] using sub.nodup hd
  change qs.length ≤ C.card
  calc
    qs.length = (qs.map Rod.a).toFinset.card := by rw [List.toFinset_card_of_nodup hn, List.length_map]
    _ ≤ C.card := Finset.card_le_card fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact (mem hp).2.1

end ShortPaths

universe u

open ShortPaths in
/-- Uniformly for sparse edge sets, there is a partition into simple matchable short
rods with bounded terminal load and at most `C.card` first endpoints per center in `C`. -/
theorem shortStage : ShortStage.{u} := by
  filter_upwards [eventually_budget] with n budget
  intro V _ U W X F P _ hWX _ hG hP hq hm
  let o := orient hG
  let ps := rods W P o
  have valid (p : Rod V) (hp : p ∈ ps) : Valid W P p := rods_valid hG o hp
  have he := rods_partition hG hWX hP o
  refine ⟨ps, ⟨fun p hp => (valid p hp).simple, fun p hp => (valid p hp).supported,
    he, fun p hp => (valid p hp).short, fun p hp => (valid p hp).same, ?_, ?_⟩⟩
  · intro v
    exact (rods_load hG hWX hP o v).trans
      ((Nat.add_le_add_right (outgoing_le hG o v) P.card).trans (budget hm hq))
  · intro C _ v
    exact centers_le (he.symm.nodup F.nodup_toList) (fun p hp => (valid p hp).short) C v

end EG.Route
