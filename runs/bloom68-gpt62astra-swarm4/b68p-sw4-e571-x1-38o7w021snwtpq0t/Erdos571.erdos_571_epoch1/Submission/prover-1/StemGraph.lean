import Submission.ActivePaths

/-!
# Dense graphs of stems with rich rows

Orient the first edge of each clean `j`-path as `(w,a)`, where `a` is the
starting leaf and `w` is the next vertex. We retain the undirected edges whose
multiplicity in this orientation is at least `D^(j-1)/(2*C)`. All thresholds
and conclusions below are cross-multiplied inequalities of natural numbers.
The retained graph is chosen *before* the number of leaves in a desired
rectangle. Richness and the endpoint reservoirs refer to the **original** graph.

* `finite_stem_density` and `finite_stem_row` give the two finite estimates.
* `CleanSubseq.stemRef` packages them into a dense, index-preserving refinement;
  `CleanSubseq.stem_refinement` is its existential interface.
* `stem_rectangle` thins arbitrary prescribed eligible rows. For a fan in the
  retained graph use `CleanSubseq.stemRef_rectangle` or the neighbor-finset
  version `CleanSubseq.stemRef_rectangle_of_subset`.
-/

namespace Erdos571.SP

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {j D C B : ℕ}

/-- The first edge, stored as `(hub, starting leaf)` to index a row at a hub. -/
def Path.stem (p : Path G j) (hj : 0 < j) : V × V := (p.val ⟨1, by omega⟩, p.start)

theorem Path.stem_adj (p : Path G j) (hj : 0 < j) : G.Adj (p.stem hj).1 (p.stem hj).2 :=
  (p.property ⟨0, hj⟩).symm

open scoped Classical in
/-- Paths having this particular ordered stem. -/
noncomputable def stemPaths (P : Finset (Path G j)) (hj : 0 < j) (w a : V) : Finset (Path G j) :=
  P.filter fun p => p.stem hj = (w,a)

@[simp] theorem mem_stemPaths {P : Finset (Path G j)} {hj : 0 < j} {p : Path G j} {w a : V} :
    p ∈ stemPaths P hj w a ↔ p ∈ P ∧ p.stem hj = (w,a) := by
  classical exact mem_filter

/-- Multiplicity condition for an oriented stem at the original scale `D`. -/
def StrongStem (P : Finset (Path G j)) (hj : 0 < j) (D C : ℕ) (w a : V) : Prop :=
  D ^ (j-1) ≤ (2*C) * (stemPaths P hj w a).card

open scoped Classical in
/-- Strong ordered stems occurring in the family. -/
noncomputable def strongStems (P : Finset (Path G j)) (hj : 0 < j) (D C : ℕ) : Finset (V × V) :=
  (P.image (fun p => p.stem hj)).filter (fun e => StrongStem P hj D C e.1 e.2)

/-- Keep a host edge if it is strong in the orientation with its leaf on `b`.
The relation is symmetric, but the multiplicity being tested is oriented. -/
def stemGraph (P : Finset (Path G j)) (hj : 0 < j) (D C : ℕ) (col : V → Bool) (b : Bool) :
    SimpleGraph V where
  Adj w a := G.Adj w a ∧ ((col a = b ∧ StrongStem P hj D C w a) ∨
    (col w = b ∧ StrongStem P hj D C a w))
  symm := ⟨fun _ _ ⟨he, h⟩ => ⟨he.symm, h.symm⟩⟩
  loopless := ⟨fun _ he => G.irrefl he.1⟩

theorem stemGraph_le (P : Finset (Path G j)) (hj : 0 < j) (D C : ℕ) (col : V → Bool) (b : Bool) :
    stemGraph P hj D C col b ≤ G := fun _ _ h => h.1

/-- In the presence of a proper coloring, specifying the shore of `a` fixes
which of the two possible ordered multiplicities the edge certifies. -/
theorem stemGraph_adj_iff_of_shore {P : Finset (Path G j)} {hj : 0 < j} {col : V → Bool} {b : Bool}
    (hc : ∀ x y, G.Adj x y → col x ≠ col y) {w a : V} (ha : col a = b) :
    (stemGraph P hj D C col b).Adj w a ↔ G.Adj w a ∧ StrongStem P hj D C w a := by
  constructor
  · rintro ⟨he, ⟨_, hh⟩ | ⟨hw, _⟩⟩
    · exact ⟨he, hh⟩
    · exact (hc _ _ he (hw.trans ha.symm)).elim
  · rintro ⟨he, hh⟩; exact ⟨he, Or.inl ⟨ha, hh⟩⟩

open scoped Classical in
/-- Distinct rich endpoints in the length-`j-1` reservoir of the hub. -/
noncomputable def stemRow [Finite V] (G : SimpleGraph V) (j B : ℕ) (w a : V) : Finset V :=
  (pathEnds G (j-1) w).filter (Rich G j B a)

@[simp] theorem mem_stemRow [Finite V] {w a y : V} :
    y ∈ stemRow G j B w a ↔ y ∈ pathEnds G (j-1) w ∧ Rich G j B a y := by
  classical exact mem_filter

/-- Unfold a row using any decision procedure for richness. -/
theorem stemRow_eq_filter [Finite V] (G : SimpleGraph V) (j B : ℕ) (w a : V)
    [DecidablePred (Rich G j B a)] :
    stemRow G j B w a = (pathEnds G (j-1) w).filter (Rich G j B a) := filter_congr_decidable _ _ _

/-- Richness itself may equivalently be read with the ordered endpoints reversed.
This does not interchange the hub and the leaf. -/
theorem stemRow_eq_filter_symm [Finite V] (G : SimpleGraph V) (j B : ℕ) (w a : V)
    [DecidablePred (fun y => Rich G j B y a)] :
    stemRow G j B w a = (pathEnds G (j-1) w).filter (fun y => Rich G j B y a) := by
  ext y
  rw [mem_stemRow, mem_filter]
  exact and_congr_right (fun _ => ⟨Rich.symm, Rich.symm⟩)

/-- The loss from multiplicity pruning and then counting distinct endpoints. -/
def stemRowCost (A : ℕ → ℕ) (j C : ℕ) : ℕ := (2*C) * (M A 1 * M A (j-1))

theorem stemRowCost_pos (A : ℕ → ℕ) (j : ℕ) (hC : 0 < C) : 0 < stemRowCost A j C :=
  Nat.mul_pos (Nat.mul_pos (by decide) hC) (Nat.mul_pos (one_le_M ..) (one_le_M ..))

section Finite

variable [Fintype V]

/-- Pinning the two stem coordinates costs two free positions, hence a
multiplicity cap of `D^(j-1)`, with no lightness requirement. -/
theorem card_stemPaths_le [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ D) (P : Finset (Path G j))
    (hj : 0 < j) (w a : V) : (stemPaths P hj w a).card ≤ D^(j-1) := by
  classical
  let t : Fin (j+1) := ⟨1, by omega⟩
  have hne : (0 : Fin (j+1)) ≠ t := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h := card_pathFamily_le_of_agreeOn hΔ {0,t} ⟨0, mem_insert_self ..⟩ (stemPaths P hj w a) (by
    intro p hp q hq i hi
    have he := (mem_stemPaths.mp hp).2.trans (mem_stemPaths.mp hq).2.symm
    rcases mem_insert.mp hi with rfl | hi
    · exact congrArg Prod.snd he
    · obtain rfl := mem_singleton.mp hi
      exact congrArg Prod.fst he)
  simpa only [card_pair hne, show j+1-2 = j-1 by omega] using h

/-- With the stem fixed, the projection to the finish has fibers bounded just
in terms of the proper-window cutoffs. Its image lies in the rich row in `G`. -/
theorem stemPaths_card_le_row (A : ℕ → ℕ) (P : Finset (Path G j)) (hj : 2 ≤ j)
    (hc : ∀ p ∈ P, ¬ HasRichProperSubpath G A p) (hr : ∀ p ∈ P, Rich G j B p.start p.finish)
    (w a : V) : (stemPaths P (by omega) w a).card ≤ (M A 1 * M A (j-1)) * (stemRow G j B w a).card := by
  classical
  let t : Fin (j+1) := ⟨1, by omega⟩
  apply card_le_mul_card_image_of_maps_to (f := fun p : Path G j => p.finish)
  · intro p hp
    obtain ⟨hp, he⟩ := mem_stemPaths.mp hp
    have hw : p.val t = w := congrArg Prod.fst he
    have ha : p.start = a := congrArg Prod.snd he
    exact mem_stemRow.mpr ⟨mem_pathEnds.mpr ⟨p.drop t, (p.drop_start t).trans hw, p.drop_finish t⟩,
      ha ▸ hr p hp⟩
  · intro y _
    apply path_fiber_light A _ (fun p hp => hc p (mem_stemPaths.mp (mem_filter.mp hp).1).1)
      t (show 0 < 1 by decide) (show 1 < j from hj) w a y
    intro p hp
    obtain ⟨hp, hy⟩ := mem_filter.mp hp
    have he := (mem_stemPaths.mp hp).2
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he, hy⟩

/-- Per-edge distinct endpoint estimate. The leaf's color is an explicit
hypothesis: this is not a claim about an arbitrary orientation of the edge. -/
theorem finite_stem_row (A : ℕ → ℕ) (P : Finset (Path G j)) (hj : 2 ≤ j)
    (hc : ∀ p ∈ P, ¬ HasRichProperSubpath G A p) (hr : ∀ p ∈ P, Rich G j B p.start p.finish)
    {col : V → Bool} {b : Bool} (hcol : ∀ x y, G.Adj x y → col x ≠ col y) {w a : V}
    (he : (stemGraph P (by omega) D C col b).Adj w a) (ha : col a = b) :
    D^(j-1) ≤ stemRowCost A j C * (stemRow G j B w a).card := by
  have h := ((stemGraph_adj_iff_of_shore hcol ha).mp he).2
  exact h.trans ((Nat.mul_le_mul_left _ (stemPaths_card_le_row A P hj hc hr w a)).trans_eq
    (Nat.mul_assoc ..).symm)

open scoped Classical in
/-- Weak stems charge at most the whole `|V| D D^(j-1)` budget after scaling
by `2*C`. Hence the strong stems alone number at least `|V| D / (2*C)`. -/
theorem many_strongStems [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ D) (P : Finset (Path G j))
    (hj : 0 < j) (hm : Fintype.card V * D^j ≤ C*P.card) :
    Fintype.card V * D ≤ (2*C) * (strongStems P hj D C).card := by
  classical
  by_cases hD : D = 0
  · simp [hD]
  let f (p : Path G j) := p.stem hj
  let U := P.image f
  let m (e : V × V) := (stemPaths P hj e.1 e.2).card
  let T := D^(j-1)
  let high (e : V × V) := StrongStem P hj D C e.1 e.2
  let H := strongStems P hj D C
  let L := U.filter (fun e => ¬ high e)
  have hU : U.card ≤ Fintype.card V * D := calc
    _ ≤ (univ.filter (fun (w,a) => G.Adj w a)).card := card_le_card (by
      intro e he
      obtain ⟨p, _, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _, p.stem_adj hj⟩)
    _ = ∑ v, G.degree v := G.two_mul_card_edgeFinset.symm.trans G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _ : V, D := sum_le_sum (fun v _ => (G.degree_le_maxDegree v).trans hΔ)
    _ = _ := by simp
  have split : (∑ e ∈ H, m e) + ∑ e ∈ L, m e = P.card :=
    (sum_filter_add_sum_filter_not U high m).trans (card_eq_sum_card_image f P).symm
  have weak : (2*C)*(∑ e ∈ L, m e) ≤ Fintype.card V * D * T := calc
    _ = ∑ e ∈ L, (2*C)*m e := mul_sum ..
    _ ≤ L.card * T := sum_le_card_nsmul _ _ _ (fun e he =>
      (lt_of_not_ge ((mem_filter.mp he).2 : ¬ T ≤ (2*C)*m e)).le)
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans hU)
  have strong : (∑ e ∈ H, m e) ≤ H.card * T :=
    sum_le_card_nsmul _ _ _ (fun e _ => card_stemPaths_le hΔ P hj e.1 e.2)
  have hscale : Fintype.card V * D * T ≤ C*P.card := by
    rwa [mul_assoc, mul_comm D T, ← pow_succ, Nat.sub_one_add_one hj.ne']
  have hhalf : Fintype.card V * D * T ≤ (2*C) * (∑ e ∈ H, m e) := by
    have h : 2*(Fintype.card V * D * T) ≤ (2*C)*(∑ e ∈ H, m e) + (2*C)*(∑ e ∈ L, m e) := calc
      _ ≤ 2*(C*P.card) := Nat.mul_le_mul_left 2 hscale
      _ = _ := by rw [← split, ← Nat.mul_assoc 2 C, Nat.mul_add]
    omega
  apply Nat.le_of_mul_le_mul_right (c := T) _ (Nat.pow_pos (Nat.pos_of_ne_zero hD))
  exact hhalf.trans ((Nat.mul_le_mul_left _ strong).trans_eq (Nat.mul_assoc ..).symm)

open scoped Classical in
/-- Each retained undirected edge accounts for at most two oriented strong stems. -/
theorem card_strongStems_le_twice_edges (P : Finset (Path G j)) (hj : 0 < j) (D C : ℕ)
    {col : V → Bool} {b : Bool} (hs : ∀ p ∈ P, col p.start = b) :
    (strongStems P hj D C).card ≤ 2 * (stemGraph P hj D C col b).edgeFinset.card := by
  classical
  rw [(stemGraph P hj D C col b).two_mul_card_edgeFinset]
  apply card_le_card
  rintro ⟨w,a⟩ he
  obtain ⟨hi, hh⟩ := mem_filter.mp he
  obtain ⟨p, hp, he⟩ := mem_image.mp hi
  have ha : p.start = a := congrArg Prod.snd he
  have hadj := p.stem_adj hj
  rw [he] at hadj
  exact mem_filter.mpr ⟨mem_univ _, hadj, Or.inl ⟨ha ▸ hs p hp, hh⟩⟩

open scoped Classical in
/-- Finite edge density. No assumption of nonempty hosts, positive scale, or
properness is needed just to count edges. -/
theorem finite_stem_density [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ D) (P : Finset (Path G j))
    (hj : 0 < j) (hm : Fintype.card V * D^j ≤ C*P.card)
    {col : V → Bool} {b : Bool} (hs : ∀ p ∈ P, col p.start = b) :
    Fintype.card V * D ≤ (4*C) * (stemGraph P hj D C col b).edgeFinset.card := calc
  _ ≤ (2*C) * (strongStems P hj D C).card := many_strongStems hΔ P hj hm
  _ ≤ (2*C) * (2 * (stemGraph P hj D C col b).edgeFinset.card) :=
    Nat.mul_le_mul_left _ (card_strongStems_le_twice_edges P hj D C hs)
  _ = _ := by ring

end Finite

/- ## Common rows in a prescribed fan -/

/-- Minimum *row* size at column scale `N` suffices to thin a prescribed row
set `X`. Unlike a statement about the average over all possible fans, this
can be applied after the caller fixes `X`. There is no `0 < N` assumption. -/
theorem exists_commonRows_of_rowBounds {α β : Type*} (X : Finset α) (U : Finset β) (R : α → β → Prop)
    [DecidableRel R] {t C N : ℕ} (ht : 0 < t) (hC : 0 < C) (hsize : 2*C*t ≤ X.card) (hU : U.card ≤ N)
    (hrow : ∀ a ∈ X, N ≤ C * (U.filter (R a)).card) :
    ∃ T ⊆ X, T.card = t ∧ N ≤ (2*C)^t * (commonColumns T U R).card := by
  classical
  by_cases hz : N = 0
  · obtain ⟨T, hTX, hT⟩ := exists_subset_card_eq ((Nat.le_mul_of_pos_left t (Nat.mul_pos (by decide) hC)).trans hsize)
    exact ⟨T, hTX, hT, hz ▸ Nat.zero_le _⟩
  apply exists_commonRows_of_dense X U R ht hC hsize (Nat.pos_of_ne_zero hz) le_rfl hU
  have count : (eligiblePairs X U R).card = ∑ a ∈ X, (U.filter (R a)).card := by
    simp only [eligiblePairs_eq_filter, card_eq_sum_ones, sum_filter, sum_product]
  rw [count, mul_sum]
  exact X.card_nsmul_le_sum _ _ hrow

/-- Select `t` of the caller's leaves, and keep a single large reservoir of
endpoints reachable in `j-1` steps from the caller's hub. Only the individual
rich row estimates on these particular leaves are required. -/
theorem stem_rectangle [Fintype V] [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ D) (w : V) (X : Finset V)
    {t : ℕ} (ht : 0 < t) (hC : 0 < C) (hsize : 2*C*t ≤ X.card)
    (hrow : ∀ a ∈ X, D^(j-1) ≤ C * (stemRow G j B w a).card) :
    ∃ T ⊆ X, T.card = t ∧ ∃ Y ⊆ pathEnds G (j-1) w,
      D^(j-1) ≤ (2*C)^t * Y.card ∧ ∀ a ∈ T, ∀ y ∈ Y, Rich G j B a y := by
  classical
  obtain ⟨T, hTX, hT, hY⟩ := exists_commonRows_of_rowBounds X (pathEnds G (j-1) w) (Rich G j B)
    ht hC hsize (card_pathEnds_le_of_maxDegree hΔ _ _) hrow
  exact ⟨T, hTX, hT, _, fun _ hy => (mem_commonColumns.mp hy).1, hY,
    fun a ha _ hy => (mem_commonColumns.mp hy).2 a ha⟩

/-- Prescribed buffer `m`, allowing even `t=0`. In that case the nonempty
buffer gives a large reservoir using one eligible row, and the selected set of
leaves can then be empty. `m ≤ X.card` includes the usual `X.card = m` case. -/
theorem stem_rectangle_of_buffer [Fintype V] [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ D)
    (w : V) (X : Finset V) {t m : ℕ} (hC : 0 < C) (hsize : 2*C*max 1 t ≤ m) (hm : m ≤ X.card)
    (hrow : ∀ a ∈ X, D^(j-1) ≤ C * (stemRow G j B w a).card) :
    ∃ T ⊆ X, T.card = t ∧ ∃ Y ⊆ pathEnds G (j-1) w,
      D^(j-1) ≤ (2*C)^(max 1 t) * Y.card ∧ ∀ a ∈ T, ∀ y ∈ Y, Rich G j B a y := by
  obtain ⟨U, hUX, hU, Y, hY, hy, hr⟩ := stem_rectangle hΔ w X
    (Nat.zero_lt_one.trans_le (le_max_left 1 t)) hC (hsize.trans hm) hrow
  obtain ⟨T, hTU, ht⟩ := exists_subset_card_eq ((le_max_right 1 t).trans_eq hU.symm)
  exact ⟨T, hTU.trans hUX, ht, Y, hY, hy, fun a ha => hr a (hTU ha)⟩

/- ## A dense refinement at exactly the clean indices -/

namespace CleanSubseq

variable {S : HostSeq} {b : Bool}

/-- Restrict to the stem graph at each stage of the given path diagonal.
The retention rule has no later target, buffer size, or taboo as a parameter. -/
def stemStep (P : CleanSubseq S j) (b : Bool) (hj : 2 ≤ j) : S.Step where
  index := P.σ
  strict := P.strict
  G n := stemGraph (P.P n) (by omega) (S.D (P.σ n)) P.C (S.color (P.σ n)) b
  le _ := stemGraph_le ..

@[simp] theorem stemStep_index (P : CleanSubseq S j) (b : Bool) (hj : 2 ≤ j) :
    (P.stemStep b hj).index = P.σ := rfl

open scoped Classical in
/-- Pointwise density at the original degree scale, with an explicit fixed cost. -/
theorem stemStep_edges (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j)
    (n : ℕ) : S.n (P.σ n) * S.D (P.σ n) ≤ (4*P.C) * ((P.stemStep b hj).G n).edgeFinset.card := by
  classical
  have h := finite_stem_density (bounded_iff_maxDegree.mp hb (P.σ n)) (P.P n) (by omega)
    (by simpa only [Fintype.card_fin] using P.mass n) (hs n)
  -- Use the instance-independent cardinal on edge subtypes across the `Step` projection.
  rw [Fintype.card_fin, edgeFinset_card, ← Nat.card_eq_fintype_card] at h
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact h

theorem stemStep_pointwiseDense (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded)
    (hj : 2 ≤ j) : PointwiseDense (P.stemStep b hj).out :=
  ⟨4*P.C, Nat.mul_pos (by decide) P.C_pos, P.stemStep_edges hs hb hj⟩

/-- The dense stem refinement. Both `index = P.σ` and the identification of
its vertex labels with the old ones are definitional. -/
def stemRef (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j) : S.Ref :=
  ⟨P.stemStep b hj, (P.stemStep_pointwiseDense hs hb hj).dense⟩

@[simp] theorem stemRef_index (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j) :
    (P.stemRef hs hb hj).val.index = P.σ := rfl

open scoped Classical in
/-- The explicit edge count for the `Ref` interface (not just eventual density). -/
theorem stemRef_edges (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j)
    (n : ℕ) : S.n (P.σ n) * S.D (P.σ n) ≤ (4*P.C) * ((P.stemRef hs hb hj).val.G n).edgeFinset.card :=
  P.stemStep_edges hs hb hj n

theorem stemRef_pointwiseDense (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j) :
    PointwiseDense (P.stemRef hs hb hj).out := P.stemStep_pointwiseDense hs hb hj

/-- Amplitude `n` in the *previous* graph, at every stage, for every retained
edge with the specified orientation. Use `he.symm` if the edge is given as `(a,w)`. -/
theorem stemStep_row (P : CleanSubseq S j) (hj : 2 ≤ j) (n : ℕ) (w a : Fin (S.n (P.σ n)))
    (he : ((P.stemStep b hj).G n).Adj w a) (ha : S.color (P.σ n) a = b) :
    S.D (P.σ n)^(j-1) ≤ stemRowCost P.A j P.C * (stemRow (S.G (P.σ n)) j n w a).card :=
  finite_stem_row P.A (P.P n) hj (P.clean n) (P.rich n) (S.proper _) he ha

theorem stemRef_row (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j)
    (n : ℕ) (w a : Fin (S.n (P.σ n))) (he : ((P.stemRef hs hb hj).val.G n).Adj w a)
    (ha : S.color (P.σ n) a = b) :
    S.D (P.σ n)^(j-1) ≤ stemRowCost P.A j P.C * (stemRow (S.G (P.σ n)) j n w a).card :=
  P.stemStep_row hj n w a he ha

/-- In the retained graph fix *any* fan large enough for `t`. Its selected
leaves have one common, large set of rich endpoints in the previous graph.
For `X` with `X.card = M`, the only size requirement is `M ≥ 2*stemRowCost*t`. -/
theorem stemRef_rectangle (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j)
    (n : ℕ) (w : Fin (S.n (P.σ n))) (X : Finset (Fin (S.n (P.σ n)))) {t : ℕ} (ht : 0 < t)
    (hsize : 2 * stemRowCost P.A j P.C * t ≤ X.card)
    (hedges : ∀ a ∈ X, ((P.stemRef hs hb hj).val.G n).Adj w a)
    (hcolors : ∀ a ∈ X, S.color (P.σ n) a = b) :
    ∃ T ⊆ X, T.card = t ∧ ∃ Y ⊆ pathEnds (S.G (P.σ n)) (j-1) w,
      S.D (P.σ n)^(j-1) ≤ (2 * stemRowCost P.A j P.C)^t * Y.card ∧
      ∀ a ∈ T, ∀ y ∈ Y, Rich (S.G (P.σ n)) j n a y := by
  classical
  exact stem_rectangle (bounded_iff_maxDegree.mp hb (P.σ n)) w X ht (stemRowCost_pos _ _ P.C_pos)
    hsize (fun a ha => P.stemRef_row hs hb hj n w a (hedges a ha) (hcolors a ha))

open scoped Classical in
/-- A prescribed `m`-leaf buffer in the actual neighbor finset of `w`.
Only a lower bound on the number of leaves is needed, and `t` is arbitrary. -/
theorem stemRef_rectangle_of_subset (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded)
    (hj : 2 ≤ j) (n : ℕ) (w : Fin (S.n (P.σ n))) (X : Finset (Fin (S.n (P.σ n)))) {t m : ℕ}
    (hsize : 2 * stemRowCost P.A j P.C * max 1 t ≤ m) (hm : m ≤ X.card)
    (hX : X ⊆ ((P.stemRef hs hb hj).val.G n).neighborFinset w) (hcolors : ∀ a ∈ X, S.color (P.σ n) a = b) :
    ∃ T ⊆ X, T.card = t ∧ ∃ Y ⊆ pathEnds (S.G (P.σ n)) (j-1) w,
      S.D (P.σ n)^(j-1) ≤ (2 * stemRowCost P.A j P.C)^(max 1 t) * Y.card ∧
      ∀ a ∈ T, ∀ y ∈ Y, Rich (S.G (P.σ n)) j n a y := by
  classical
  apply stem_rectangle_of_buffer (bounded_iff_maxDegree.mp hb (P.σ n)) w X
    (stemRowCost_pos _ _ P.C_pos) hsize hm
  exact fun a ha => P.stemRef_row hs hb hj n w a
    ((((P.stemRef hs hb hj).val.G n).mem_neighborFinset w a).mp (hX ha)) (hcolors a ha)

open scoped Classical in
/-- Existential API, phrased only in terms of the interface to a general dense
refinement. The denominator is independent of the stage and of any later fan
parameters. One can use `stemRef` directly to keep the definitional index equality. -/
theorem stem_refinement (P : CleanSubseq S j) (hs : P.StartsOn b) (hb : S.Bounded) (hj : 2 ≤ j) :
    ∃ C : ℕ, 0 < C ∧ ∃ F : S.Ref, F.val.index = P.σ ∧ PointwiseDense F.out ∧
      ∀ n (w a : Fin (S.n (F.val.index n))), (F.val.G n).Adj w a → S.color (F.val.index n) a = b →
        S.D (F.val.index n)^(j-1) ≤ C * ((pathEnds (S.G (F.val.index n)) (j-1) w).filter
          (Rich (S.G (F.val.index n)) j n a)).card :=
  ⟨stemRowCost P.A j P.C, stemRowCost_pos _ _ P.C_pos, P.stemRef hs hb hj, rfl,
    P.stemRef_pointwiseDense hs hb hj, P.stemRef_row hs hb hj⟩

end CleanSubseq

end Erdos571.SP
