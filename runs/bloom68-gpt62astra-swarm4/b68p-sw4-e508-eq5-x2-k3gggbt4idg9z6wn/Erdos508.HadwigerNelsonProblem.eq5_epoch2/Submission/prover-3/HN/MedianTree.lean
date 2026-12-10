import Submission.HN.Basic

/-! # Pointwise medians of a weighted finite tree

We use ordinary graph distance. Across an edge the change of the objective is exactly
`total - 2 * mass of the forward branch`. Along a non-backtracking two-edge path the
objective is convex, strictly so when the middle vertex has positive mass.
-/

namespace HN

open SimpleGraph Finset

/-- Quantitative filling of a vertex cut. The two finite sets partition all labels except
`i`; edges incident on `i` are unrestricted. -/
def MedianCut (H : SimpleGraph Ink) (w : Ink → ℝ) (α β : ℝ) : Prop :=
  ∀ i (A B : Finset Ink), Disjoint A B → A ∪ B = univ.erase i →
    (∀ a ∈ A, ∀ b ∈ B, ¬H.Adj a b) →
    α ≤ ∑ a ∈ A, w a → α ≤ ∑ b ∈ B, w b → β ≤ w i

namespace Median

variable {V : Type*} {T G : SimpleGraph V} {a b d i j z : V}

private theorem path_length (hT : T.IsTree) {p : T.Walk z i} (hp : p.IsPath) :
    p.length = T.dist z i := by
  obtain ⟨q, hq, hd⟩ := hT.connected.exists_path_of_dist z i
  rwa [(hT.existsUnique_path z i).unique hp hq]

/-- In a tree an edge points toward `z` exactly when its other end lies on the unique path. -/
private theorem toward_iff_mem (hT : T.IsTree) (hij : T.Adj i j)
    {p : T.Walk z i} (hp : p.IsPath) : T.dist z j < T.dist z i ↔ j ∈ p.support := by
  obtain ⟨q, hq, hdq⟩ := hT.connected.exists_path_of_dist z j
  have hdp := path_length hT hp
  constructor
  · intro h
    by_contra hn
    have hi := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hij.symm hn
    have eq := congrArg Walk.length (hT.isAcyclic.path_concat hp hq hij hi)
    rw [Walk.length_concat] at eq
    omega
  · intro hj
    have eq := congrArg Walk.length (hT.isAcyclic.path_concat hq hp hij.symm hj)
    rw [Walk.length_concat] at eq
    omega

private theorem reachable_without_edge (hT : T.IsTree) (hij : T.Adj i j)
    (hz : T.dist z j < T.dist z i) : (T.deleteEdges {s(i,j)}).Reachable z j := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath z j
  refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p, fun he ↦ ?_⟩
  exact hz.not_gt <| (toward_iff_mem hT hij.symm hp).mpr (p.fst_mem_support_of_mem_edges he)

/-- There is no crossing edge away from `i` between the forward branch and its complement. -/
private theorem no_cross (hT : T.IsTree) (hij : T.Adj i j) (ha : T.dist a j < T.dist a i)
    (hb : ¬T.dist b j < T.dist b i) (hai : a ≠ i) (hbi : b ≠ i) : ¬T.Adj a b := by
  intro hab
  have hb' : T.dist b i < T.dist b j := lt_of_le_of_ne (le_of_not_gt hb) (hT.dist_ne_of_adj b hij)
  have hra := reachable_without_edge hT hij ha
  have hrb := reachable_without_edge hT hij.symm hb'
  rw [Sym2.eq_swap (a := j) (b := i)] at hrb
  have hab' : (T.deleteEdges {s(i,j)}).Adj a b := by
    refine deleteEdges_adj.mpr ⟨hab, ?_⟩
    simp [hai, hbi]
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hij)
    (hrb.symm.trans (hab'.symm.reachable.trans hra))

/-- Unique paths in the smaller graph are still shortest paths in a containing tree. -/
theorem dist_eq_of_reachable (hT : T.IsTree) (hGT : G ≤ T) (hz : G.Reachable z i) :
    G.dist z i = T.dist z i := by
  obtain ⟨p, hp, hd⟩ := hz.exists_path_of_dist
  simpa [Walk.length_mapLe, hd] using path_length hT (hp.mapLe hGT)

private theorem convex_dist (hT : T.IsTree) (hab : T.Adj a b) (hbd : T.Adj b d)
    (hne : a ≠ d) (z : V) : T.dist z b + T.dist z b ≤ T.dist z a + T.dist z d := by
  have h1 := hT.dist_eq_dist_add_one_of_adj z hab
  have h2 := hT.dist_eq_dist_add_one_of_adj z hbd
  suffices ¬(T.dist z a < T.dist z b ∧ T.dist z d < T.dist z b) by omega
  rintro ⟨ha, hd⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath z b
  have ea := hT.isAcyclic.eq_penultimate_of_adj_end hp hab.symm ((toward_iff_mem hT hab.symm hp).mp ha)
  have ed := hT.isAcyclic.eq_penultimate_of_adj_end hp hbd ((toward_iff_mem hT hbd hp).mp hd)
  exact hne (ea.trans ed.symm)

variable [Fintype V]

/-- Sum of weighted distances to the given vertex. Outside the active component the junk
value of graph distance does not affect comparisons between active labels. -/
noncomputable def cost (T : SimpleGraph V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ z, w z * (T.dist z i : ℝ)

/-- Minimization over the whole vertex set of a spanning tree. -/
def Minimizes (T : SimpleGraph V) (w : V → ℝ) (i : V) : Prop :=
  ∀ j, cost T w i ≤ cost T w j

theorem exists_minimizes [Nonempty V] (T : SimpleGraph V) (w : V → ℝ) : ∃ i, Minimizes T w i := by
  obtain ⟨i, -, hi⟩ := univ.exists_min_image (cost T w) univ_nonempty
  exact ⟨i, fun j ↦ hi j (mem_univ _)⟩

/-- Finite set of vertices on the `j` side of the edge from `i` to `j`. -/
private noncomputable def branch (T : SimpleGraph V) (i j : V) : Finset V :=
  univ.filter fun z ↦ T.dist z j < T.dist z i

private theorem mem_branch : z ∈ branch T i j ↔ T.dist z j < T.dist z i := by simp [branch]

private theorem cost_change (hT : T.IsTree) (hij : T.Adj i j) (w : V → ℝ) :
    cost T w j - cost T w i = (∑ z, w z) - 2 * ∑ z ∈ branch T i j, w z := by
  classical
  calc
    _ = ∑ z, (w z - 2 * (if T.dist z j < T.dist z i then w z else 0)) := by
      rw [cost, cost, ← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      rcases hT.dist_eq_dist_add_one_of_adj z hij with h | h
      · rw [if_pos (by omega), h, Nat.cast_add, Nat.cast_one]; ring
      · rw [if_neg (by omega), h, Nat.cast_add, Nat.cast_one]; ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, branch, sum_filter]

private theorem branch_le_half (hT : T.IsTree) (hij : T.Adj i j) {w : V → ℝ}
    (hs : ∑ z, w z = 1) (hi : Minimizes T w i) : ∑ z ∈ branch T i j, w z ≤ 1 / 2 := by
  linarith [cost_change hT hij w, hi j]

/-- Every tree median has uniformly positive mass, by testing the branch toward one
heavy label. This works for every spanning tree containing the cut graph. -/
theorem mass_at_minimizer {T H : SimpleGraph Ink} (hT : T.IsTree) (hHT : H ≤ T)
    {w : Ink → ℝ} (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) {α β : ℝ} (hα : α ≤ 1 / 5)
    (hc : MedianCut H w α β) {i : Ink} (hi : Minimizes T w i) : min β α ≤ w i := by
  classical
  by_cases hwi : α ≤ w i
  · exact (min_le_right ..).trans hwi
  have havg : (∑ _ : Ink, (1 / 5 : ℝ)) ≤ ∑ z, w z := by rw [hs]; norm_num [Ink]
  obtain ⟨z, -, hz⟩ := exists_le_of_sum_le univ_nonempty havg
  have hzi : z ≠ i := by rintro rfl; exact hwi (hα.trans hz)
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath z i
  let j := p.penultimate
  have hij : T.Adj i j := (p.adj_penultimate (Walk.not_nil_of_ne hzi)).symm
  let A := branch T i j
  let E := (univ : Finset Ink).erase i
  let B := E \ A
  have hAs : A ⊆ E := by
    intro a ha
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    simpa using mem_branch.mp ha
  have hAz : z ∈ A := mem_branch.mpr <| (toward_iff_mem hT hij hp).mpr (p.getVert_mem_support _)
  have hA : α ≤ ∑ a ∈ A, w a := (hα.trans hz).trans (single_le_sum (fun t _ ↦ hw t) hAz)
  have hB : α ≤ ∑ b ∈ B, w b := by
    have hadd : (∑ b ∈ B, w b) + ∑ a ∈ A, w a = ∑ t ∈ E, w t := sum_sdiff hAs
    have hE := univ.sum_erase_add w (mem_univ i)
    have hhalf := branch_le_half hT hij hs hi
    change ∑ a ∈ A, w a ≤ 1/2 at hhalf
    change (∑ t ∈ E, w t) + w i = _ at hE
    linarith
  apply (min_le_left β α).trans
  apply hc i A B (disjoint_sdiff) (union_sdiff_of_subset hAs) _ hA hB
  intro a ha b hb hab
  have hbE := (mem_sdiff.mp hb).1
  exact no_cross hT hij (mem_branch.mp ha) (fun h ↦ (mem_sdiff.mp hb).2 (mem_branch.mpr h))
    (mem_erase.mp (hAs ha)).1 (mem_erase.mp hbE).1 (hHT hab)

omit [Fintype V] in
private theorem weighted_convex (hT : T.IsTree) (hab : T.Adj a b) (hbd : T.Adj b d)
    (hne : a ≠ d) {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) (z : V) :
    w z * (T.dist z b : ℝ) + w z * (T.dist z b : ℝ) ≤
      w z * (T.dist z a : ℝ) + w z * (T.dist z d : ℝ) := by
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw z)
  exact_mod_cast convex_dist hT hab hbd hne z

private theorem convex_cost (hT : T.IsTree) {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hab : T.Adj a b) (hbd : T.Adj b d) (hne : a ≠ d) :
    cost T w b + cost T w b ≤ cost T w a + cost T w d := by
  simpa only [cost, sum_add_distrib] using
    sum_le_sum (s := univ) (fun z _ ↦ weighted_convex hT hab hbd hne hw z)

private theorem strict_convex_cost (hT : T.IsTree) {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hab : T.Adj a b) (hbd : T.Adj b d) (hne : a ≠ d) (hpos : 0 < w b) :
    cost T w b + cost T w b < cost T w a + cost T w d := by
  unfold cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_lt_sum (fun z _ ↦ weighted_convex hT hab hbd hne hw z) ⟨b, mem_univ _, ?_⟩
  simp [dist_eq_one_iff_adj.mpr hab.symm, dist_eq_one_iff_adj.mpr hbd, hpos]

omit [Fintype V] in
/-- Once a convex function starts increasing (weakly), it cannot drop further along a path. -/
private theorem increasing_on_path {F : V → ℝ}
    (hF : ∀ {a b d}, T.Adj a b → T.Adj b d → a ≠ d → F b + F b ≤ F a + F d)
    {b c : V} (p : T.Walk b c) : ∀ {a} (hab : T.Adj a b),
      (p.cons hab).IsPath → F a ≤ F b → F b ≤ F c := by
  induction p with
  | nil => intro _ _ _ _; rfl
  | @cons b d c hbd q ih =>
    intro a hab hp hle
    obtain ⟨hp', havoid⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have had : a ≠ d := by rintro rfl; exact havoid (by simp)
    have hle' : F b ≤ F d := by linarith [hF hab hbd had]
    exact hle'.trans (ih hbd hp' hle')

/-- Positive minimizers cannot be separated by two or more edges if every minimizer is
positive. In fact an interior vertex of a path between minimizers would also minimize, but
the objective is strictly convex there. -/
private theorem adj_of_minimizes (hT : T.IsTree) {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hpos : ∀ i, Minimizes T w i → 0 < w i) {a c : V} (hne : a ≠ c)
    (ha : Minimizes T w a) (hc : Minimizes T w c) : T.Adj a c := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a c
  cases p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab p =>
    cases p with
    | nil => exact hab
    | @cons b d c hbd q =>
      obtain ⟨hp', havoid⟩ := (Walk.cons_isPath_iff _ _).mp hp
      have had : a ≠ d := by rintro rfl; exact havoid (by simp)
      have hb0 := increasing_on_path (convex_cost hT hw) _ hab hp (ha b)
      have hb : Minimizes T w b := fun t ↦ hb0.trans (hc t)
      have hd0 := increasing_on_path (convex_cost hT hw) q hbd hp' (hb d)
      have hstrict := strict_convex_cost hT hw hab hbd had (hpos b hb)
      exfalso
      linarith [ha b, hc b]

/-- The order bound for a weighted median cover. -/
theorem no_three_minimizes (hT : T.IsTree) {w : V → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hpos : ∀ i, Minimizes T w i → 0 < w i) {a b d : V} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (ha : Minimizes T w a) (hb : Minimizes T w b) (hd : Minimizes T w d) :
    False := by
  have eab := adj_of_minimizes hT hw hpos hab ha hb
  have ebd := adj_of_minimizes hT hw hpos hbd hb hd
  linarith [strict_convex_cost hT hw eab ebd had (hpos b hb), ha b, hd b]

/-- Intrinsic median: minimization just among active vertices, in their own graph. -/
def ActiveMedian (G : SimpleGraph V) (w : V → ℝ) (i : V) : Prop :=
  0 < w i ∧ ∀ j, 0 < w j → cost G w i ≤ cost G w j

private theorem cost_eq_on_active (hT : T.IsTree) (hGT : G ≤ T) {w : V → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hr : ∀ z i, 0 < w z → 0 < w i → G.Reachable z i) (hi : 0 < w i) :
    cost G w i = cost T w i := by
  apply sum_congr rfl
  intro z _
  rcases (hw z).eq_or_lt with hz | hz
  · simp [← hz]
  · rw [dist_eq_of_reachable hT hGT (hr z i hz hi)]

/-- Independence of the extension tree. On active vertices its objective agrees with the
intrinsic one. Inactive vertices cannot add any new minimizers. -/
theorem activeMedian_iff (hT : T.IsTree) (hGT : G ≤ T) {w : V → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hr : ∀ z i, 0 < w z → 0 < w i → G.Reachable z i)
    (hpos : ∀ i, Minimizes T w i → 0 < w i) (i : V) :
    ActiveMedian G w i ↔ Minimizes T w i := by
  have : Nonempty V := ⟨i⟩
  constructor
  · rintro ⟨hi, hm⟩
    obtain ⟨k, hk⟩ := exists_minimizes T w
    have hpk := hpos k hk
    have hle := hm k hpk
    rw [cost_eq_on_active hT hGT hw hr hi, cost_eq_on_active hT hGT hw hr hpk] at hle
    exact fun j ↦ hle.trans (hk j)
  · intro hm
    have hi := hpos i hm
    refine ⟨hi, fun j hj ↦ ?_⟩
    rw [cost_eq_on_active hT hGT hw hr hi, cost_eq_on_active hT hGT hw hr hj]
    exact hm j

end Median
end HN
