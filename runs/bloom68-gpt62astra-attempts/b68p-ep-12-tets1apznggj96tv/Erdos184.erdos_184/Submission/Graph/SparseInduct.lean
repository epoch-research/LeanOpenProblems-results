import Submission.Graph.Basic
import Submission.Graph.Separator

/-!
# The sparse branch of the cycle-partition induction

Strip long simple cycles, divide the residual graph using a small vertex
separator, and charge both the cycles and the duplicated separator vertices
to the change in the order budget. Vertices not incident to any edge need not
be deleted. All partitions here are partitions of the original unordered edges.
-/

namespace CyclePartition

/-- Compose two exact partitions on disjoint supports. -/
theorem sparse_splits_append {A B : Edges} {ps qs : List Edges} (hd : Disjoint A B)
    (hp : Splits A ps) (hq : Splits B qs) : Splits (A ∪ B) (ps ++ qs) := by
  refine ⟨List.pairwise_append.mpr ⟨hp.1, hq.1, ?_⟩, ?_⟩
  · intro p hpm q hqm
    exact Finset.disjoint_left.mpr fun {e} he hf =>
      Finset.disjoint_left.mp hd ((hp.2 e).2 ⟨p, hpm, he⟩) ((hq.2 e).2 ⟨q, hqm, hf⟩)
  · intro e
    simp only [Finset.mem_union, hp.2 e, hq.2 e, List.mem_append]
    constructor
    · rintro (⟨p, hm, he⟩ | ⟨p, hm, he⟩)
      · exact ⟨p, Or.inl hm, he⟩
      · exact ⟨p, Or.inr hm, he⟩
    · rintro ⟨p, hm | hm, he⟩
      · exact Or.inl ⟨p, hm, he⟩
      · exact Or.inr ⟨p, hm, he⟩

/-- Piece budgets add when disjoint edge sets are reunited. -/
theorem sparse_bound_union {A B : Edges} {j k : ℕ} (hd : Disjoint A B)
    (hp : Bound A j) (hq : Bound B k) : Bound (A ∪ B) (j + k) := by
  obtain ⟨ps, hs, hl, hj⟩ := hp
  obtain ⟨qs, ht, hm, hk⟩ := hq
  refine ⟨ps ++ qs, sparse_splits_append hd hs ht, fun p h => (List.mem_append.mp h).elim
    (hl p) (hm p), ?_⟩
  simpa only [List.length_append] using Nat.add_le_add hj hk

theorem sparse_bound_mono {E : Edges} {j k : ℕ} (h : Bound E j) (hk : j ≤ k) : Bound E k := by
  obtain ⟨ps, hs, hl, hj⟩ := h
  exact ⟨ps, hs, hl, hj.trans hk⟩

private theorem sparse_splits_one (A : Edges) : Splits A [A] := by simp [Splits]

private theorem sparse_bound_empty : Bound ∅ 0 := ⟨[], by simp [Splits], by simp, by simp⟩

/-- Trivial budget for small orders. -/
theorem sparse_bound_edges (E : Edges) : Bound E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => exact sparse_bound_empty
  | @insert e E h ih =>
    have he : Bound {e} 1 := ⟨[{e}], sparse_splits_one _, by simp [Legal], by simp⟩
    simpa [h, Nat.add_comm] using sparse_bound_union (Finset.disjoint_singleton_left.mpr h) he ih

/-- Substitute a list of partitions in a partition, with the sum of their budgets. -/
theorem sparse_bound_of_splits {E : Edges} {fs : List Edges} {ks : List ℕ}
    (hs : Splits E fs) (hk : List.Forall₂ Bound fs ks) : Bound E ks.sum := by
  induction hk generalizing E with
  | nil =>
    have h : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by simpa using (hs.2 e).mp he
    subst E; exact sparse_bound_empty
  | @cons p k fs ks hb _ ih =>
    have hp : p ⊆ E := fun e he => (hs.2 e).2 ⟨p, by simp, he⟩
    obtain ⟨hd, hds⟩ := List.pairwise_cons.mp hs.1
    have ht : Splits (E \ p) fs := by
      refine ⟨hds, fun e => ?_⟩
      rw [Finset.mem_sdiff, hs.2 e, List.exists_mem_cons_iff]
      constructor
      · exact fun h => h.1.resolve_left h.2
      · rintro ⟨q, hq, he⟩
        exact ⟨Or.inr ⟨q, hq, he⟩, fun he' => Finset.disjoint_left.mp (hd q hq) he' he⟩
    simpa only [Finset.union_sdiff_of_subset hp, List.sum_cons] using
      sparse_bound_union Finset.disjoint_sdiff hb (ih ht)

private theorem sparse_links_length (a : ℕ) (l : List ℕ) : (links (a :: l)).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [ih]

private theorem sparse_link_endpoint {p : List ℕ} {e : Sym2 ℕ} (he : e ∈ links p)
    {x : ℕ} (hx : x ∈ e) : x ∈ p := by
  induction p with
  | nil => simp at he
  | cons a l ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      rcases List.mem_cons.mp he with rfl | ht
      · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih ht)

private theorem sparse_links_nodup {p : List ℕ} (hn : p.Nodup) : (links p).Nodup := by
  induction p with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      obtain ⟨hf, ht⟩ := List.nodup_cons.mp hn
      exact List.nodup_cons.mpr ⟨fun he => hf (sparse_link_endpoint he (Sym2.mem_mk_left ..)), ih ht⟩

/-- Length really counts *distinct undirected edges* of a simple cycle. The
lower length cutoff is essential (going out and back would not satisfy this). -/
theorem sparse_card_cycleEdges {a : ℕ} {l : List ℕ} (hn : (a :: l).Nodup) (h₂ : 2 ≤ l.length) :
    (cycleEdges a l).card = (a :: l).length := by
  cases l with
  | nil => simp at h₂
  | cons b l =>
    cases l with
    | nil => simp at h₂
    | cons c r =>
      have ht := (List.perm_append_singleton a (b :: c :: r)).nodup_iff.mpr hn
      have hcl : (links ((a :: b :: c :: r) ++ [a])).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, sparse_links_nodup ht⟩
        intro he
        rcases List.mem_cons.mp he with he | he
        · have ha : a ∈ s(b,c) := he ▸ Sym2.mem_mk_left a b
          apply (List.nodup_cons.mp hn).1
          rcases Sym2.mem_iff.mp ha with h | h <;> simp [h]
        · exact (List.nodup_cons.mp ht).1 (sparse_link_endpoint he (Sym2.mem_mk_right ..))
      rw [cycleEdges, pathEdges, List.toFinset_card_of_nodup hcl]
      simp only [List.cons_append, sparse_links_length, List.length_cons, List.length_append,
        List.length_nil]

/-- An exact partition of the removed edges into long cycles, together with a
residual of bounded circumference. The charge only uses the *removed* edges. -/
theorem sparse_strip_cycles (E : Edges) (t : ℕ) :
    ∃ R ⊆ E, NoLongCycle R t ∧ ∃ ps, Splits (E \ R) ps ∧
      (∀ p ∈ ps, ∃ a l, (a :: l).Nodup ∧ 2 ≤ l.length ∧ t < (a :: l).length ∧ p = cycleEdges a l) ∧
      ps.length * (t + 1) + R.card ≤ E.card := by
  classical
  by_cases h : NoLongCycle E t
  · exact ⟨E, Finset.Subset.rfl, h, [], by simp [Splits], by simp, by simp⟩
  obtain ⟨a, l, hn, h₂, hlen, hp⟩ := not_not.mp h
  let p := cycleEdges a l
  have hcost : t + 1 ≤ p.card := (Nat.succ_le_of_lt hlen).trans_eq (sparse_card_cycleEdges hn h₂).symm
  have hcard := Finset.card_sdiff_add_card_eq_card hp
  obtain ⟨R, hR, hshort, ps, hs, hlong, hc⟩ := sparse_strip_cycles (E \ p) t
  have hd : Disjoint p ((E \ p) \ R) := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hu : p ∪ ((E \ p) \ R) = E \ R := by
    ext e
    have h₁ : e ∈ R → e ∈ E ∧ e ∉ p := fun he => Finset.mem_sdiff.mp (hR he)
    have h₂' : e ∈ p → e ∈ E := fun he => hp he
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  refine ⟨R, hR.trans Finset.sdiff_subset, hshort, p :: ps, ?_,
    List.forall_mem_cons.mpr ⟨⟨a, l, hn, h₂, hlen, rfl⟩, hlong⟩, ?_⟩
  · simpa only [hu, List.singleton_append] using sparse_splits_append hd (sparse_splits_one p) hs
  · change (E \ p).card + p.card = E.card at hcard
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
termination_by E.card
decreasing_by
  change (E \ p).card < E.card
  change (E \ p).card + p.card = E.card at hcard
  omega

/-- Convenient `Bound` interface of `sparse_strip_cycles`. -/
theorem sparse_strip_bound (E : Edges) (t : ℕ) :
    ∃ R ⊆ E, NoLongCycle R t ∧ Bound (E \ R) (E.card / (t + 1)) := by
  obtain ⟨R, hR, ht, ps, hs, hl, hc⟩ := sparse_strip_cycles E t
  refine ⟨R, hR, ht, ps, hs, ?_, (Nat.le_div_iff_mul_le (by omega)).2 (by omega)⟩
  intro p hp
  obtain ⟨a, l, hn, h₂, _, he⟩ := hl p hp
  exact Or.inr ⟨a, l, hn, h₂, he⟩

/-- The separator hypothesis used by the recurrence. It is only asked for
when the scale `b` is in range and the logarithm is at least one. -/
def SparseSeparatorInput (K : ℝ) : Prop := ∀ (S : Vertices) (E : Edges) {t b : ℕ},
  On S E → NoLongCycle E t → 0 < b → b ≤ S.card → 1 ≤ Real.log S.card →
  ∃ (Z : Vertices) (gs : List Vertices), Z ⊆ S ∧ Separator.SeparatedGroups (S \ Z) E gs ∧
    (∀ P ∈ gs, P.card ≤ 2 * b) ∧ (gs.length : ℝ) ≤ K * S.card / b ∧
    (Z.card : ℝ) ≤ K * (t + 1 : ℕ) * S.card * Real.log S.card / b

/-- The available DFS separator is stronger than the abstract input. -/
theorem sparse_separator_input : SparseSeparatorInput 2 := by
  intro S E t b _ ht hb hbn hlog
  obtain ⟨Z, gs, hZ, hz, hs, hm, hg⟩ := small_separator S E ht hb
  refine ⟨Z, gs, hZ, hs, hm, ?_, ?_⟩
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn' : (b : ℝ) ≤ S.card := by exact_mod_cast hbn
  · calc (gs.length : ℝ) ≤ (S.card / b : ℕ) + (1 : ℝ) := by exact_mod_cast hg
         _ ≤ S.card / (b : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
         _ ≤ 2 * S.card / (b : ℝ) := by field_simp; linarith
  · calc (Z.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (S.card / b : ℕ) := by exact_mod_cast hz
         _ ≤ ((t + 1 : ℕ) : ℝ) * (S.card / (b : ℝ)) := by gcongr; exact Nat.cast_div_le
         _ ≤ ((t + 1 : ℕ) : ℝ) * (S.card / (b : ℝ)) * (2 * Real.log S.card) :=
           le_mul_of_one_le_right (by positivity) (by linarith)
         _ = _ := by ring

/-- Glue the separator to every group. With no groups we need just one bag
(the separator itself); this also handles edgeless graphs and order zero. -/
def sparseBags (Z : Vertices) (gs : List Vertices) : List Vertices :=
  if gs = [] then [Z] else gs.map (· ∪ Z)

/-- An exact list of subgraphs, retaining the vertex supports for induction. -/
structure SparseChildren (S : Vertices) (E : Edges) (bags : List Vertices) (fs : List Edges) : Prop where
  splits : Splits E fs
  onParts : List.Forall₂ On bags fs
  sub : ∀ P ∈ bags, P ⊆ S
  cover : ∀ x ∈ S, ∃ P ∈ bags, x ∈ P

private theorem sparse_mem_bags {Z P : Vertices} {gs : List Vertices} (hp : P ∈ gs) :
    P ∪ Z ∈ sparseBags Z gs := by
  simp only [sparseBags, if_neg (List.ne_nil_of_mem hp), List.mem_map]
  exact ⟨P, hp, rfl⟩

private theorem sparse_cases_bags {Z P : Vertices} {gs : List Vertices} (hp : P ∈ sparseBags Z gs) :
    P = Z ∨ ∃ Q ∈ gs, P = Q ∪ Z := by
  by_cases h : gs = []
  · left; simpa only [sparseBags, if_pos h, List.mem_singleton] using hp
  · right; rw [sparseBags, if_neg h, List.mem_map] at hp
    obtain ⟨Q, hQ, rfl⟩ := hp; exact ⟨Q, hQ, rfl⟩

private theorem sparse_sum_disjoint {T : Vertices} {gs : List Vertices}
    (hd : gs.Pairwise Disjoint) (hu : ∀ P ∈ gs, P ⊆ T) : (gs.map Finset.card).sum ≤ T.card := by
  induction gs generalizing T with
  | nil => simp
  | cons P gs ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨hps, hts⟩ := List.forall_mem_cons.mp hu
    have h := ih (T := T \ P) ht fun Q hQ x hx => Finset.mem_sdiff.mpr
      ⟨hts Q hQ hx, fun hx' => Finset.disjoint_left.mp (hp Q hQ) hx' hx⟩
    have hc := Finset.card_sdiff_add_card_eq_card hps
    simp only [List.map_cons, List.sum_cons]; omega

private theorem sparse_sum_glued (Z : Vertices) (gs : List Vertices) :
    ((gs.map (· ∪ Z)).map Finset.card).sum ≤ (gs.map Finset.card).sum + gs.length * Z.card := by
  induction gs with
  | nil => simp
  | cons P gs ih =>
    have h := Finset.card_union_le P Z
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- The edges inside `Z` go to the **first** bag; every other incident edge
goes to a bag containing both ends. `Splits` guarantees no edge is duplicated.
The raw excess bound is the number of groups times the separator order. -/
theorem sparse_children_of_separator {S Z : Vertices} {E : Edges} {gs : List Vertices} {b : ℕ}
    (he : On S E) (hZ : Z ⊆ S) (hs : Separator.SeparatedGroups (S \ Z) E gs)
    (hm : ∀ P ∈ gs, P.card ≤ 2 * b) :
    ∃ fs, SparseChildren S E (sparseBags Z gs) fs ∧
      (∀ P ∈ sparseBags Z gs, P.card ≤ 2 * b + Z.card) ∧
      ((sparseBags Z gs).map Finset.card).sum ≤ S.card + gs.length * Z.card := by
  have sub (P : Vertices) (hp : P ∈ gs) : P ⊆ S \ Z := fun x hx => (hs.cover x).2 ⟨P, hp, hx⟩
  have someBag : ∃ Q ∈ sparseBags Z gs, Z ⊆ Q := by
    cases gs with
    | nil => exact ⟨Z, by simp [sparseBags], Finset.Subset.rfl⟩
    | cons P qs => exact ⟨P ∪ Z, sparse_mem_bags List.mem_cons_self, Finset.subset_union_right⟩
  have vertex (x : ℕ) (hx : x ∈ S) : ∃ Q ∈ sparseBags Z gs, x ∈ Q ∧ Z ⊆ Q := by
    by_cases hz : x ∈ Z
    · obtain ⟨Q, hQ, h'⟩ := someBag; exact ⟨Q, hQ, h' hz, h'⟩
    · obtain ⟨P, hP, hxP⟩ := (hs.cover x).1 (Finset.mem_sdiff.mpr ⟨hx, hz⟩)
      exact ⟨P ∪ Z, sparse_mem_bags hP, Finset.mem_union_left _ hxP, Finset.subset_union_right⟩
  have edge {x y : ℕ} (hxy : s(x,y) ∈ E) : ∃ Q ∈ sparseBags Z gs, x ∈ Q ∧ y ∈ Q := by
    obtain ⟨_, hx, hy⟩ := he hxy
    by_cases xz : x ∈ Z
    · obtain ⟨Q, hQ, hyQ, hzQ⟩ := vertex y hy; exact ⟨Q, hQ, hzQ xz, hyQ⟩
    by_cases yz : y ∈ Z
    · obtain ⟨Q, hQ, hxQ, hzQ⟩ := vertex x hx; exact ⟨Q, hQ, hxQ, hzQ yz⟩
    obtain ⟨P, hP, hxP⟩ := (hs.cover x).1 (Finset.mem_sdiff.mpr ⟨hx, xz⟩)
    obtain ⟨Q, hQ, hyQ⟩ := (hs.cover y).1 (Finset.mem_sdiff.mpr ⟨hy, yz⟩)
    obtain rfl : P = Q := by_contra fun h => hs.no_cross hP hQ h hxP hyQ hxy
    exact ⟨P ∪ Z, sparse_mem_bags hP, Finset.mem_union_left _ hxP, Finset.mem_union_left _ hyQ⟩
  obtain ⟨fs, hf, hon⟩ := Separator.split_local_edges _ E (fun {_ _} h => (he h).1) (fun {_ _} h => edge h)
  refine ⟨fs, ⟨hf, hon, ?_, ?_⟩, ?_, ?_⟩
  · intro P hp
    rcases sparse_cases_bags hp with rfl | ⟨Q, hQ, rfl⟩
    · exact hZ
    · exact Finset.union_subset ((sub Q hQ).trans Finset.sdiff_subset) hZ
  · intro x hx
    obtain ⟨Q, hQ, hxQ, _⟩ := vertex x hx; exact ⟨Q, hQ, hxQ⟩
  · intro P hp
    rcases sparse_cases_bags hp with rfl | ⟨Q, hQ, rfl⟩
    · omega
    · exact (Finset.card_union_le ..).trans (Nat.add_le_add_right (hm Q hQ) _)
  · by_cases h : gs = []
    · simpa [sparseBags, h] using Finset.card_le_card hZ
    · rw [sparseBags, if_neg h]
      have hpart := sparse_sum_disjoint hs.disjoint sub
      have hS := Finset.card_le_card (Finset.sdiff_subset (s := S) (t := Z))
      exact (sparse_sum_glued Z gs).trans (Nat.add_le_add_right (hpart.trans hS) _)

/-- Division from just the abstract separator. In particular the excess bound
on the right is `K² (t+1) n² log(n) / b²`. -/
theorem sparse_separator_division {K : ℝ} (sep : SparseSeparatorInput K) (S : Vertices) (E : Edges)
    {t b : ℕ} (he : On S E) (ht : NoLongCycle E t) (hb : 0 < b) (hbn : b ≤ S.card)
    (hlog : 1 ≤ Real.log S.card) :
    ∃ bags fs, SparseChildren S E bags fs ∧
      (∀ P ∈ bags, (P.card : ℝ) ≤ 2 * b + K * (t + 1 : ℕ) * S.card * Real.log S.card / b) ∧
      (((bags.map Finset.card).sum : ℕ) : ℝ) ≤ S.card +
        (K * S.card / b) * (K * (t + 1 : ℕ) * S.card * Real.log S.card / b) := by
  obtain ⟨Z, gs, hZ, hs, hm, hg, hz⟩ := sep S E he ht hb hbn hlog
  obtain ⟨fs, hc, hmax, htot⟩ := sparse_children_of_separator he hZ hs hm
  refine ⟨_, fs, hc, ?_, ?_⟩
  · intro P hp
    calc (P.card : ℝ) ≤ 2 * b + (Z.card : ℝ) := by exact_mod_cast hmax P hp
         _ ≤ _ := by gcongr
  · calc (((sparseBags Z gs).map Finset.card).sum : ℝ) ≤ S.card + (gs.length : ℝ) * Z.card := by
           exact_mod_cast htot
         _ ≤ _ := add_le_add_right (mul_le_mul hg hz (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hg)) _

/- Quantitative estimates at the sparse scales. -/

/-- `n / log(n)^j`, used only at large orders in the estimates. -/
noncomputable def sparseUnit (n j : ℕ) : ℝ := n / Real.log n ^ j

noncomputable def sparseTime (n : ℕ) : ℕ := ⌊sparseUnit n 16⌋₊
noncomputable def sparseWidth (n : ℕ) : ℕ := ⌈sparseUnit n 4⌉₊
noncomputable def sparseCutoff (n : ℕ) : ℝ := (n : ℝ) ^ 2 / Real.log n ^ 24

/-- Sufficient explicit inequalities on the parent order. No limit argument
is needed inside an individual induction step. -/
structure SparseScales (K : ℝ) (n : ℕ) : Prop where
  two : 2 ≤ n
  log_large : 8 ≤ Real.log n
  pow_le : Real.log n ^ 16 ≤ (n : ℝ)
  fit : 4 * (4 + 2 * K) ≤ Real.log n ^ 4
  pay : 8 * (1 + 2 * K ^ 2) ≤ Real.log n ^ 5

open Filter in
/-- Every sufficiently large natural order satisfies all the numerical conditions. -/
theorem sparse_scales_eventually (K : ℝ) : ∀ᶠ n : ℕ in atTop, SparseScales K n := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := ((Real.isLittleO_pow_log_id_atTop (n := 16)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def one_pos
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 8, hp,
    ht.eventually_ge_atTop (4 * (4 + 2 * K)), ht.eventually_ge_atTop (8 * (1 + 2 * K ^ 2))]
    with n hn hl hp hf hc
  change 8 ≤ Real.log n at hl
  have h1 : 1 ≤ Real.log n := by linarith
  refine ⟨hn, hl, ?_, hf.trans ?_, hc.trans ?_⟩
  · simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n)] using hp
  · simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide)
  · simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 5 by decide)

private theorem sparse_unit_antitone {n : ℕ} (hl : 1 ≤ Real.log n) : Antitone (sparseUnit n) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos (by linarith : 0 < Real.log n) i)
    (pow_le_pow_right₀ hl hij)

private theorem sparse_scale_round {K : ℝ} {n : ℕ} (h : SparseScales K n) :
    0 < sparseWidth n ∧ sparseWidth n ≤ n ∧ sparseUnit n 4 ≤ (sparseWidth n : ℝ) ∧
    (sparseWidth n : ℝ) ≤ 2 * sparseUnit n 4 ∧ sparseUnit n 16 ≤ (sparseTime n + 1 : ℕ) ∧
    ((sparseTime n + 1 : ℕ) : ℝ) ≤ 2 * sparseUnit n 16 := by
  have hl := h.log_large
  have h1 : 1 ≤ Real.log n := by linarith
  have hl' : 0 < Real.log n := by linarith
  have ht : 1 ≤ sparseUnit n 16 := (one_le_div (by positivity : 0 < Real.log n ^ 16)).2 h.pow_le
  have hb := ht.trans (sparse_unit_antitone h1 (show 4 ≤ 16 by decide))
  have hbu := (Nat.ceil_lt_add_one (a := sparseUnit n 4) (by linarith)).le
  have ht' := Nat.floor_le (a := sparseUnit n 16) (by linarith)
  have hw : (sparseWidth n : ℝ) ≤ 2 * sparseUnit n 4 := by unfold sparseWidth; linarith
  refine ⟨Nat.ceil_pos.mpr (by linarith), ?_, Nat.le_ceil _, hw, ?_, ?_⟩
  · have hp : 2 ≤ Real.log n ^ 4 := (by linarith : (2 : ℝ) ≤ Real.log n).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide))
    have hn' : 2 * sparseUnit n 4 ≤ n := by
      rw [sparseUnit, ← mul_div_assoc, div_le_iff₀ (pow_pos hl' _)]
      calc 2 * (n : ℝ) = n * 2 := mul_comm ..
           _ ≤ _ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)
    exact_mod_cast hw.trans hn'
  · simpa only [sparseTime, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (sparseUnit n 16)).le
  · simp only [sparseTime, Nat.cast_add, Nat.cast_one]; linarith

/-- The rounding of `t` still allows `n / log(n)^8` stripped cycles. -/
theorem sparse_strip_charge {K : ℝ} {n m : ℕ} (h : SparseScales K n) (hm : (m : ℝ) ≤ sparseCutoff n) :
    ((m / (sparseTime n + 1) : ℕ) : ℝ) ≤ sparseUnit n 8 := by
  have hl := h.log_large
  have hx : 0 < (n : ℝ) := by exact_mod_cast (by have := h.two; omega : 0 < n)
  have hz : 0 < Real.log n := by linarith
  have hu : 0 < sparseUnit n 16 := div_pos hx (pow_pos hz _)
  calc ((m / (sparseTime n + 1) : ℕ) : ℝ) ≤ (m : ℝ) / (sparseTime n + 1 : ℕ) := Nat.cast_div_le
       _ ≤ sparseCutoff n / sparseUnit n 16 :=
         div_le_div₀ ((Nat.cast_nonneg _).trans hm) hm hu (sparse_scale_round h).2.2.2.2.1
       _ = sparseUnit n 8 := by unfold sparseCutoff sparseUnit; field_simp

/-- The concrete division estimate with the weaker, logarithmic separator:
maximum order `≤ n/4` and total order `≤ n + 2 K² n/log(n)^7`. -/
theorem sparse_scaled_division {K : ℝ} (hK : 0 ≤ K) (sep : SparseSeparatorInput K)
    (S : Vertices) (R : Edges) (he : On S R) (ht : NoLongCycle R (sparseTime S.card))
    (h : SparseScales K S.card) :
    ∃ bags fs, SparseChildren S R bags fs ∧
      (∀ P ∈ bags, (P.card : ℝ) ≤ S.card / (4 : ℝ)) ∧
      (((bags.map Finset.card).sum : ℕ) : ℝ) ≤ S.card + 2 * K ^ 2 * sparseUnit S.card 7 := by
  let n := S.card
  let z := Real.log n
  have hx : 0 < (n : ℝ) := by exact_mod_cast (by have := h.two; dsimp [n]; omega : 0 < n)
  have hl : 8 ≤ z := h.log_large
  have h1 : 1 ≤ z := by linarith
  have hz : 0 < z := by linarith
  obtain ⟨hb, hbn, hbl, hbu, _, htu⟩ := sparse_scale_round h
  obtain ⟨bags, fs, hc, hmax, htot⟩ := sparse_separator_division sep S R he ht hb hbn h1
  have hU : 0 < sparseUnit n 4 := div_pos hx (pow_pos hz 4)
  have hU16 : 0 ≤ sparseUnit n 16 := div_nonneg hx.le (pow_nonneg hz.le _)
  have hg : K * n / sparseWidth n ≤ K * z ^ 4 := calc
    _ ≤ K * n / sparseUnit n 4 := div_le_div_of_nonneg_left (by positivity) hU hbl
    _ = _ := by unfold sparseUnit; change K * n / ((n : ℝ) / z ^ 4) = _; field_simp
  have hZ : K * (sparseTime n + 1 : ℕ) * n * z / sparseWidth n ≤ 2 * K * sparseUnit n 11 := calc
    _ ≤ K * (2 * sparseUnit n 16) * n * z / sparseUnit n 4 := by gcongr
    _ = _ := by unfold sparseUnit; change K * (2 * ((n : ℝ) / z ^ 16)) * n * z / ((n : ℝ) / z ^ 4) = _
                change _ = 2 * K * ((n : ℝ) / z ^ 11); field_simp
  refine ⟨bags, fs, hc, ?_, ?_⟩
  · intro P hp
    calc (P.card : ℝ) ≤ _ := hmax P hp
         _ ≤ 2 * (2 * sparseUnit n 4) + 2 * K * sparseUnit n 11 := by gcongr
         _ ≤ (4 + 2 * K) * sparseUnit n 4 := by
           have := mul_le_mul_of_nonneg_left (sparse_unit_antitone h1 (show 4 ≤ 11 by decide))
             (by positivity : 0 ≤ 2 * K)
           linarith
         _ ≤ n / (4 : ℝ) := by
           change (4 + 2 * K) * ((n : ℝ) / z ^ 4) ≤ n / 4
           rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hz _) (by norm_num)]
           calc (4 + 2 * K) * n * 4 = (4 * (4 + 2 * K)) * n := by ring
                _ ≤ z ^ 4 * n := mul_le_mul_of_nonneg_right h.fit hx.le
                _ = _ := mul_comm ..
  · calc (((bags.map Finset.card).sum : ℕ) : ℝ) ≤ _ := htot
         _ ≤ n + (K * z ^ 4) * (2 * K * sparseUnit n 11) := by gcongr
         _ = n + 2 * K ^ 2 * sparseUnit n 7 := by
           change (n : ℝ) + (K * z ^ 4) * (2 * K * ((n : ℝ) / z ^ 11)) =
             n + 2 * K ^ 2 * ((n : ℝ) / z ^ 7)
           field_simp

/- The induction budget and its saving under division. -/

noncomputable def sparseL (n : ℕ) : ℝ := 4 + Real.log ((n : ℝ) + 1)
noncomputable def sparseF (n : ℕ) : ℝ := n * (1 - 1 / sparseL n)

private theorem sparse_four_le (n : ℕ) : 4 ≤ sparseL n := by
  have := Real.log_nonneg (show 1 ≤ (n : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) n])
  unfold sparseL; linarith

private theorem sparse_L_pos (n : ℕ) : 0 < sparseL n := lt_of_lt_of_le (by norm_num) (sparse_four_le n)

private theorem sparse_rate_bounds (n : ℕ) : 3 / 4 ≤ 1 - 1 / sparseL n ∧ 1 - 1 / sparseL n ≤ 1 := by
  have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (sparse_four_le n)
  have := one_div_pos.mpr (sparse_L_pos n)
  constructor <;> linarith

/-- Useful also at bounded initial orders, including zero. -/
theorem sparse_budget_bounds (n : ℕ) : 3 / 4 * n ≤ sparseF n ∧ sparseF n ≤ n := by
  obtain ⟨hl, hu⟩ := sparse_rate_bounds n
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)
  · simpa only [sparseF, mul_one] using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)

private theorem sparse_inv_gap {K : ℝ} {n v : ℕ} (h : SparseScales K n) (hv : (v : ℝ) ≤ n / 4) :
    1 / sparseL n + 1 / (8 * Real.log n ^ 2) ≤ 1 / sparseL v := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast h.two
  have hn' : (0 : ℝ) < n := by linarith
  have hl := h.log_large
  have hz : 0 < Real.log n := by linarith
  have hlog₁ := Real.log_le_log (by positivity : 0 < 2 * ((v : ℝ) + 1))
    (by linarith only [hv, hn] : 2 * ((v : ℝ) + 1) ≤ n + 1)
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog₁
  have hlog₂ := Real.log_le_log (by positivity : 0 < (n : ℝ) + 1)
    (by linarith : (n : ℝ) + 1 ≤ 2 * n)
  rw [Real.log_mul (by norm_num) hn'.ne'] at hlog₂
  have hgap : 1 / 2 ≤ sparseL n - sparseL v := by
    unfold sparseL; linarith only [hlog₁, Real.log_two_gt_d9]
  have hL : sparseL n ≤ 2 * Real.log n := by
    unfold sparseL; linarith only [hlog₂, Real.log_two_lt_d9, hl]
  have hprod : sparseL v * sparseL n ≤ (2 * Real.log n) * (2 * Real.log n) :=
    mul_le_mul (by linarith) hL (sparse_L_pos n).le (by positivity)
  have hg : 1 / (8 * Real.log n ^ 2) ≤ 1 / sparseL v - 1 / sparseL n := calc
    _ = (1 / 2) / ((2 * Real.log n) * (2 * Real.log n)) := by field_simp; norm_num
    _ ≤ (sparseL n - sparseL v) / (sparseL v * sparseL n) :=
      div_le_div₀ (by linarith) hgap (mul_pos (sparse_L_pos v) (sparse_L_pos n)) hprod
    _ = _ := by field_simp [(sparse_L_pos n).ne', (sparse_L_pos v).ne']
  linarith

private theorem sparse_excess_charge {K : ℝ} {n : ℕ} (h : SparseScales K n) :
    sparseUnit n 8 + 2 * K ^ 2 * sparseUnit n 7 ≤ n * (1 / (8 * Real.log n ^ 2)) := by
  let z := Real.log n
  have hl : 8 ≤ z := h.log_large
  have hz : 0 < z := by linarith
  have h1 : 1 ≤ z := by linarith
  calc _ ≤ (1 + 2 * K ^ 2) * sparseUnit n 7 := by
           linarith only [sparse_unit_antitone h1 (show 7 ≤ 8 by decide)]
       _ = n * ((1 + 2 * K ^ 2) / z ^ 7) := by dsimp [sparseUnit, z]; ring
       _ ≤ (n : ℝ) * (1 / (8 * z ^ 2)) := by
           apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
           rw [div_le_div_iff₀ (pow_pos hz _) (by positivity)]
           calc (1 + 2 * K ^ 2) * (8 * z ^ 2) = (8 * (1 + 2 * K ^ 2)) * z ^ 2 := by ring
                _ ≤ z ^ 5 * z ^ 2 := mul_le_mul_of_nonneg_right h.pay (sq_nonneg z)
                _ = _ := by ring

/-- Slack in `f(n)=n(1-1/L(n))`. The children need not be disjoint vertex
sets: their *total* order may exceed the parent order by the stated amount. -/
theorem sparse_budget_slack {K : ℝ} {n : ℕ} (h : SparseScales K n) (bags : List Vertices)
    (hv : ∀ P ∈ bags, (P.card : ℝ) ≤ n / 4)
    (hs : (((bags.map Finset.card).sum : ℕ) : ℝ) ≤ n + 2 * K ^ 2 * sparseUnit n 7) :
    sparseUnit n 8 + (bags.map (fun P => sparseF P.card)).sum ≤ sparseF n := by
  let gap := 1 / (8 * Real.log n ^ 2)
  let rate := 1 - 1 / sparseL n - gap
  have hl := h.log_large
  have hz : 1 ≤ Real.log n := by linarith
  have hp : 1 ≤ Real.log n ^ 2 := one_le_pow₀ hz
  have hg : gap ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hg₀ : 0 ≤ gap := by dsimp [gap]; positivity
  obtain ⟨hw, hw'⟩ := sparse_rate_bounds n
  have hr : 0 ≤ rate := by dsimp [rate]; linarith
  have hr' : rate ≤ 1 := by dsimp [rate]; linarith
  have ha : (bags.map (fun P => sparseF P.card)).sum ≤ ((bags.map Finset.card).sum : ℝ) * rate := calc
    _ ≤ (bags.map (fun P => (P.card : ℝ) * rate)).sum := List.sum_le_sum fun P hP => by
      have hgap := sparse_inv_gap h (hv P hP)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg P.card)
      dsimp [rate, gap]; linarith
    _ = _ := by rw [List.sum_map_mul_right, Nat.cast_list_sum, List.map_map]; rfl
  have htot := ha.trans (mul_le_mul_of_nonneg_right hs hr)
  have hu : 0 ≤ sparseUnit n 7 := div_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) _)
  have herr : 2 * K ^ 2 * sparseUnit n 7 * rate ≤ 2 * K ^ 2 * sparseUnit n 7 :=
    mul_le_of_le_one_right (by positivity) hr'
  have hpay : sparseUnit n 8 + 2 * K ^ 2 * sparseUnit n 7 ≤ n * gap := sparse_excess_charge h
  calc _ ≤ sparseUnit n 8 + (n + 2 * K ^ 2 * sparseUnit n 7) * rate := add_le_add le_rfl htot
       _ = sparseF n + (sparseUnit n 8 + 2 * K ^ 2 * sparseUnit n 7 * rate - n * gap) := by
         dsimp [rate, sparseF]; ring
       _ ≤ _ := by linarith

/-- Apply a budget to each supported child, then reunite their edge partitions. -/
theorem SparseChildren.bound {S : Vertices} {E : Edges} {bags : List Vertices} {fs : List Edges}
    (h : SparseChildren S E bags fs) (cost : Vertices → ℕ)
    (ih : ∀ P ∈ bags, ∀ F ⊆ E, On P F → Bound F (cost P)) :
    Bound E (bags.map cost).sum := by
  apply sparse_bound_of_splits h.splits
  apply List.forall₂_map_right_iff.mpr
  obtain ⟨hlen, hon⟩ := List.forall₂_iff_get.mp h.onParts
  refine List.forall₂_iff_get.mpr ⟨hlen.symm, ?_⟩
  intro i hi hj
  apply ih _ (bags.get_mem _) _ _ (hon i hj hi)
  intro e he
  exact (h.splits.2 e).2 ⟨_, fs.get_mem _, he⟩

private theorem sparse_sum_floors {C : ℝ} (hC : 0 ≤ C) (bags : List Vertices) :
    (((bags.map (fun P => ⌊C * sparseF P.card⌋₊)).sum : ℕ) : ℝ) ≤
      C * (bags.map (fun P => sparseF P.card)).sum := by
  rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro P _
  have hf := (sparse_budget_bounds P.card).1
  exact Nat.floor_le (mul_nonneg hC ((by positivity : (0 : ℝ) ≤ 3 / 4 * P.card).trans hf))

/-- The one-step recurrence. The induction hypothesis is needed only for
strictly smaller **subgraphs of this parent**, not for arbitrary graphs or
for induced children. Floors impose no per-child rounding cost. -/
theorem sparse_step {K C : ℝ} (hK : 0 ≤ K) (sep : SparseSeparatorInput K) (hC : 1 ≤ C)
    (S : Vertices) (E : Edges) (he : On S E) (h : SparseScales K S.card)
    (hm : (E.card : ℝ) ≤ sparseCutoff S.card)
    (ih : ∀ (P : Vertices) (F : Edges), P ⊆ S → F ⊆ E → On P F → P.card < S.card →
      Bound F ⌊C * sparseF P.card⌋₊) : Bound E ⌊C * sparseF S.card⌋₊ := by
  obtain ⟨R, hR, ht, hstrip⟩ := sparse_strip_bound E (sparseTime S.card)
  have hOn : On S R := fun {_ _} hxy => he (hR hxy)
  obtain ⟨bags, fs, hc, hv, hs⟩ := sparse_scaled_division hK sep S R hOn ht h
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast (by have := h.two; omega : 0 < S.card)
  have hc' := hc.bound (fun P => ⌊C * sparseF P.card⌋₊) (by
    intro P hp F hF hf
    exact ih P F (hc.sub P hp) (hF.trans hR) hf (by
      have := hv P hp; exact_mod_cast (by linarith : (P.card : ℝ) < S.card)))
  have hall := sparse_bound_union Finset.sdiff_disjoint hstrip hc'
  rw [Finset.sdiff_union_of_subset hR] at hall
  apply sparse_bound_mono hall (Nat.le_floor ?_)
  rw [Nat.cast_add]
  have h₀ : 0 ≤ C := by linarith
  have hu₀ : 0 ≤ sparseUnit S.card 8 := div_nonneg hpos.le (by positivity)
  calc _ ≤ C * sparseUnit S.card 8 + C * (bags.map (fun P => sparseF P.card)).sum :=
           add_le_add ((sparse_strip_charge h hm).trans (le_mul_of_one_le_left hu₀ hC))
             (sparse_sum_floors h₀ bags)
       _ = C * (sparseUnit S.card 8 + (bags.map (fun P => sparseF P.card)).sum) := (mul_add ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_budget_slack h bags hv hs) h₀

/-- Uniform threshold form for use in an induction with several branches. -/
theorem sparse_step_large {K : ℝ} (hK : 0 ≤ K) (sep : SparseSeparatorInput K) :
    ∃ N : ℕ, ∀ (S : Vertices) (E : Edges) (C : ℝ), N ≤ S.card → On S E → 1 ≤ C →
      (E.card : ℝ) ≤ sparseCutoff S.card →
      (∀ (P : Vertices) (F : Edges), P ⊆ S → F ⊆ E → On P F → P.card < S.card →
        Bound F ⌊C * sparseF P.card⌋₊) → Bound E ⌊C * sparseF S.card⌋₊ := by
  obtain ⟨N, hN⟩ := (sparse_scales_eventually K).exists_forall_of_atTop
  exact ⟨N, fun S E _ hn he hC hm ih => sparse_step hK sep hC S E he (hN _ hn) hm ih⟩

/- Hereditary power sparseness, using only sparse steps. -/

/-- A power saving on the induced edge count of *every* vertex subset. -/
def SparseHereditary (D a : ℝ) (S : Vertices) (E : Edges) : Prop :=
  ∀ U ⊆ S, ((ins U E).card : ℝ) ≤ D * (U.card : ℝ) ^ (2 - a)

/-- Edge deletion, not just vertex restriction, preserves the hereditary bound. -/
theorem SparseHereditary.subgraph {D a : ℝ} {S P : Vertices} {E F : Edges}
    (h : SparseHereditary D a S E) (hP : P ⊆ S) (hF : F ⊆ E) : SparseHereditary D a P F := by
  classical
  intro U hu
  have hs : ins U F ⊆ ins U E := Finset.filter_subset_filter _ hF
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (h U (hu.trans hP))

private theorem sparse_ins_self {S : Vertices} {E : Edges} (he : On S E) : ins S E = E := by
  classical
  apply Finset.filter_eq_self.mpr
  rintro ⟨x, y⟩ h
  simpa using (he h).2

private theorem sparse_card_le_square {S : Vertices} {E : Edges} (he : On S E) : E.card ≤ S.card ^ 2 := by
  classical
  have hs : ins S E ⊆ S.sym2 := fun e h => Finset.mem_sym2_iff.mpr (Finset.mem_filter.mp h).2
  rw [sparse_ins_self he] at hs
  calc E.card ≤ S.sym2.card := Finset.card_le_card hs
       _ ≤ _ := by rw [Finset.sym2_eq_image, pow_two, ← Finset.card_product]; exact Finset.card_image_le

open Filter in
/-- A fixed power saving, however small, eventually beats the sparse cutoff. -/
theorem sparse_power_cutoff {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, D * (n : ℝ) ^ (2 - a) ≤ sparseCutoff n := by
  have hD' : 0 < D + 1 := by linarith
  have ho := ((isLittleO_log_rpow_rpow_atTop 24 ha).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (one_div_pos.mpr hD')
  filter_upwards [eventually_ge_atTop 2, ho] with n hn h
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx : (0 : ℝ) < n := by linarith
  have hz := Real.log_pos hn'
  have hp := Real.rpow_pos_of_pos hx a
  have hl : Real.log n ^ 24 ≤ 1 / (D + 1) * (n : ℝ) ^ a := by
    simpa only [Function.comp_apply, Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hz.le _),
      Real.norm_of_nonneg hp.le] using h
  have hcost : D * Real.log n ^ 24 ≤ (n : ℝ) ^ a := calc
    _ ≤ (D + 1) * Real.log n ^ 24 := by gcongr; linarith
    _ ≤ (D + 1) * (1 / (D + 1) * (n : ℝ) ^ a) := by gcongr
    _ = _ := by field_simp
  rw [sparseCutoff, Real.rpow_sub hx, Real.rpow_two, le_div_iff₀ (pow_pos hz _)]
  calc D * ((n : ℝ) ^ 2 / (n : ℝ) ^ a) * Real.log n ^ 24 =
         (n : ℝ) ^ 2 * ((D * Real.log n ^ 24) / (n : ℝ) ^ a) := by ring
       _ ≤ (n : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hp).2 hcost) (sq_nonneg _)
       _ = _ := mul_one _

/-- Strong induction using only the sparse step above the common threshold;
singleton edges suffice below it. The constant is uniform over the entire
hereditary class, not chosen independently on the children. -/
theorem sparse_hereditary_budget_of_input {K D a : ℝ} (hK : 0 ≤ K) (sep : SparseSeparatorInput K)
    (ha : 0 < a) (hD : 0 ≤ D) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (S : Vertices) (E : Edges), On S E → SparseHereditary D a S E →
      Bound E ⌊(C : ℝ) * sparseF S.card⌋₊ := by
  obtain ⟨N, hN⟩ := ((sparse_scales_eventually K).and (sparse_power_cutoff ha hD)).exists_forall_of_atTop
  let C := 2 * (N + 1)
  have hc : 1 ≤ C := by dsimp [C]; omega
  have hc' : (1 : ℝ) ≤ C := by exact_mod_cast hc
  suffices rec : ∀ n : ℕ, ∀ (S : Vertices) (E : Edges), S.card = n → On S E →
      SparseHereditary D a S E → Bound E ⌊(C : ℝ) * sparseF S.card⌋₊ from
    ⟨C, hc, fun S E => rec S.card S E rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S E hn he hher
    subst n
    by_cases hlarge : N ≤ S.card
    · obtain ⟨hsc, hpow⟩ := hN _ hlarge
      have hm := hher S Finset.Subset.rfl
      rw [sparse_ins_self he] at hm
      exact sparse_step hK sep hc' S E he hsc (hm.trans hpow) fun P F hP hF hon hlt =>
        ih _ hlt P F rfl hon (hher.subgraph hP hF)
    · apply sparse_bound_mono (sparse_bound_edges E) (Nat.le_floor ?_)
      have hquad := sparse_card_le_square he
      rw [pow_two] at hquad
      have hm := hquad.trans (Nat.mul_le_mul_right S.card (show S.card ≤ N by omega))
      have hcoef : (N : ℝ) ≤ C * (3 / 4 : ℝ) := by
        dsimp [C]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) N]
      calc (E.card : ℝ) ≤ (N : ℝ) * S.card := by exact_mod_cast hm
           _ ≤ ((C : ℝ) * (3 / 4)) * S.card := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
           _ = (C : ℝ) * (3 / 4 * S.card) := mul_assoc ..
           _ ≤ _ := mul_le_mul_of_nonneg_left (sparse_budget_bounds S.card).1 (Nat.cast_nonneg C)

/-- Linear cycle-and-edge bound for a fixed hereditary power saving. The DFS
separator discharges `SparseSeparatorInput`; there is no graph-theoretic
black box in this conclusion. -/
theorem sparse_hereditary_linear (D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℕ, ∀ (S : Vertices) (E : Edges), On S E → SparseHereditary D a S E →
      Bound E (C * S.card) := by
  obtain ⟨C, _, hC⟩ := sparse_hereditary_budget_of_input (by norm_num) sparse_separator_input ha
    (le_max_right D 0)
  refine ⟨C, fun S E he hh => sparse_bound_mono (hC S E he ?_) ?_⟩
  · intro U hU
    exact (hh U hU).trans (mul_le_mul_of_nonneg_right (le_max_left D 0)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · calc ⌊(C : ℝ) * sparseF S.card⌋₊ ≤ ⌊(C : ℝ) * S.card⌋₊ :=
           Nat.floor_mono (mul_le_mul_of_nonneg_left (sparse_budget_bounds S.card).2 (Nat.cast_nonneg C))
         _ = C * S.card := by rw [← Nat.cast_mul, Nat.floor_natCast]

/-- The very same linear constant works simultaneously for all subgraphs. -/
theorem sparse_hereditary_subgraphs (D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℕ, ∀ (S : Vertices) (E : Edges), SparseHereditary D a S E →
      ∀ P ⊆ S, ∀ F ⊆ E, On P F → Bound F (C * P.card) := by
  obtain ⟨C, hC⟩ := sparse_hereditary_linear D ha
  exact ⟨C, fun _ _ hh P hP F hF hon => hC P F hon (hh.subgraph hP hF)⟩

end CyclePartition
