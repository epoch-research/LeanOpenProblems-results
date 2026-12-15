import Submission.TwoColor172New

/-!
# Ordered products of sums from one additive idempotent

This module strengthens the row-eventual finite-family dichotomy to an
infinite ordered-products-of-sums configuration.  The inductive scheme
below scans the increasing indices from left to right, either skipping an
index, appending it to the last block, or starting a new last block.  Thus
it records products of sums over disjoint ordered nonempty blocks.  The
construction uses only additive idempotence and actual integer dilations; it
does not assume any distributive law on ultrafilters.

The results are conditional and do not settle the unrestricted conjecture.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace TwoColor172OrderedNew

open Filter TwoColor172New
open scoped BigOperators
attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- The canonical grammar of nonempty ordered products of sums over `a`.
At stage `n` only indices smaller than `n` are available.  A pair `(P,s)`
represents the completed prefix product `P` and the sum `s` in the final
block; its value is `P*s`. -/
inductive OrderedScheme (a : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | start (n : ℕ) : OrderedScheme a (n+1) 1 (a n)
  | skip {n P s : ℕ} : OrderedScheme a n P s → OrderedScheme a (n+1) P s
  | extend {n P s : ℕ} : OrderedScheme a n P s →
      OrderedScheme a (n+1) P (s + a n)
  | newBlock {n P s : ℕ} : OrderedScheme a n P s →
      OrderedScheme a (n+1) (P*s) (a n)

/-- Any completed scheme remains available after later indices are skipped. -/
theorem OrderedScheme.mono {a : ℕ → ℕ} {n m P s : ℕ}
    (h : OrderedScheme a n P s) (hnm : n ≤ m) : OrderedScheme a m P s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction t with
  | zero => simpa using h
  | succ t ih => exact OrderedScheme.skip (ih (Nat.le_add_right n t))

/-- A nonempty finite index set forms a single block. -/
private theorem single_block_scheme (a : ℕ → ℕ) (k : ℕ) (F : Finset ℕ)
    (hF : F.Nonempty) (hmax : ∀ i ∈ F, i < k) :
    OrderedScheme a k 1 (∑ i ∈ F, a i) := by
  classical
  induction k generalizing F with
  | zero =>
      obtain ⟨i, hi⟩ := hF
      have := hmax i hi
      omega
  | succ k ih =>
      by_cases hk : k ∈ F
      · let U := F.erase k
        have hUmax : ∀ i ∈ U, i < k := by
          intro i hi
          have hine := (Finset.mem_erase.mp hi).1
          have hiF := (Finset.mem_erase.mp hi).2
          have := hmax i hiF
          omega
        by_cases hU : U.Nonempty
        · have hs := ih U hU hUmax
          have hsum : (∑ i ∈ U, a i) + a k = ∑ i ∈ F, a i :=
            Finset.sum_erase_add F a hk
          rw [← hsum]
          exact OrderedScheme.extend hs
        · have hempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
          have hform : F = {k} := by
            have h := (Finset.insert_erase hk).symm
            simpa [U, hempty] using h
          rw [hform]
          simpa using OrderedScheme.start (a := a) k
      · have hmax' : ∀ i ∈ F, i < k := by
          intro i hi
          have hine : i ≠ k := by intro h; subst i; exact hk hi
          have := hmax i hi
          omega
        exact OrderedScheme.skip (ih F hF hmax')

/-- Append one nonempty index block occurring entirely after an existing
scheme, including arbitrary gaps between its indices. -/
private theorem append_block_scheme (a : ℕ → ℕ) {n P s : ℕ}
    (h : OrderedScheme a n P s) (k : ℕ) (F : Finset ℕ)
    (hF : F.Nonempty) (hmin : ∀ i ∈ F, n ≤ i) (hmax : ∀ i ∈ F, i < k) :
    OrderedScheme a k (P*s) (∑ i ∈ F, a i) := by
  classical
  induction k generalizing F with
  | zero =>
      obtain ⟨i, hi⟩ := hF
      have := hmax i hi
      omega
  | succ k ih =>
      by_cases hk : k ∈ F
      · let U := F.erase k
        have hUmin : ∀ i ∈ U, n ≤ i := by
          intro i hi
          exact hmin i (Finset.mem_erase.mp hi).2
        have hUmax : ∀ i ∈ U, i < k := by
          intro i hi
          have hine := (Finset.mem_erase.mp hi).1
          have hiF := (Finset.mem_erase.mp hi).2
          have := hmax i hiF
          omega
        by_cases hU : U.Nonempty
        · have hs := ih U hU hUmin hUmax
          have hsum : (∑ i ∈ U, a i) + a k = ∑ i ∈ F, a i :=
            Finset.sum_erase_add F a hk
          rw [← hsum]
          exact OrderedScheme.extend hs
        · have hempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
          have hform : F = {k} := by
            have h := (Finset.insert_erase hk).symm
            simpa [U, hempty] using h
          have hn : n ≤ k := hmin k hk
          rw [hform]
          simpa using OrderedScheme.newBlock (h.mono hn)
      · have hmax' : ∀ i ∈ F, i < k := by
          intro i hi
          have hine : i ≠ k := by intro he; subst i; exact hk hi
          have := hmax i hi
          omega
        exact OrderedScheme.skip (ih F hF hmin hmax')

/-- `F` lies strictly before `G` in the index order. -/
def BlockBefore (F G : Finset ℕ) : Prop := ∀ i ∈ F, ∀ j ∈ G, i < j

/-- The ordinary numerical value of a list of blocks. -/
def BlockValue (a : ℕ → ℕ) (L : List (Finset ℕ)) : ℕ :=
  (L.map fun F => ∑ i ∈ F, a i).prod

/-- Nonempty finite sequences of nonempty, strictly ordered index blocks. -/
def OrderedBlocks (L : List (Finset ℕ)) : Prop :=
  L ≠ [] ∧ (∀ F ∈ L, F.Nonempty) ∧ L.Pairwise BlockBefore

private theorem append_blocks_scheme (a : ℕ → ℕ) (L : List (Finset ℕ)) :
    ∀ {n P s : ℕ}, OrderedScheme a n P s →
      (∀ F ∈ L, F.Nonempty) → L.Pairwise BlockBefore →
      (∀ F ∈ L, ∀ i ∈ F, n ≤ i) →
      ∃ k P' s', n ≤ k ∧ OrderedScheme a k P' s' ∧
        P'*s' = (P*s) * BlockValue a L := by
  classical
  induction L with
  | nil =>
      intro n P s h _ _ _
      refine ⟨n, P, s, le_rfl, h, ?_⟩
      simp [BlockValue]
  | cons F L ih =>
      intro n P s h hne hord hmin
      have hF : F.Nonempty := hne F (by simp)
      have hbefore : ∀ G ∈ L, BlockBefore F G := (List.pairwise_cons.mp hord).1
      have htail : L.Pairwise BlockBefore := (List.pairwise_cons.mp hord).2
      let kF : ℕ := F.max' hF + 1
      have hFmin : ∀ i ∈ F, n ≤ i := by
        intro i hi
        exact hmin F (by simp) i hi
      have hFmax : ∀ i ∈ F, i < kF := by
        intro i hi
        have hle := Finset.le_max' F i hi
        dsimp [kF]
        omega
      have hnk : n ≤ kF := by
        have hle := hFmin (F.max' hF) (F.max'_mem hF)
        dsimp [kF]
        omega
      have hfirst := append_block_scheme a h kF F hF hFmin hFmax
      have hrestne : ∀ G ∈ L, G.Nonempty := by
        intro G hG
        exact hne G (by simp [hG])
      have hrestmin : ∀ G ∈ L, ∀ i ∈ G, kF ≤ i := by
        intro G hG i hi
        have hlt := hbefore G hG (F.max' hF) (F.max'_mem hF) i hi
        dsimp [kF]
        omega
      obtain ⟨k, P', s', hkk, hs, hv⟩ := ih hfirst hrestne htail hrestmin
      refine ⟨k, P', s', hnk.trans hkk, hs, ?_⟩
      simpa [BlockValue, Nat.mul_assoc] using hv

/-- Every conventional ordered product of sums is represented by the scan
grammar.  Empty blocks and an empty list of blocks are excluded. -/
theorem orderedBlocks_has_scheme (a : ℕ → ℕ) (L : List (Finset ℕ))
    (hne : L ≠ []) (hblocks : ∀ F ∈ L, F.Nonempty)
    (horder : L.Pairwise BlockBefore) :
    ∃ n P s, OrderedScheme a n P s ∧ P*s = BlockValue a L := by
  classical
  cases L with
  | nil => exact (hne rfl).elim
  | cons F L =>
      have hF : F.Nonempty := hblocks F (by simp)
      have hbefore : ∀ G ∈ L, BlockBefore F G := (List.pairwise_cons.mp horder).1
      have htail : L.Pairwise BlockBefore := (List.pairwise_cons.mp horder).2
      let kF : ℕ := F.max' hF + 1
      have hFmax : ∀ i ∈ F, i < kF := by
        intro i hi
        have hle := Finset.le_max' F i hi
        dsimp [kF]
        omega
      have hfirst := single_block_scheme a kF F hF hFmax
      have hrestne : ∀ G ∈ L, G.Nonempty := by
        intro G hG
        exact hblocks G (by simp [hG])
      have hrestmin : ∀ G ∈ L, ∀ i ∈ G, kF ≤ i := by
        intro G hG i hi
        have hlt := hbefore G hG (F.max' hF) (F.max'_mem hF) i hi
        dsimp [kF]
        omega
      obtain ⟨k, P, s, _, hs, hv⟩ :=
        append_blocks_scheme a L hfirst hrestne htail hrestmin
      refine ⟨k, P, s, hs, ?_⟩
      simpa [BlockValue] using hv

/-- Ordered block values contain every finite sum and every finite product
of the very same generators. -/
theorem ordered_blocks_imply_joint (a : ℕ → ℕ) (D : Set ℕ)
    (hD : ∀ L : List (Finset ℕ), OrderedBlocks L → BlockValue a L ∈ D)
    (F : Finset ℕ) (hF : F.Nonempty) :
    (∑ i ∈ F, a i) ∈ D ∧ (∏ i ∈ F, a i) ∈ D := by
  classical
  constructor
  · have h := hD [F] (by simp [OrderedBlocks, hF])
    simpa [BlockValue] using h
  · let L : List (Finset ℕ) := F.sort.map (fun i => ({i} : Finset ℕ))
    have hLne : L ≠ [] := by
      obtain ⟨i, hi⟩ := hF
      have himem : ({i} : Finset ℕ) ∈ L := by
        apply List.mem_map.mpr
        exact ⟨i, (Finset.mem_sort (· ≤ ·)).2 hi, rfl⟩
      intro he
      simp [he] at himem
    have hblocks : ∀ G ∈ L, G.Nonempty := by
      intro G hG
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hG
      simp
    have hord : L.Pairwise BlockBefore := by
      have hsort : F.sort.Pairwise (· < ·) := (Finset.sortedLT_sort F).pairwise
      apply hsort.map (fun i => ({i} : Finset ℕ))
      intro i j hij x hx y hy
      have hxi : x = i := by simpa using hx
      have hyj : y = j := by simpa using hy
      simpa [hxi, hyj] using hij
    have hprod : (F.sort.map a).prod = ∏ i ∈ F, a i := by
      simpa using (List.prod_toFinset a (F.sort_nodup (· ≤ ·))).symm
    have hval : BlockValue a L = ∏ i ∈ F, a i := by
      simpa [BlockValue, L, List.map_map, Function.comp_def] using hprod
    rw [← hval]
    exact hD L ⟨hLne, hblocks, hord⟩

/-- Every value recorded by the scheme is above the common lower bound on
its generators, and its prefix and trailing sum are positive. -/
theorem OrderedScheme.large {a : ℕ → ℕ} {B n P s : ℕ}
    (h : OrderedScheme a n P s) (ha : ∀ i, B < a i) :
    0 < P ∧ 0 < s ∧ B < P*s := by
  induction h with
  | start n =>
      have h := ha n
      exact ⟨by omega, by omega, by simpa using h⟩
  | skip _ ih => exact ih
  | @extend n' P' s' h ih =>
      obtain ⟨hP, hs, hlarge⟩ := ih
      have hle : P'*s' ≤ P'*(s'+a n') :=
        Nat.mul_le_mul_left P' (Nat.le_add_right s' (a n'))
      exact ⟨hP, by omega, lt_of_lt_of_le hlarge hle⟩
  | @newBlock n' P' s' h ih =>
      obtain ⟨hP, hs, _⟩ := ih
      have hprod : 0 < P'*s' := Nat.mul_pos hP hs
      have hai := ha n'
      have hle : a n' ≤ (P'*s') * a n' := Nat.le_mul_of_pos_left _ hprod
      exact ⟨hprod, by omega, lt_of_lt_of_le hai hle⟩

/-- All ordered block values inherit an arbitrary common lower bound on the
generators. -/
theorem blockValue_large (a : ℕ → ℕ) (B : ℕ) (ha : ∀ i, B < a i)
    (L : List (Finset ℕ)) (hL : OrderedBlocks L) : B < BlockValue a L := by
  obtain ⟨n, P, s, h, hv⟩ := orderedBlocks_has_scheme a L hL.1 hL.2.1 hL.2.2
  rw [← hv]
  exact (h.large ha).2.2

/-- The additive star set relative to a single idempotent. -/
private def Star (p : Ultrafilter ℕ) (E : Set ℕ) : Set ℕ :=
  {x | x ∈ E ∧ {y : ℕ | x+y ∈ E} ∈ p}

private theorem star_mem (p : Ultrafilter ℕ) (hp : p+p = p)
    (E : Set ℕ) (hE : E ∈ p) : Star p E ∈ p := by
  have hsum : E ∈ p+p := by rw [hp]; exact hE
  have hsec : ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), x+y ∈ E :=
    (Ultrafilter.eventually_add p p (fun z => z ∈ E)).1 hsum
  filter_upwards [hE, hsec] with x hx hs
  exact ⟨hx, hs⟩

/-- A star point has a large section of the star set itself. -/
private theorem star_shift_mem (p : Ultrafilter ℕ) (hp : p+p = p)
    (E : Set ℕ) (s : ℕ) (hs : s ∈ Star p E) :
    {y : ℕ | s+y ∈ Star p E} ∈ p := by
  let F : Set ℕ := {y | s+y ∈ E}
  have hF : F ∈ p := hs.2
  have hstar := star_mem p hp F hF
  filter_upwards [hstar] with y hy
  refine ⟨hy.1, ?_⟩
  simpa only [F, Set.mem_ofPred_eq, Nat.add_assoc] using hy.2

private def Section (D : Set ℕ) (P : ℕ) : Set ℕ := {x | P*x ∈ D}

/-- Each unfinished trailing sum is an additive star point for its completed
prefix product's multiplicative section. -/
private def PairGood (p : Ultrafilter ℕ) (D : Set ℕ) (q : ℕ × ℕ) : Prop :=
  q.2 ∈ Star p (Section D q.1)

private def NextPairs (Q : Finset (ℕ × ℕ)) (x : ℕ) : Finset (ℕ × ℕ) :=
  insert (1,x) ((Q ∪ Q.image (fun q => (q.1,q.2+x))) ∪
    Q.image (fun q => (q.1*q.2,x)))

private theorem nextPairs_start (Q : Finset (ℕ × ℕ)) (x : ℕ) :
    (1,x) ∈ NextPairs Q x := by simp [NextPairs]

private theorem nextPairs_skip {Q : Finset (ℕ × ℕ)} {P s x : ℕ}
    (h : (P,s) ∈ Q) : (P,s) ∈ NextPairs Q x := by
  simp [NextPairs, h]

private theorem nextPairs_extend {Q : Finset (ℕ × ℕ)} {P s x : ℕ}
    (h : (P,s) ∈ Q) : (P,s+x) ∈ NextPairs Q x := by
  simp only [NextPairs, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl (Or.inr ⟨(P,s), h, rfl⟩))

private theorem nextPairs_newBlock {Q : Finset (ℕ × ℕ)} {P s x : ℕ}
    (h : (P,s) ∈ Q) : (P*s,x) ∈ NextPairs Q x := by
  simp only [NextPairs, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr ⟨(P,s), h, rfl⟩)

/-- A finite set of prefix/trailing-sum states can be extended by an
arbitrarily large new generator. -/
private theorem pairs_extend (p : Ultrafilter ℕ) (hp : FreeAddIdem p)
    (D : Set ℕ) (hD : D ∈ p)
    (hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p)
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ q ∈ Q, PairGood p D q) (B : ℕ) :
    ∃ x : ℕ, B < x ∧ ∀ q ∈ NextPairs Q x, PairGood p D q := by
  classical
  have hstart : ∀ᶠ x in (p : Filter ℕ), x ∈ Star p D := star_mem p hp.1 D hD
  have happend : ∀ᶠ x in (p : Filter ℕ), ∀ q ∈ Q,
      q.2+x ∈ Star p (Section D q.1) := by
    apply (eventually_all_finset Q).2
    intro q hq
    exact star_shift_mem p hp.1 (Section D q.1) q.2 (hQ q hq)
  have hnew : ∀ᶠ x in (p : Filter ℕ), ∀ q ∈ Q,
      x ∈ Star p (Section D (q.1*q.2)) := by
    apply (eventually_all_finset Q).2
    intro q hq
    have hpref : q.1*q.2 ∈ D := (hQ q hq).1
    exact star_mem p hp.1 _ (hdiv _ hpref)
  have hlarge : ∀ᶠ x in (p : Filter ℕ), B < x :=
    (eventually_gt_atTop B).filter_mono hp.2
  obtain ⟨x, hxstart, hxappend, hxnew, hxlarge⟩ :=
    (hstart.and (happend.and (hnew.and hlarge))).exists
  refine ⟨x, hxlarge, ?_⟩
  intro q hq
  simp only [NextPairs, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hq
  rcases hq with heq | ((hold | ⟨r, hr, heq⟩) | ⟨r, hr, heq⟩)
  · subst q
    simpa [PairGood, Section] using hxstart
  · exact hQ q hold
  · subst q
    exact hxappend r hr
  · subst q
    exact hxnew r hr

private structure State (p : Ultrafilter ℕ) (D : Set ℕ) where
  pairs : Finset (ℕ × ℕ)
  bound : ℕ
  good : ∀ q ∈ pairs, PairGood p D q

section Sequence
variable (p : Ultrafilter ℕ) (hp : FreeAddIdem p)
variable (D : Set ℕ) (hD : D ∈ p)
variable (hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p)
variable (B : ℕ)

private noncomputable def next (s : State p D) : ℕ :=
  (pairs_extend p hp D hD hdiv s.pairs s.good (max B s.bound)).choose

private theorem next_spec (s : State p D) :
    max B s.bound < next p hp D hD hdiv B s ∧
      ∀ q ∈ NextPairs s.pairs (next p hp D hD hdiv B s), PairGood p D q :=
  (pairs_extend p hp D hD hdiv s.pairs s.good (max B s.bound)).choose_spec

private noncomputable def initial : State p D where
  pairs := ∅
  bound := 0
  good := by simp

private noncomputable def step (s : State p D) : State p D where
  pairs := NextPairs s.pairs (next p hp D hD hdiv B s)
  bound := next p hp D hD hdiv B s
  good := (next_spec p hp D hD hdiv B s).2

private noncomputable def states : ℕ → State p D
  | 0 => initial p D
  | n+1 => step p hp D hD hdiv B (states n)

private noncomputable def chosen (n : ℕ) : ℕ :=
  next p hp D hD hdiv B (states p hp D hD hdiv B n)

private theorem chosen_large (n : ℕ) : B < chosen p hp D hD hdiv B n := by
  have h := (next_spec p hp D hD hdiv B (states p hp D hD hdiv B n)).1
  change max B (states p hp D hD hdiv B n).bound < chosen p hp D hD hdiv B n at h
  omega

private theorem chosen_strictMono : StrictMono (chosen p hp D hD hdiv B) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := (next_spec p hp D hD hdiv B (states p hp D hD hdiv B (n+1))).1
  change max B (chosen p hp D hD hdiv B n) < chosen p hp D hD hdiv B (n+1) at h
  omega

private theorem scheme_mem_state {n P s : ℕ}
    (h : OrderedScheme (chosen p hp D hD hdiv B) n P s) :
    (P,s) ∈ (states p hp D hD hdiv B n).pairs := by
  induction h with
  | start n =>
      change (1,chosen p hp D hD hdiv B n) ∈
        NextPairs (states p hp D hD hdiv B n).pairs (chosen p hp D hD hdiv B n)
      exact nextPairs_start _ _
  | skip h ih =>
      change _ ∈ NextPairs (states p hp D hD hdiv B _).pairs (chosen p hp D hD hdiv B _)
      exact nextPairs_skip ih
  | extend h ih =>
      change _ ∈ NextPairs (states p hp D hD hdiv B _).pairs (chosen p hp D hD hdiv B _)
      exact nextPairs_extend ih
  | newBlock h ih =>
      change _ ∈ NextPairs (states p hp D hD hdiv B _).pairs (chosen p hp D hD hdiv B _)
      exact nextPairs_newBlock ih

include hp hD hdiv

/-- A free additive idempotent with multiplicative sections for each member
of `D` yields one increasing infinite ordered-products-of-sums scheme in `D`.
The whole pattern is synchronized, not merely separate FS and FP sets. -/
theorem idempotent_ordered_scheme_sequence :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i) ∧
      ∀ n P s, OrderedScheme a n P s → P*s ∈ D := by
  let a := chosen p hp D hD hdiv B
  refine ⟨a, chosen_strictMono p hp D hD hdiv B,
    chosen_large p hp D hD hdiv B, ?_⟩
  intro n P s h
  have hm := scheme_mem_state p hp D hD hdiv B h
  exact ((states p hp D hD hdiv B n).good (P,s) hm).1

/-- The preceding theorem in the conventional ordered-block formulation. -/
theorem idempotent_ordered_blocks_sequence :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i) ∧
      ∀ L : List (Finset ℕ), OrderedBlocks L → BlockValue a L ∈ D := by
  obtain ⟨a, ha, hlarge, hscheme⟩ :=
    idempotent_ordered_scheme_sequence p hp D hD hdiv B
  refine ⟨a, ha, hlarge, ?_⟩
  intro L hL
  obtain ⟨n, P, s, h, hv⟩ := orderedBlocks_has_scheme a L hL.1 hL.2.1 hL.2.2
  rw [← hv]
  exact hscheme n P s h

end Sequence

/-- A finite-family, infinite ordered-products-of-sums dichotomy.  Either
one almost-closed set contains every ordered block value or their union
contains none of them.  The same increasing generators can be chosen above a
threshold and divisible by a prescribed positive integer. -/
theorem finite_almost_closed_ordered_dichotomy {ι : Type*} [Finite ι]
    (C : ι → Set ℕ) (hC : ∀ i, AlmostMulClosed (C i))
    (M B : ℕ) (hM : 0 < M) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ((∃ j, ∀ L : List (Finset ℕ), OrderedBlocks L → BlockValue a L ∈ C j) ∨
        (∀ L : List (Finset ℕ), OrderedBlocks L →
          ∀ j, BlockValue a L ∉ C j)) := by
  classical
  by_cases hcase : ∃ (j : ι) (p : Ultrafilter ℕ), FreeAddIdem p ∧ C j ∈ p
  · obtain ⟨j, p, hp, hmem⟩ := hcase
    let D : Set ℕ := {n | n ∈ C j ∧ 0 < n ∧ M ∣ n}
    have hpos : ∀ᶠ n in (p : Filter ℕ), 0 < n :=
      (eventually_gt_atTop 0).filter_mono hp.2
    have hMmem : {n : ℕ | M ∣ n} ∈ p := add_idem_dvd p hp.1 M hM
    have hD : D ∈ p := by
      filter_upwards [hmem, hpos, hMmem] with n hn hnp hnM
      exact ⟨hn, hnp, hnM⟩
    have hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p := by
      intro x hx
      obtain ⟨N, hN⟩ := hC j x hx.1 hx.2.1
      have hlarge : ∀ᶠ y in (p : Filter ℕ), max N 0 < y :=
        (eventually_gt_atTop _).filter_mono hp.2
      filter_upwards [hmem, hlarge] with y hy hyl
      exact ⟨hN y hy (by omega), Nat.mul_pos hx.2.1 (by omega),
        dvd_mul_of_dvd_left hx.2.2 y⟩
    obtain ⟨a, ha, hab, hjoint⟩ :=
      idempotent_ordered_blocks_sequence p hp D hD hdiv B
    refine ⟨a, ha, ?_, Or.inl ⟨j, ?_⟩⟩
    · intro i
      have hsingle : a i ∈ D := by
        have h := hjoint [{i}] (by simp [OrderedBlocks])
        simpa [BlockValue] using h
      exact ⟨hab i, hsingle.2.2⟩
    · intro L hL
      exact (hjoint L hL).1
  · obtain ⟨p, hp⟩ := free_add_idem_exists
    have hnot (j : ι) (q : Ultrafilter ℕ) (hq : FreeAddIdem q) : C j ∉ q := by
      intro hm
      exact hcase ⟨j, q, hq, hm⟩
    have hall (q : Ultrafilter ℕ) (hq : FreeAddIdem q) :
        ∀ᶠ n in (q : Filter ℕ), ∀ j, n ∉ C j := by
      apply eventually_all.2
      intro j
      exact Ultrafilter.compl_mem_iff_notMem.mpr (hnot j q hq)
    let D : Set ℕ := {n | 0 < n ∧ M ∣ n ∧ ∀ j, n ∉ C j}
    have hpos : ∀ᶠ n in (p : Filter ℕ), 0 < n :=
      (eventually_gt_atTop 0).filter_mono hp.2
    have hMmem : {n : ℕ | M ∣ n} ∈ p := add_idem_dvd p hp.1 M hM
    have hD : D ∈ p := by
      filter_upwards [hpos, hMmem, hall p hp] with n hnp hnM hn
      exact ⟨hnp, hnM, hn⟩
    have hdiv : ∀ x ∈ D, {y : ℕ | x*y ∈ D} ∈ p := by
      intro x hx
      let q : Ultrafilter ℕ := p.map (fun y => x*y)
      have hq : FreeAddIdem q := dilation_free_add_idem x hx.1 p hp
      have hout : ∀ᶠ y in (p : Filter ℕ), ∀ j, x*y ∉ C j := by
        have h := hall q hq
        simpa [q, Ultrafilter.coe_map, eventually_map] using h
      filter_upwards [hpos, hout] with y hy hxy
      exact ⟨Nat.mul_pos hx.1 hy, dvd_mul_of_dvd_left hx.2.1 y, hxy⟩
    obtain ⟨a, ha, hab, hjoint⟩ :=
      idempotent_ordered_blocks_sequence p hp D hD hdiv B
    refine ⟨a, ha, ?_, Or.inr ?_⟩
    · intro i
      have hsingle : a i ∈ D := by
        have h := hjoint [{i}] (by simp [OrderedBlocks])
        simpa [BlockValue] using h
      exact ⟨hab i, hsingle.2.1⟩
    · intro L hL
      exact (hjoint L hL).2.2

/-- The ordered-block version for any coloring whose nonexceptional colors
are covered on a tail by finitely many almost-closed sets. -/
theorem finite_color_tail_cover_ordered {ι κ : Type*} [Finite ι]
    (color : ℕ → κ) (C : ι → Set ℕ) (label : ι → κ) (exception : κ)
    (M B : ℕ) (hM : 0 < M) (hC : ∀ i, AlmostMulClosed (C i))
    (hcolor : ∀ i n, B < n → n ∈ C i → color n = label i)
    (hout : ∀ n, B < n → (∀ i, n ∉ C i) → color n = exception) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ d : κ, ∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = d := by
  obtain ⟨a, ha, hlarge, hcases⟩ :=
    finite_almost_closed_ordered_dichotomy C hC M B hM
  refine ⟨a, ha, hlarge, ?_⟩
  rcases hcases with ⟨j, hj⟩ | hj
  · refine ⟨label j, ?_⟩
    intro L hL
    apply hcolor j _ (blockValue_large a B (fun i => (hlarge i).1) L hL)
    exact hj L hL
  · refine ⟨exception, ?_⟩
    intro L hL
    apply hout _ (blockValue_large a B (fun i => (hlarge i).1) L hL)
    exact hj L hL

private theorem fin2_other (a b : Fin 2) (h : a ≠ b) : a = b+1 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- If one color is a finite union of almost-closed sets on a tail, a single
infinite sequence has *all* its ordered products of sums in one color. -/
theorem two_color_tail_union_ordered {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (c : Fin 2) (C : ι → Set ℕ)
    (M B : ℕ) (hM : 0 < M) (hC : ∀ i, AlmostMulClosed (C i))
    (hcover : ∀ n, B < n → (color n = c ↔ ∃ i, n ∈ C i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ d : Fin 2, ∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = d := by
  apply finite_color_tail_cover_ordered color C (fun _ => c) (c+1) M B hM hC
  · intro i n hn hni
    exact (hcover n hn).2 ⟨i, hni⟩
  · intro n hn hnot
    apply fin2_other
    intro hc
    obtain ⟨i, hi⟩ := (hcover n hn).1 hc
    exact hnot i hi

/-- The ordered-block conclusion and the exact subtype-indexed finite-set
conclusion hold simultaneously, in one color, for every finite size. -/
theorem two_color_tail_union_ordered_exact {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (c : Fin 2) (C : ι → Set ℕ)
    (M B : ℕ) (hM : 0 < M) (hC : ∀ i, AlmostMulClosed (C i))
    (hcover : ∀ n, B < n → (color n = c ↔ ∃ i, n ∈ C i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, B < a i ∧ M ∣ a i) ∧
      ∃ d : Fin 2,
        (∀ L : List (Finset ℕ), OrderedBlocks L → color (BlockValue a L) = d) ∧
        ∀ m, ∃ A : Finset ℕ, A.card = m ∧ (∀ x ∈ A, B < x ∧ M ∣ x) ∧
          ∀ S : Finset A, S.Nonempty →
            color (∑ x ∈ S, (x : ℕ)) = d ∧ color (∏ x ∈ S, (x : ℕ)) = d := by
  obtain ⟨a, ha, hlarge, d, hblocks⟩ :=
    two_color_tail_union_ordered color c C M B hM hC hcover
  refine ⟨a, ha, hlarge, d, hblocks, ?_⟩
  intro m
  have hjoint (F : Finset ℕ) (hF : F.Nonempty) :
      color (∑ i ∈ F, a i) = d ∧ color (∏ i ∈ F, a i) = d := by
    apply ordered_blocks_imply_joint a {n | color n = d} ?_ F hF
    intro L hL
    exact hblocks L hL
  exact sequence_to_exact_spec color a ha.injective B M hlarge d hjoint m

/-- Any putative exact triple countercoloring defeats every finite
almost-closed cover of either color, even if the cover is only required on a
tail.  This is a necessary condition, not a counterexample. -/
theorem triple_failure_no_finite_tail_cover {ι : Type*} [Finite ι]
    (color : ℕ → Fin 2) (hfail : ¬ SpecTriple color) (c : Fin 2)
    (C : ι → Set ℕ) (B : ℕ) (hC : ∀ i, AlmostMulClosed (C i)) :
    ¬ (∀ n, B < n → (color n = c ↔ ∃ i, n ∈ C i)) := by
  intro hcover
  obtain ⟨a, ha, hlarge, d, hblocks, hall⟩ :=
    two_color_tail_union_ordered_exact color c C 1 B (by decide) hC hcover
  obtain ⟨A, hcard, _, hA⟩ := hall 3
  apply hfail
  exact ⟨A, by omega, d, hA⟩

#print axioms orderedBlocks_has_scheme
#print axioms triple_failure_no_finite_tail_cover
#print axioms ordered_blocks_imply_joint
#print axioms two_color_tail_union_ordered_exact
#print axioms finite_color_tail_cover_ordered
#print axioms two_color_tail_union_ordered
#print axioms finite_almost_closed_ordered_dichotomy
#print axioms idempotent_ordered_scheme_sequence
#print axioms idempotent_ordered_blocks_sequence

end TwoColor172OrderedNew
