import Mathlib

/-!
# Finite labelled ruler seeds under an annular exception budget

`fourParents` requires TWO actual marked times, not just different names for events in
a degenerating realization. The line labels need not give globally injective coefficients.
`ruler_seed_of_clocks` outputs an actual finite seed and a *rank-decreasing* finite
construction forest, on arbitrary label and event types. Neither field-coordinate
membership nor exact infinitesimal-rigidity is assumed.
-/

namespace Erdos101.RulerSeed

open Filter Asymptotics

universe u v w x

variable {I : Type u} {E : Type v} {M : Type w} {T : Type x}

/-- `rule l a b c d` means that `l` can be added using the four OLD parents in order. -/
abbrev Rule (I : Type*) := I → I → I → I → I → Prop

/-- Depth at most `n`; a seed may be cited even at a positive depth. -/
def generates (S : Finset I) (rule : Rule I) : ℕ → Set I
  | 0 => (S : Set I)
  | n + 1 => {i | i ∈ S ∨ ∃ a b c d, rule i a b c d ∧ a ∈ generates S rule n ∧
      b ∈ generates S rule n ∧ c ∈ generates S rule n ∧ d ∈ generates S rule n}

theorem generates_mono (S : Finset I) (rule : Rule I) : Monotone (generates S rule) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ hi => Or.inl hi
  | succ n ih =>
    intro i hi
    rcases hi with hi | ⟨a,b,c,d,h,ha,hb,hc,hd⟩
    · exact Or.inl hi
    · exact Or.inr ⟨a,b,c,d,h,ih ha,ih hb,ih hc,ih hd⟩

/-- The finitary four-parent closure, no transfinite iteration. -/
def Reached (S : Finset I) (rule : Rule I) (i : I) : Prop := ∃ n, i ∈ generates S rule n

theorem Reached.seed {S : Finset I} {rule : Rule I} {i : I} (hi : i ∈ S) : Reached S rule i :=
  ⟨0,hi⟩

theorem Reached.join {S : Finset I} {rule : Rule I} {i a b c d : I}
    (h : rule i a b c d) (ha : Reached S rule a) (hb : Reached S rule b)
    (hc : Reached S rule c) (hd : Reached S rule d) : Reached S rule i := by
  obtain ⟨na,ha⟩ := ha; obtain ⟨nb,hb⟩ := hb; obtain ⟨nc,hc⟩ := hc; obtain ⟨nd,hd⟩ := hd
  let k := na+nb+nc+nd
  refine ⟨k+1, Or.inr ⟨a,b,c,d,h,?_,?_,?_,?_⟩⟩
  · exact generates_mono S rule (show na ≤ k by dsimp [k]; omega) ha
  · exact generates_mono S rule (show nb ≤ k by dsimp [k]; omega) hb
  · exact generates_mono S rule (show nc ≤ k by dsimp [k]; omega) hc
  · exact generates_mono S rule (show nd ≤ k by dsimp [k]; omega) hd

/-- Induction on the labelled generated structure, even when no parent choices are fixed. -/
theorem Reached.induction_on {S : Finset I} {rule : Rule I} {i : I} (h : Reached S rule i)
    {P : I → Prop} (hs : ∀ j ∈ S, P j) (hj : ∀ j a b c d, rule j a b c d → P a → P b → P c → P d → P j) :
    P i := by
  obtain ⟨n,hi⟩ := h
  induction n generalizing i with
  | zero => exact hs i hi
  | succ n ih =>
    rcases hi with hi | ⟨a,b,c,d,hr,ha,hb,hc,hd⟩
    · exact hs i hi
    · exact hj i a b c d hr (ih ha) (ih hb) (ih hc) (ih hd)

/-- A single rank, valid simultaneously on the whole label type, certifies termination of
ALL chosen construction trees. This is stronger than mere coordinate membership. -/
def RulerRanks (S : Finset I) (rule : Rule I) (r : I → ℕ) : Prop :=
  (∀ i, i ∈ S ↔ r i = 0) ∧ ∀ i, i ∉ S → ∃ a b c d, rule i a b c d ∧
    r a < r i ∧ r b < r i ∧ r c < r i ∧ r d < r i

theorem exists_ranks {S : Finset I} {rule : Rule I} (h : ∀i, Reached S rule i) :
    ∃ r : I → ℕ, RulerRanks S rule r := by
  classical
  let r (i : I) := Nat.find (h i)
  have hs (i : I) : i ∈ generates S rule (r i) := Nat.find_spec (h i)
  have hmin (i : I) {n : ℕ} (hn : i ∈ generates S rule n) : r i ≤ n := Nat.find_min' (h i) hn
  refine ⟨r,?_,?_⟩
  · intro i
    constructor
    · intro hi
      exact Nat.eq_zero_of_le_zero (hmin i (n := 0) hi)
    · intro hi
      simpa only [hi, generates, Finset.mem_coe] using hs i
  · intro i hnot
    cases hri : r i with
    | zero => exact False.elim <| hnot (show i ∈ generates S rule 0 from hri ▸ hs i)
    | succ n =>
      obtain hi | ⟨a,b,c,d,hr,ha,hb,hc,hd⟩ := (show i ∈ generates S rule (n+1) from hri ▸ hs i)
      · exact (hnot hi).elim
      · exact ⟨a,b,c,d,hr,Nat.lt_succ_of_le (hmin a ha),
          Nat.lt_succ_of_le (hmin b hb),Nat.lt_succ_of_le (hmin c hc),
          Nat.lt_succ_of_le (hmin d hd)⟩

/-- Robust recovery of one label from a slab despite any list of at most N unknowns. -/
def robust (rule : Rule I) (S : Finset I) (N : ℕ) (i : I) : Prop :=
  ∀ U : Finset I, U ⊆ S → U.card ≤ N → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ∉ U ∧ b ∉ U ∧ c ∉ U ∧ d ∉ U ∧ rule i a b c d

/-- Abstract budget bootstrap. It is enough for each fixed label to be frequently robust,
including the labels that were exceptional in their own annulus. No monotonicity or covering
assumption on the slabs and no summability of the errors is needed. -/
theorem exists_seed_budget (rule : Rule I) (S B : ℕ → Finset I) (N : ℕ → ℕ)
    (hbudget : ∀ᶠ n in atTop, (∑ j ∈ Finset.range n, (B j).card) ≤ N n)
    (hnew : ∀ n, ∀ i ∈ S (n+1), i ∉ S n → i ∉ B n → robust rule (S n) (N n) i)
    (heach : ∀ i, ∃ᶠ n in atTop, robust rule (S n) (N n) i) :
    ∃ n, ∀i, Reached (S n) rule i := by
  classical
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hbudget
  let K := Reached (S n₀) rule
  let U (n : ℕ) := (S n).filter fun i => ¬K i
  have add (n : ℕ) (hbound : (U n).card ≤ N n) (i : I) (hr : robust rule (S n) (N n) i) : K i := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,ha',hb',hc',hd',h⟩ := hr (U n) (Finset.filter_subset _ _) hbound
    have hkk (i : I) (hi : i ∈ S n) (ho : i ∉ U n) : K i := by
      by_contra hbad
      exact ho (Finset.mem_filter.mpr ⟨hi,hbad⟩)
    exact Reached.join h (hkk a ha ha') (hkk b hb hb') (hkk c hc hc') (hkk d hd hd')
  have hsize : ∀ n ≥ n₀, (U n).card ≤ ∑ j ∈ Finset.range n, (B j).card := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base =>
      have hu : U n₀ = ∅ := by
        ext i
        simp only [U, K, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        exact Reached.seed
      simp [hu]
    | succ n hn ih =>
      have hsub : U (n+1) ⊆ U n ∪ B n := by
        intro i hi
        obtain ⟨hi,hnk⟩ := Finset.mem_filter.mp hi
        by_cases hold : i ∈ S n
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hold,hnk⟩)
        · by_cases hB : i ∈ B n
          · exact Finset.mem_union_right _ hB
          · exact (hnk <| add _ (ih.trans <| hn₀ n hn) _ (hnew n i hi hold hB)).elim
      rw [Finset.sum_range_succ]
      exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans (Nat.add_le_add_right ih _)
  refine ⟨n₀,fun i => ?_⟩
  obtain ⟨n,hn,hrobust⟩ := frequently_atTop.mp (heach i) n₀
  exact add n ((hsize n hn).trans (hn₀ n hn)) i hrobust

/-- A geometric sequence absorbs its preceding little-o exceptions. -/
theorem geometric_budget {B : ℕ → Finset I} {q c : ℝ} (hq : 1 < q) (hc : 0 < c)
    (hbad : (fun j => ((B j).card : ℝ)) =o[atTop] fun j => q^j) :
    ∀ᶠ n in atTop, (∑ j ∈ Finset.range n, (B j).card) ≤ ⌊c*q^n⌋₊ := by
  have eqs (n : ℕ) := @geom_sum_eq ℝ _ q (ne_of_gt hq) n
  have hq0 : 0 < q := by linarith
  have hdiv := sub_pos.mpr hq
  have hsum : (fun n => ∑ j ∈ Finset.range n, ((B j).card : ℝ)) =o[atTop] fun n => q^n := by
    refine (hbad.sum_range (fun i => pow_nonneg hq0.le i) ?_).trans_isBigO ?_
    · simp_rw [eqs,div_eq_mul_inv]
      exact ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_add (tendsto_const_nhds (x := -1)) |>.congr
        fun n => (sub_eq_add_neg _ _).symm).atTop_mul_const (inv_pos.mpr hdiv)
    · apply IsBigO.of_bound (q-1)⁻¹
      filter_upwards with n
      change ‖∑ i ∈ Finset.range n, q^i‖ ≤ (q-1)⁻¹ * ‖q^n‖
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg hq0.le i),
        Real.norm_of_nonneg (pow_nonneg hq0.le n), eqs, div_eq_mul_inv, mul_comm _ (q^n)]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hdiv.le)
  filter_upwards [isLittleO_iff.mp hsum hc] with n hn
  apply Nat.le_floor
  simpa only [Nat.cast_sum, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hq0.le n)] using hn

/-- An ACTUAL marked triple; slopes separated in a row, not globally within a slot. -/
structure Row (H : E → Set I) (m : I → M) (i a b : I) (e : E) : Prop where
  root : i ∈ H e
  left : a ∈ H e
  right : b ∈ H e
  sl : m i ≠ m a
  sr : m i ≠ m b
  lr : m a ≠ m b

/-- With physical `t`, this is nondegenerate dual intersection of two marked joins.
No uniform separation, precision, or distinctness away from the two rows is asserted. -/
def fourParents (H : E → Set I) (m : I → M) (t : E → T) : Rule I :=
  fun i a b c d => ∃ e f, t e ≠ t f ∧ Row H m i a b e ∧ Row H m i c d f

/-- In a capped input each pair of distinct labels occurs in at most one marked event.
For the limit, only pairs in different slope values require this property. -/
def linear (H : E → Set I) (m : I → M) : Prop := ∀ i a e f, m i ≠ m a →
  i ∈ H e → a ∈ H e → i ∈ H f → a ∈ H f → e = f

def oldHit (H : E → Set I) (m : I → M) (S : Finset I) (i : I) (e : E) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, Row H m i a b e

def TwoClocks (H : E → Set I) (m : I → M) (t : E → T) (S : Finset I) (N : ℕ) (i : I) : Prop :=
  ∃ A D : Finset E, N < A.card ∧ N < D.card ∧
    (∀ e ∈ A, oldHit H m S i e) ∧ (∀ f ∈ D, oldHit H m S i f) ∧ (∀ e ∈ A, ∀ f ∈ D, t e ≠ t f)

private lemma unspoiled {H : E → Set I} {m : I → M} (hlin : linear H m) {S U : Finset I}
    {i : I} {A : Finset E} (ha : U.card < A.card) (hA : ∀ e ∈ A, oldHit H m S i e) :
    ∃ e ∈ A, ∃ a ∈ S, ∃ b ∈ S, a ∉ U ∧ b ∉ U ∧ Row H m i a b e := by
  classical
  by_contra! h
  have bad (e : A) : ∃ v : U, m i ≠ m v.val ∧ i ∈ H e.val ∧ v.val ∈ H e.val := by
    obtain ⟨a,ha,b,hb,hw⟩ := hA e.val e.property
    by_cases hau : a ∈ U
    · exact ⟨⟨a,hau⟩,hw.sl,hw.root,hw.left⟩
    · by_cases hbu : b ∈ U
      · exact ⟨⟨b,hbu⟩,hw.sr,hw.root,hw.right⟩
      · exact (h e.val e.property a ha b hb hau hbu hw).elim
  choose v hv using bad
  have inj : Function.Injective v := by
    intro e f hef
    apply Subtype.ext
    exact hlin _ _ _ _ (hv e).1 (hv e).2.1 (hv e).2.2 (hv f).2.1 (hef ▸ (hv f).2.2)
  have := Fintype.card_le_of_injective v inj
  exact (not_le_of_gt ha) (by simpa using this)

theorem TwoClocks.robust {H : E → Set I} {m : I → M} {t : E → T} (hlin : linear H m)
    {S : Finset I} {N : ℕ} {i : I} (h : TwoClocks H m t S N i) :
    robust (fourParents H m t) S N i := by
  intro U _ hU
  obtain ⟨A,D,hA,hD,ha,hd,ht⟩ := h
  obtain ⟨e,he,a,ha,b,hb,ha',hb',hr⟩ := unspoiled hlin (hU.trans_lt hA) ha
  obtain ⟨f,hf,c,hc,d,hd,hc',hd',hs⟩ := unspoiled hlin (hU.trans_lt hD) hd
  exact ⟨a,ha,b,hb,c,hc,d,hd,ha',hb',hc',hd',e,f,ht e he f hf,hr,hs⟩

/-- Main f113 slab endpoint: all but a little-o exceptional set of each new shell has two
many-hit clocks against the preceding slab, and every fixed label does so frequently. All
labels then have a finite marked, nondegenerate ruler derivation from one finite slab. -/
theorem ruler_seed_of_clocks (H : E → Set I) (m : I → M) (t : E → T) (hlin : linear H m)
    (S B : ℕ → Finset I) {q c : ℝ} (hq : 1 < q) (hc : 0 < c)
    (hbad : (fun j => ((B j).card : ℝ)) =o[atTop] fun j => q^j)
    (hnew : ∀ j, ∀ i ∈ S (j+1), i ∉ S j → i ∉ B j → TwoClocks H m t (S j) ⌊c*q^j⌋₊ i)
    (heach : ∀ i, ∃ᶠ j in atTop, TwoClocks H m t (S j) ⌊c*q^j⌋₊ i) :
    ∃ n, (∀ i, Reached (S n) (fourParents H m t) i) ∧ ∃ r : I → ℕ, RulerRanks (S n) (fourParents H m t) r := by
  have ⟨n,hn⟩ := exists_seed_budget (fourParents H m t) S B _ (geometric_budget hq hc hbad)
    (fun j i hi hi' hb => (hnew j i hi hi' hb).robust hlin)
    (fun i => (heach i).mono fun _ h => h.robust hlin)
  exact ⟨n,hn,exists_ranks hn⟩

end Erdos101.RulerSeed
