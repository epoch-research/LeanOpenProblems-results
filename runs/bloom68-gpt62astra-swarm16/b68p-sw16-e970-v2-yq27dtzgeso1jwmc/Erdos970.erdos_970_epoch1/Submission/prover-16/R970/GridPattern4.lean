import Mathlib

/-!
# Counting repeated indices in a sampled grid

An index table `I : α → Fin r → Fin n` specifies the sample index on each axis
for each replica. A replica is good if at least two of its axes have indices
unique to that replica. All the counts are for ordered tables (sampling with
replacement).
-/

namespace Erdos970.Grid4

open Finset

variable {α : Type*} {r n : ℕ}

/-- The index in this slot occurs nowhere else on the same axis. -/
def uniqueAt (I : α → Fin r → Fin n) (a : α) (l : Fin r) : Prop :=
  ∀ l', I a l' = I a l → l' = l

/-- The axes on which replica `l` has a unique index. -/
noncomputable def uniqueAxes [Fintype α] (I : α → Fin r → Fin n) (l : Fin r) : Finset α := by
  classical
  exact univ.filter fun a => uniqueAt I a l

@[simp] theorem mem_uniqueAxes [Fintype α] {I : α → Fin r → Fin n} {a : α} {l : Fin r} :
    a ∈ uniqueAxes I l ↔ uniqueAt I a l := by classical simp [uniqueAxes]

/-- A good replica has an index unique to it on at least two distinct axes. -/
def good [Fintype α] (I : α → Fin r → Fin n) (l : Fin r) : Prop :=
  2 ≤ (uniqueAxes I l).card

/-- Witness form of goodness, for selecting the two axes. -/
theorem good_iff_exists [Fintype α] {I : α → Fin r → Fin n} {l : Fin r} :
    good I l ↔ ∃ a b, uniqueAt I a l ∧ uniqueAt I b l ∧ a ≠ b := by
  change 1 < (uniqueAxes I l).card ↔ _
  simp only [one_lt_card_iff, mem_uniqueAxes]

/-- The set of good replicas in an index table. -/
noncomputable def goodReplicas [Fintype α] (I : α → Fin r → Fin n) : Finset (Fin r) := by
  classical
  exact univ.filter (good I)

@[simp] theorem mem_goodReplicas [Fintype α] {I : α → Fin r → Fin n} {l : Fin r} :
    l ∈ goodReplicas I ↔ good I l := by classical simp [goodReplicas]

/-- Out of `j+j` replicas, strictly fewer than `j` are good. -/
noncomputable def badTables (α : Type*) [Fintype α] (j n : ℕ) :
    Finset (α → Fin (j+j) → Fin n) := by
  classical
  exact univ.filter fun I => (goodReplicas I).card < j

@[simp] theorem mem_badTables [Fintype α] {j : ℕ} {I : α → Fin (j+j) → Fin n} :
    I ∈ badTables α j n ↔ (goodReplicas I).card < j := by classical simp [badTables]

/-- The uniform probability of a bad index table (`0 < n` in the estimates). -/
noncomputable def badProbability (α : Type*) [Fintype α] (j n : ℕ) : ℝ :=
  ((badTables α j n).card : ℝ) / (n : ℝ) ^ ((j+j) * Fintype.card α)

/-- Choose one representative for each *value* occurring on each axis. -/
noncomputable def representative (I : α → Fin r → Fin n) (a : α) (l : Fin r) : Fin r :=
  Set.rangeSplitting (I a) (Set.rangeFactorization (I a) l)

private theorem representative_spec (I : α → Fin r → Fin n) (a : α) (l : Fin r) :
    I a (representative I a l) = I a l := Set.apply_rangeSplitting _ _

private theorem representative_congr {I : α → Fin r → Fin n} {a : α} {l l' : Fin r}
    (h : I a l = I a l') : representative I a l = representative I a l' :=
  congrArg (Set.rangeSplitting (I a)) (Subtype.ext h)

/-- The slots counted with multiplicity *beyond* one copy per distinct value. -/
noncomputable def repeatedSlots [Fintype α] (I : α → Fin r → Fin n) : Finset (α × Fin r) := by
  classical
  exact univ.filter fun p => representative I p.1 p.2 ≠ p.2

@[simp] theorem mem_repeatedSlots [Fintype α] {I : α → Fin r → Fin n} {p : α × Fin r} :
    p ∈ repeatedSlots I ↔ representative I p.1 p.2 ≠ p.2 := by classical simp [repeatedSlots]

private theorem representative_not_repeated [Fintype α] (I : α → Fin r → Fin n) (a : α)
    (l : Fin r) : (a, representative I a l) ∉ repeatedSlots I := by
  exact fun h => (mem_repeatedSlots.mp h) (representative_congr (representative_spec I a l))

private noncomputable def nonsingletons [Fintype α] (I : α → Fin r → Fin n) :
    Finset (α × Fin r) := by
  classical
  exact univ.filter fun p => ¬uniqueAt I p.1 p.2

/-- Each bad replica contributes at least `card α - 1` nonsingleton slots. -/
private theorem nonsingletons_lower [Fintype α] (I : α → Fin r → Fin n) :
    (r - (goodReplicas I).card) * (Fintype.card α - 1) ≤ (nonsingletons I).card := by
  classical
  let B := (goodReplicas I)ᶜ
  let A := fun l : Fin r => univ.filter fun a => ¬uniqueAt I a l
  calc
    _ = ∑ _l ∈ B, (Fintype.card α - 1) := by simp [B, card_compl]
    _ ≤ ∑ l ∈ B, (A l).card := by
      refine sum_le_sum fun l hl => ?_
      have h : ¬good I l := by simpa [B] using hl
      change ¬2 ≤ (uniqueAxes I l).card at h
      have hs := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => uniqueAt I a l)
      change (uniqueAxes I l).card + (A l).card = _ at hs
      rw [card_univ] at hs
      omega
    _ ≤ ∑ l : Fin r, (A l).card := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [A, nonsingletons, card_filter, Fintype.sum_prod_type_right]

/-- Every nonsingleton is either a repeated slot or the representative of a
repeated slot; no occurrence is charged more than twice. -/
private theorem nonsingletons_upper [Fintype α] (I : α → Fin r → Fin n) :
    (nonsingletons I).card ≤ 2 * (repeatedSlots I).card := by
  classical
  let head := fun p : α × Fin r => (p.1, representative I p.1 p.2)
  have hs : nonsingletons I ⊆ repeatedSlots I ∪ (repeatedSlots I).image head := by
    rintro ⟨a, l⟩ hp
    by_cases hl : representative I a l = l
    · have hn : ¬uniqueAt I a l := (mem_filter.mp hp).2
      unfold uniqueAt at hn
      push Not at hn
      obtain ⟨l', he, hne⟩ := hn
      have hrep : representative I a l' = l := (representative_congr he).trans hl
      refine mem_union_right _ (mem_image.mpr ⟨(a, l'), mem_repeatedSlots.mpr ?_, ?_⟩)
      · exact hrep ▸ hne.symm
      · simp [head, hrep]
    · exact mem_union_left _ (mem_repeatedSlots.mpr hl)
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ (repeatedSlots I).card + ((repeatedSlots I).image head).card := card_union_le ..
    _ ≤ (repeatedSlots I).card + (repeatedSlots I).card := Nat.add_le_add_left card_image_le _
    _ = _ := (two_mul _).symm

/-- The deterministic repetition certificate, valid for any number of replicas. -/
theorem le_twice_card_repeatedSlots [Fintype α] (I : α → Fin r → Fin n) :
    (r - (goodReplicas I).card) * (Fintype.card α - 1) ≤ 2 * (repeatedSlots I).card :=
  (nonsingletons_lower I).trans (nonsingletons_upper I)

/-- Tables in which every slot of a prescribed mask is a nonrepresentative. -/
private noncomputable def tablesRepeating [Fintype α] (n : ℕ) (S : Finset (α × Fin r)) :
    Finset (α → Fin r → Fin n) := by
  classical
  exact univ.filter fun I => S ⊆ repeatedSlots I

/-- For marked slots we need only the replica pointer to a representative;
for unmarked slots we store the index itself. Every pointer lands off the mask. -/
private theorem card_tablesRepeating_le [Fintype α] (S : Finset (α × Fin r)) :
    (tablesRepeating n S).card ≤ r ^ S.card * n ^ (r * Fintype.card α - S.card) := by
  classical
  let code : ↥(tablesRepeating n S) → (S → Fin r) × (↥(Sᶜ) → Fin n) :=
    fun I => (fun p => representative I.val p.val.1 p.val.2, fun p => I.val p.val.1 p.val.2)
  have hinj : Function.Injective code := by
    intro I J he
    have hw (p : S) : representative I.val p.val.1 p.val.2 = representative J.val p.val.1 p.val.2 :=
      congrFun (congrArg Prod.fst he) p
    have hu (p : ↥(Sᶜ)) : I.val p.val.1 p.val.2 = J.val p.val.1 p.val.2 :=
      congrFun (congrArg Prod.snd he) p
    have hSI : S ⊆ repeatedSlots I.val := (mem_filter.mp I.property).2
    apply Subtype.ext
    funext a l
    by_cases hp : (a, l) ∈ S
    · have hr : (a, representative I.val a l) ∈ Sᶜ :=
        mem_compl.mpr fun h => representative_not_repeated I.val a l (hSI h)
      calc
        I.val a l = I.val a (representative I.val a l) := (representative_spec I.val a l).symm
        _ = J.val a (representative I.val a l) := hu ⟨_, hr⟩
        _ = J.val a (representative J.val a l) := congrArg (J.val a) (hw ⟨_, hp⟩)
        _ = J.val a l := representative_spec J.val a l
    · exact hu ⟨(a, l), mem_compl.mpr hp⟩
  simpa [Fintype.card_fun, card_compl, Nat.mul_comm (Fintype.card α) r] using
    Fintype.card_le_of_injective code hinj

/-- A binomial counting bound. We may mark any `k` up to the ceiling of
`j * (card α - 1) / 2`; only the marked slots need replica pointers. -/
theorem card_badTables_le_choose (α : Type*) [Fintype α] (j n k : ℕ)
    (hk : k ≤ (j * (Fintype.card α - 1) + 1) / 2) :
    (badTables α j n).card ≤ ((j+j) * Fintype.card α).choose k *
      ((j+j)^k * n^((j+j) * Fintype.card α - k)) := by
  classical
  let masks := (univ : Finset (α × Fin (j+j))).powersetCard k
  have hsub : badTables α j n ⊆ masks.biUnion (tablesRepeating n) := by
    intro I hI
    have hgood := mem_badTables.mp hI
    have hj : j ≤ j+j - (goodReplicas I).card := by omega
    have h := (Nat.mul_le_mul_right (Fintype.card α - 1) hj).trans (le_twice_card_repeatedSlots I)
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show k ≤ (repeatedSlots I).card by omega)
    exact mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
      mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ masks.card * ((j+j)^k * n^((j+j) * Fintype.card α - k)) := by
      apply card_biUnion_le_card_mul
      intro S hS
      have hs : S.card = k := (mem_powersetCard.mp hS).2
      simpa only [hs] using card_tablesRepeating_le (n := n) S
    _ = _ := by simp [masks, card_powersetCard, Nat.mul_comm (Fintype.card α) (j+j)]

/-- Exact denominator: all ordered tables are counted, including collisions. -/
theorem card_tables (α : Type*) [Fintype α] [DecidableEq α] (r n : ℕ) :
    Fintype.card (α → Fin r → Fin n) = n ^ (r * Fintype.card α) := by
  simp [pow_mul]

/-- Equivalent normalization as the cardinal of an event subtype divided by the
cardinal of the full table type. -/
theorem badProbability_eq_card_div (α : Type*) [Fintype α] [DecidableEq α] (j n : ℕ) :
    badProbability α j n =
      (Fintype.card {I : α → Fin (j+j) → Fin n // (goodReplicas I).card < j} : ℝ) /
        (Fintype.card (α → Fin (j+j) → Fin n) : ℝ) := by
  rw [Fintype.card_of_subtype (badTables α j n) (fun _ => mem_badTables), card_tables,
    Nat.cast_pow, badProbability]

/-- Equivalent normalization by a sum of real indicators. -/
theorem badProbability_eq_indicatorSum (α : Type*) [Fintype α] [DecidableEq α] (j n : ℕ) :
    badProbability α j n =
      (∑ I : α → Fin (j+j) → Fin n, if (goodReplicas I).card < j then (1 : ℝ) else 0) /
        (n : ℝ)^((j+j) * Fintype.card α) := by
  have h : univ.filter (fun I : α → Fin (j+j) → Fin n => (goodReplicas I).card < j) =
      badTables α j n := by ext; simp
  rw [sum_boole, h, badProbability]

/-- The normalized binomial bound, with an integer exponent chosen by the caller. -/
theorem badProbability_le_choose (α : Type*) [Fintype α] (j n k : ℕ) (hn : 0 < n)
    (hk : k ≤ (j * (Fintype.card α - 1) + 1) / 2) :
    badProbability α j n ≤ (((j+j) * Fintype.card α).choose k : ℝ) *
      (((j+j : ℕ) : ℝ) / n)^k := by
  let N := (j+j) * Fintype.card α
  have hkN : k ≤ N := by
    have h : j * (Fintype.card α - 1) ≤ N :=
      Nat.mul_le_mul (by omega : j ≤ j+j) (Nat.sub_le _ _)
    omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ((badTables α j n).card : ℝ) ≤ (N.choose k : ℝ) *
      (((j+j : ℕ) : ℝ)^k * (n : ℝ)^(N-k)) := by
    exact_mod_cast card_badTables_le_choose α j n k hk
  unfold badProbability
  apply (div_le_iff₀ (pow_pos hn' _)).mpr
  calc
    _ ≤ _ := hc
    _ = ((N.choose k : ℝ) * (((j+j : ℕ) : ℝ)/n)^k) * ((n : ℝ)^k * (n : ℝ)^(N-k)) := by
      rw [div_pow]
      field_simp
    _ = _ := by rw [← pow_add, show k + (N-k) = N by omega]

/-- Probability of the bad event is at most one (also when `j = 0` or `α` is empty). -/
theorem badProbability_le_one (α : Type*) [Fintype α] (j n : ℕ) (hn : 0 < n) :
    badProbability α j n ≤ 1 := by
  simpa using badProbability_le_choose α j n 0 hn (Nat.zero_le _)

/-- Bad-table probability for `j+j` replicas on arbitrary finite axes. The
exponent is real, so no factor is lost to rounding even when `j*(s-1)` is odd.
The predecessor `s - 1` is taken in `ℕ`, allowing empty axes. -/
theorem badProbability_le (α : Type*) [Fintype α] (j n : ℕ) (hn : 0 < n) :
    badProbability α j n ≤ (2 : ℝ)^((j+j) * Fintype.card α) *
      (((j+j : ℕ) : ℝ)/n)^((j : ℝ) * ((Fintype.card α - 1 : ℕ) : ℝ) / 2) := by
  let s := Fintype.card α
  let r := j+j
  let k := (j * (s-1) + 1) / 2
  let q : ℝ := (r : ℝ)/n
  let e : ℝ := (j : ℝ) * ((s-1 : ℕ) : ℝ) / 2
  have he0 : 0 ≤ e := by positivity
  have hq0 : 0 ≤ q := by positivity
  change badProbability α j n ≤ (2 : ℝ)^(r*s) * q^e
  by_cases hq : q ≤ 1
  · have he : e ≤ (k : ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact_mod_cast (show j * (s-1) ≤ k*2 by dsimp [k]; omega)
    have hpow : q^k ≤ q^e := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge' hq0 hq he0 he
    have hchoose : ((r*s).choose k : ℝ) ≤ (2 : ℝ)^(r*s) := by
      exact_mod_cast Nat.choose_le_two_pow (r*s) k
    exact (badProbability_le_choose α j n k hn le_rfl).trans
      (mul_le_mul hchoose hpow (pow_nonneg hq0 _) (by positivity))
  · exact (badProbability_le_one α j n hn).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2^(r*s))
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge hq)) he0))

end Erdos970.Grid4
