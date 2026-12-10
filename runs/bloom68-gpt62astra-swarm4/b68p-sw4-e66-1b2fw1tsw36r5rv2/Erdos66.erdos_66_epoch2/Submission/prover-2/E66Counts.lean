import Submission.E66Certificate
import Submission.E66Product

/-! Deterministic bookkeeping for the final independent thinning. -/
noncomputable section
open Finset E66Product AdditiveCombinatorics
namespace E66Certificate

abbrev Coins := ℕ → Bool

/-- The actual retained sites for a given table of key coins. -/
def retained (h : Host) (ω : Coins) : Set ℕ := {a | a ∈ h.carrier ∧ ω (h.key a) = true}

/-- Number (as a real) of successful queries in an indexed family. This also counts repeated
queries with their correct multiplicity if the family is not a matching. -/
def score (h : Host) (n : ℕ) (s : Finset ℕ) (ω : Coins) : ℝ :=
  ∑ a ∈ s, keyQuery (h.key a) (h.key (n-a)) ω

lemma score_nonneg (h : Host) (n : ℕ) (s : Finset ℕ) (ω : Coins) : 0 ≤ score h n s ω :=
  sum_nonneg fun _ _ ↦ (keyQuery_mem_Icc _ _ ω).1

lemma score_le_card (h : Host) (n : ℕ) (s : Finset ℕ) (ω : Coins) : score h n s ω ≤ s.card := by
  calc
    _ ≤ ∑ _a ∈ s, (1:ℝ) := sum_le_sum fun _ _ ↦ (keyQuery_mem_Icc _ _ ω).2
    _ = _ := by simp

lemma score_mono (h : Host) (n : ℕ) {s r : Finset ℕ} (hs : s ⊆ r) (ω : Coins) :
    score h n s ω ≤ score h n r ω :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ (keyQuery_mem_Icc _ _ ω).1

lemma score_union_le (h : Host) (n : ℕ) (s r : Finset ℕ) (ω : Coins) :
    score h n (s ∪ r) ω ≤ score h n s ω + score h n r ω := by
  have hsum : score h n (s ∪ r) ω + score h n (s ∩ r) ω = score h n s ω + score h n r ω :=
    sum_union_inter
  linarith [score_nonneg h n (s ∩ r) ω]

/-- The diagonal has at most one representation; reversing the two sites bijects the two strict
orderings. Formulated directly for the certificate's choice of smaller-endpoint indexing. -/
lemma pool_vs_sumRep (h : Host) (n : ℕ) :
    2 * (h.pool n).card ≤ sumRep h.carrier n ∧
    sumRep h.carrier n ≤ 2 * (h.pool n).card + 1 := by
  classical
  let r := (range (n+1)).filter fun a ↦ a ∈ h.carrier ∧ n-a ∈ h.carrier
  have hr : sumRep h.carrier n = r.card := by
    rw [sumRep_def, Finset.Nat.antidiagonal_eq_map, filter_map, card_map]
    congr 1
  let lo := r.filter fun a ↦ a < n-a
  let hi := r.filter fun a ↦ n-a < a
  let eq := r.filter fun a ↦ a = n-a
  have hpool : h.pool n = lo := by ext a; simp [Host.pool, lo, r]; tauto
  have hflip (a : ℕ) (ha : a ∈ r) : n-a ∈ r ∧ n-(n-a) = a := by
    obtain ⟨han, h₁, h₂⟩ := mem_filter.mp ha
    have ha' : a ≤ n := by have := mem_range.mp han; omega
    have hsub : n-(n-a) = a := by omega
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), h₂, by simpa only [hsub] using h₁⟩, hsub⟩
  have hcard : lo.card = hi.card := by
    apply card_nbij' (fun a ↦ n-a) (fun a ↦ n-a)
    · intro a ha
      obtain ⟨ha, hal⟩ := mem_filter.mp ha
      obtain ⟨h1, h2⟩ := hflip a ha
      exact mem_filter.mpr ⟨h1, by dsimp; simpa only [h2] using hal⟩
    · intro a ha
      obtain ⟨ha, hal⟩ := mem_filter.mp ha
      obtain ⟨h1, h2⟩ := hflip a ha
      exact mem_filter.mpr ⟨h1, by dsimp; simpa only [h2] using hal⟩
    · exact fun a ha ↦ (hflip a (mem_filter.mp ha).1).2
    · exact fun a ha ↦ (hflip a (mem_filter.mp ha).1).2
  have hdiag : eq.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha', ha⟩ := mem_filter.mp ha
    obtain ⟨hb', hb⟩ := mem_filter.mp hb
    have := mem_range.mp (mem_filter.mp ha').1
    have := mem_range.mp (mem_filter.mp hb').1
    omega
  let tail := r.filter fun a ↦ ¬ a < n-a
  have h₁ : lo.card + tail.card = r.card := card_filter_add_card_filter_not _
  have h₂ := card_filter_add_card_filter_not (s := tail) (fun a ↦ n-a < a)
  have hpos : tail.filter (fun a ↦ n-a < a) = hi := by
    ext a
    constructor
    · intro ha; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
    · intro ha; obtain ⟨ha, hx⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, by omega⟩, hx⟩
  have hzero : tail.filter (fun a ↦ ¬ n-a < a) = eq := by
    ext a
    constructor
    · intro ha
      obtain ⟨h1, h2⟩ := mem_filter.mp ha
      obtain ⟨h3, h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨h3, by omega⟩
    · intro ha; obtain ⟨ha, hx⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, by omega⟩, by omega⟩
  rw [hpos, hzero] at h₂
  rw [hr, hpool]; omega

lemma score_pool_eq (h : Host) (ω : Coins) (n : ℕ) : score h n (h.pool n) ω =
    (({h with carrier := retained h ω}.pool n).card : ℝ) := by
  classical
  let alive := fun a ↦ ω (h.key a) = true ∧ ω (h.key (n-a)) = true
  have heq : {h with carrier := retained h ω}.pool n = (h.pool n).filter alive := by
    ext a
    change (_ ∈ filter _ _) ↔ (_ ∈ filter _ _)
    rw [mem_filter, mem_filter]
    change (a ∈ range (n+1) ∧ a < n-a ∧ (a ∈ h.carrier ∧ ω (h.key a) = true) ∧
      n-a ∈ h.carrier ∧ ω (h.key (n-a)) = true) ↔ a ∈ h.pool n ∧ alive a
    simp only [Host.pool, mem_filter, alive]; tauto
  rw [heq, card_filter]
  unfold score
  push_cast
  apply sum_congr rfl
  intro a _
  dsimp only [keyQuery, keyBit, alive]
  cases ω (h.key a) <;> cases ω (h.key (n-a)) <;> norm_num

/-- Deterministic bounds valid for covers, even if the two bad families intersect one another,
contain extra records outside the pool, or overlap the good family. -/
theorem score_sandwich (h : Host) (P : Parts h) (n : ℕ) (ω : Coins) :
    2 * score h n (P.good n) ω ≤ (sumRep (retained h ω) n : ℝ) ∧
    (sumRep (retained h ω) n : ℝ) ≤
      2 * (score h n (P.good n) ω + score h n (P.bad 0 n) ω +
        score h n (P.bad 1 n) ω + (P.rare n).card) + 1 := by
  have H := pool_vs_sumRep {h with carrier := retained h ω} n
  have h₁ : 2 * score h n (h.pool n) ω ≤ (sumRep (retained h ω) n : ℝ) := by
    rw [score_pool_eq]; exact_mod_cast H.1
  have h₂ : (sumRep (retained h ω) n : ℝ) ≤ 2 * score h n (h.pool n) ω + 1 := by
    rw [score_pool_eq]; exact_mod_cast H.2
  have hsub := score_mono h n (P.cover n) ω
  have hcov := score_union_le h n (P.good n ∪ P.bad 0 n ∪ P.bad 1 n) (P.rare n) ω
  have hbad := score_union_le h n (P.good n ∪ P.bad 0 n) (P.bad 1 n) ω
  have hgood := score_union_le h n (P.good n) (P.bad 0 n) ω
  constructor
  · linarith [score_mono h n (P.good_sub n) ω]
  · linarith [score_le_card h n (P.rare n) ω]

end E66Certificate
