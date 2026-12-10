import Submission.BankDefs
import Submission.SafeBanksReach

/-!
# Simultaneous safe banks for the coarse zones

Sample the union of the fixed layer tests for all parts of `P`, together with
the links indexed by all ordered pairs of parts. The tests and the sampled
edges are measured in `H`; the coarse graph, hence the zones, still use `G`.
`EG184.exists_safe_banks` gives one threshold uniform in these data.
-/

open Filter Finset SimpleGraph

namespace EG184
namespace SafeBanks

private lemma eventually_mul_rpow_lt (c : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a < (n : ℝ) ^ b := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_gt_atTop c] with n hn hc
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ < (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hn₀ _)
    _ = _ := by rw [← Real.rpow_add hn₀, sub_add_cancel]

/-- The smallest layer test is above the sampler's cutoff, and even a half-rate
sample of it is large enough for the required degree and reachability tests. -/
private lemma sampling_budgets : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
    (n : ℝ) ^ (0.05 : ℝ) ≤ (n : ℝ) ^ (0.998 : ℝ) / 2 ∧
    (n : ℝ) ^ (0.985 : ℝ) ≤ Sampling.rate n / 2 * ((n : ℝ) ^ (0.998 : ℝ) / 2) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mul_rpow_lt 2 (by norm_num : (0.05 : ℝ) < 0.998),
    eventually_mul_rpow_lt 4 (by norm_num : (0.985 : ℝ) < 0.988)] with n hn hsize hhit
  have he : Sampling.rate n * (n : ℝ) ^ (0.998 : ℝ) = (n : ℝ) ^ (0.988 : ℝ) := by
    rw [Sampling.rate, ← Real.rpow_add (Nat.cast_pos.mpr hn)]; norm_num
  exact ⟨hn, by linarith only [hsize], by linarith only [he, hhit]⟩

open Classical in
private lemma test_large {V : Type*} [Fintype V] {H : SimpleGraph V} {P : Finpartition (univ : Finset V)}
    {n k : ℝ} (hn : 1 ≤ n) (hP : IsClusterPartition H P k (n ^ (0.999 : ℝ)) (n ^ (0.999 : ℝ)))
    {C S : Finset V} (hC : C ∈ P.parts) (hCn : (C.card : ℝ) ≤ n) (hS : S ∈ Layers.family H C) :
    n ^ (0.998 : ℝ) / 2 ≤ (S.card : ℝ) := by
  have hn₀ := zero_lt_one.trans_le hn
  rcases Layers.family_large H C hCn (Real.rpow_nonneg hn₀.le _) (hP.expands C hC) (hP.degree C hC) hS with h | h
  · have hle := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (0.998 : ℝ) ≤ 0.999)
    linarith only [hle, h, Real.rpow_nonneg hn₀.le (0.998 : ℝ)]
  · have he : n ^ (0.999 : ℝ) * n ^ (0.999 : ℝ) = n ^ (0.998 : ℝ) * n := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add_one hn₀.ne']; norm_num
    simpa only [he, mul_div_mul_right _ _ hn₀.ne'] using h

open Classical in
/-- The two banks meet every fixed layer test and retain the required capacity
on every coarse link. No bound on the parameter `k` is needed: every part is
nonempty, so there are at most `n` parts. -/
theorem exists_cluster_hits.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V], Fintype.card V ≤ n →
      ∀ (G H : SimpleGraph V) [DecidableRel H.Adj] (P : Finpartition (univ : Finset V)) {k : ℝ},
      IsClusterPartition H P k ((n : ℝ) ^ (0.999 : ℝ)) ((n : ℝ) ^ (0.999 : ℝ)) →
      (∀ C E : ↥P.parts, (coarse G P n).Adj C E →
        (n : ℝ) ^ (1.25 : ℝ) ≤ Sampling.linkEdges (bankLink H C.val E.val) univ univ) →
      ∃ B : Bool → Finset V, Disjoint (B false) (B true) ∧ ∀ i, ClusterHits G H P n (B i) := by
  obtain ⟨N, sample⟩ := Sampling.exists_banks_with_links.{u, u} 1 3
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, sampling_budgets] with n hn budget
  intro V _ hv G H instH P k hP hthick
  -- `ClusterHits` fixes the classical decider when choosing its layer families.
  obtain rfl : instH = (fun x y => propDecidable (H.Adj x y)) := Subsingleton.elim _ _
  let tests := P.parts.biUnion (Layers.family H)
  let pairs := P.parts ×ˢ P.parts
  let R (p : Finset V × Finset V) := bankLink H p.1 p.2
  have hC (C : Finset V) : C.card ≤ n := C.card_le_univ.trans hv
  have hparts : P.parts.card ≤ n := P.card_parts_le_card.trans (by simpa only [card_univ] using hv)
  have htests : tests.card ≤ n ^ 3 := calc
    _ ≤ P.parts.card * n ^ 2 := card_biUnion_le_card_mul _ _ _ fun C _ =>
      (Layers.family_card_le H C).trans (Nat.pow_le_pow_left (hC C) 2)
    _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hparts
    _ = _ := by ring
  have hpairs : pairs.card ≤ n ^ 3 := calc
    _ = P.parts.card * P.parts.card := card_product ..
    _ ≤ n * n := Nat.mul_le_mul hparts hparts
    _ = n ^ 2 := (sq n).symm
    _ ≤ _ := Nat.pow_le_pow_right budget.1 (by decide)
  obtain ⟨B₀, B₁, hdis, h₀, h₁, hlinks⟩ := sample n hn hv tests pairs R
    (by rw [one_mul]; exact_mod_cast htests) (by rw [one_mul]; exact_mod_cast hpairs)
  let B : Bool → Finset V := fun i => bif i then B₁ else B₀
  have bank (i : Bool) : Sampling.VertexBank n tests (B i) := by cases i <;> assumption
  refine ⟨B, hdis, fun i => ⟨(bank i).size_le, ?_, ?_⟩⟩
  · intro C hc S hS
    have hs := test_large (Nat.one_le_cast.mpr budget.1) hP hc (Nat.cast_le.mpr (hC C)) hS
    have hsamp := (bank i).sample S (mem_biUnion.mpr ⟨C, hc, hS⟩) (budget.2.1.trans hs)
    exact budget.2.2.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Sampling.rate n / 2)).trans hsamp)
  · intro C E hCE
    have h := hlinks (C.val, E.val) (mem_product.mpr ⟨C.property, E.property⟩) (hthick C E hCE)
    cases i
    · exact h.1
    · exact h.2

/-- The vertex and forbidden-degree loss is below the local test threshold;
the two endpoint losses and the forbidden edges are below the link threshold. -/
theorem deletion_budgets : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (0.08 : ℝ) + 2 * (n : ℝ) ^ (0.96 : ℝ) < (n : ℝ) ^ (0.985 : ℝ) ∧
    2 * (n : ℝ) ^ (0.08 : ℝ) * n + 2 * (n : ℝ) ^ (1.03 : ℝ) < (n : ℝ) ^ (1.1 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mul_rpow_lt 3 (by norm_num : (0.96 : ℝ) < 0.985),
    eventually_mul_rpow_lt 4 (by norm_num : (1.08 : ℝ) < 1.1)] with n hn hlocal hlinks
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have he : (n : ℝ) ^ (0.08 : ℝ) * n = (n : ℝ) ^ (1.08 : ℝ) := by
    rw [← Real.rpow_add_one (Nat.cast_pos.mpr hn).ne']; norm_num
  constructor
  · linarith only [hlocal, Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (0.08 : ℝ) ≤ 0.96)]
  · linarith only [hlinks, he, Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1.03 : ℝ) ≤ 1.08)]

end SafeBanks

open Classical in
/-- For all sufficiently large orders there are two disjoint safe banks in
`H` for the zones of `G`. More generally `n` can upper-bound the order, with
all expansion, degree and capacity hypotheses stated at that same scale. -/
theorem exists_safe_banks.{u} :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V], Fintype.card V ≤ n →
      ∀ (G H : SimpleGraph V) [DecidableRel H.Adj] (P : Finpartition (univ : Finset V)) {k : ℝ},
      IsClusterPartition H P k ((n : ℝ) ^ (0.999 : ℝ)) ((n : ℝ) ^ (0.999 : ℝ)) →
      (∀ C E : ↥P.parts, (coarse G P n).Adj C E →
        (n : ℝ) ^ (1.25 : ℝ) ≤ Sampling.linkEdges (bankLink H C.val E.val) univ univ) →
      ∃ B : Bool → Finset V, Disjoint (B false) (B true) ∧ ∀ i, SafeBank H (zone G P n) n (B i) := by
  obtain ⟨N, sample⟩ := SafeBanks.exists_cluster_hits.{u}
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, SafeBanks.deletion_budgets] with n hn budget
  intro V _ hv G H _ P k hP hthick
  obtain ⟨B, hdis, hits⟩ := sample n hn hv G H P hP hthick
  exact ⟨B, hdis, fun i => (hits i).toSafeBank hv budget.1 budget.2⟩

end EG184
