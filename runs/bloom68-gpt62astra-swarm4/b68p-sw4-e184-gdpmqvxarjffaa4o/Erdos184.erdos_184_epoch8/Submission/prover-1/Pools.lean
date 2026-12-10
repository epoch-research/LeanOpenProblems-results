import Submission.TwoPools
import Mathlib.Data.Nat.Log

/-!
# Two pools preserving large tests and rich ordered edge sets

All cardinality inequalities are stated without division. `threshold k M` is an
explicit logarithmic cutoff for `M` tests. `sample_with_edges` also preserves a
constant fraction of the expected edge count in each of two disjoint pools.
No ambient `Fintype`, edge multiplicities, or probability space is required.
-/

namespace EG.Pools

open Finset
open scoped BigOperators

/-- A uniform sufficient size for a test among `M` tests, using `k` colors. -/
def threshold (k M : ℕ) : ℕ := (2*k)^2 * (Nat.log 2 (k*M) + 1)

theorem threshold_mono (k : ℕ) : Monotone (threshold k) := fun _ _ h ↦
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left k h)) 1)

private theorem rate_bounds {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ twoPoolsRate k ∧ twoPoolsRate k ≤ 1 ∧ twoPoolsRate k ^ ((2*k)^2) ≤ 1 / 2 := by
  let D := (2*k)^2
  have hD : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (by dsimp [D]; positivity : 0 < D)
  have hr : twoPoolsRate k = 1 - 1 / (D : ℝ) := by
    unfold twoPoolsRate D
    push_cast
    rw [div_pow, one_pow]
  have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [hr]
  refine ⟨sub_nonneg.mpr ((div_le_one (by linarith)).2 hD), sub_le_self _ (by positivity), ?_⟩
  calc
    (1 - 1 / (D : ℝ)) ^ D ≤ Real.exp (-1) := Real.one_sub_div_pow_le_exp_neg hD
    _ ≤ _ := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp

/-- A strict finite replacement for the exponential-moment hypothesis of
`EG.twoPools_of_sum_lt_one`. -/
private theorem threshold_penalty {k M : ℕ} (hk : 2 ≤ k) :
    ((k*M : ℕ) : ℝ) * twoPoolsRate k ^ threshold k M < 1 := by
  obtain ⟨hr, _, hhalf⟩ := rate_bounds hk
  let L := Nat.log 2 (k*M) + 1
  have hlt : k*M < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  have hlt' : ((k*M : ℕ) : ℝ) < 2^L := by exact_mod_cast hlt
  calc
    _ = ((k*M : ℕ) : ℝ) * (twoPoolsRate k ^ ((2*k)^2)) ^ L := by rw [threshold, pow_mul]
    _ ≤ ((k*M : ℕ) : ℝ) * (1/2 : ℝ)^L := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg hr _) hhalf _) (by positivity)
    _ < 1 := by rw [div_pow, one_pow, ← div_eq_mul_one_div, div_lt_one (by positivity)]; exact hlt'

variable {V : Type*} [DecidableEq V]

/-- Simultaneously hit every test of size at least `d` among at most `M` tests.
The two disjoint pools together use at most `2/k` of the vertices. -/
theorem sample (S : Finset V) (F : Finset (Finset V)) {k d M : ℕ} (hk : 2 ≤ k)
    (hF : ∀ A ∈ F, A ⊆ S) (hnum : F.card ≤ M) (hd : threshold k M ≤ d) :
    ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
      k*(B₁.card + B₂.card) ≤ 2*S.card ∧
      ∀ A ∈ F, d ≤ A.card →
        A.card ≤ (2*k)*(A ∩ B₁).card ∧ A.card ≤ (2*k)*(A ∩ B₂).card := by
  let T := F.filter (fun A ↦ d ≤ A.card)
  have hnum' : T.card ≤ M := (card_filter_le _ _).trans hnum
  obtain ⟨hr,hr',_⟩ := rate_bounds hk
  have hsum : (∑ A ∈ T, (k : ℝ) * twoPoolsRate k ^ A.card) < 1 := calc
    _ ≤ ∑ _A ∈ T, (k : ℝ) * twoPoolsRate k ^ threshold k M :=
      sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr hr' (hd.trans (mem_filter.1 hA).2)) (by positivity)
    _ = (T.card : ℝ) * ((k : ℝ) * twoPoolsRate k ^ threshold k M) := by simp
    _ ≤ (M : ℝ) * ((k : ℝ) * twoPoolsRate k ^ threshold k M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnum') (by positivity)
    _ = ((k*M : ℕ) : ℝ) * twoPoolsRate k ^ threshold k M := by push_cast; ring
    _ < 1 := threshold_penalty hk
  obtain ⟨B₁,B₂,h₁,h₂,disj,hs,hit⟩ := twoPools_of_sum_lt_one hk S T
    (fun A hA ↦ hF A (mem_filter.1 hA).1) hsum
  exact ⟨B₁,B₂,h₁,h₂,disj,hs, fun A hA h ↦ hit A (mem_filter.2 ⟨hA,h⟩)⟩

/-- Right neighbors in `S` of the row `v`. -/
def row (S : Finset V) (R : Finset (V × V)) (v : V) : Finset V :=
  S.filter fun u ↦ (v,u) ∈ R

/-- Rows whose (possibly trimmed) weight exceeds level `h`. -/
def level (S : Finset V) (w : V → ℕ) (h : ℕ) : Finset V := S.filter fun v ↦ h < w v

/-- At most `2*|S|` tests suffice for one edge set. The second family counts the
levels of the row sizes *after subtracting* the threshold `d` (truncating at 0). -/
def edgeTests (S : Finset V) (R : Finset (V × V)) (d : ℕ) : Finset (Finset V) :=
  S.image (row S R) ∪ (range S.card).image (level S (fun v ↦ (row S R v).card - d))

theorem edgeTests_card_le (S : Finset V) (R : Finset (V × V)) (d : ℕ) :
    (edgeTests S R d).card ≤ 2*S.card := by
  unfold edgeTests
  calc
    _ ≤ _ := card_union_le ..
    _ ≤ S.card + (range S.card).card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [two_mul]

theorem edgeTests_subset {S : Finset V} {R : Finset (V × V)} {d : ℕ} {A : Finset V}
    (h : A ∈ edgeTests S R d) : A ⊆ S := by
  rcases mem_union.1 h with h | h <;> obtain ⟨i, _, rfl⟩ := mem_image.1 h <;> exact filter_subset _ _

omit [DecidableEq V] in
/-- Discrete layer cake, for natural weights bounded by `n`. -/
theorem sum_levels (S : Finset V) (w : V → ℕ) (n : ℕ) (hw : ∀ v ∈ S, w v ≤ n) :
    ∑ h ∈ range n, (level S w h).card = ∑ v ∈ S, w v := by
  simp_rw [level, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v hv ↦ ?_
  have he : (range n).filter (fun h ↦ h < w v) = range (w v) := by
    ext h
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h' ↦ h'.trans_le (hw v hv)
  rw [← card_filter, he, card_range]

private theorem count_rows (T : Finset V) (R : Finset (V × V)) :
    (R ∩ (T ×ˢ T)).card = ∑ v ∈ T, (row T R v).card := by
  have he : R ∩ (T ×ˢ T) = (T ×ˢ T).filter (· ∈ R) := by ext; simp [and_comm]
  rw [he, card_filter, sum_product]
  simp only [row, card_filter]

/-- Deterministic reduction: if a pool hits the large tests for `R` with factor
`K`, the total leakage in the *original* edge-count scale is at most `2*|S|*d`,
independently of `K`. This applies even when the shores overlap. -/
theorem edge_count_of_hit {S B : Finset V} {R : Finset (V × V)} {d K : ℕ}
    (hB : B ⊆ S) (hR : R ⊆ S ×ˢ S)
    (hit : ∀ A ∈ edgeTests S R d, d ≤ A.card → A.card ≤ K*(A ∩ B).card) :
    R.card ≤ K^2*(R ∩ (B ×ˢ B)).card + 2*S.card*d := by
  let w (v : V) := (row S R v).card - d
  have hw (v : V) : w v ≤ S.card := (Nat.sub_le ..).trans (card_filter_le S _)
  have hrow (v : V) (hv : v ∈ B) : w v ≤ K*(row B R v).card := by
    have he : row S R v ∩ B = row B R v := by
      ext u
      simp only [row, mem_inter, mem_filter]
      grind
    by_cases h : d ≤ (row S R v).card
    · have H := hit _ (mem_union_left _ (mem_image_of_mem _ (hB hv))) h
      rw [he] at H
      exact (Nat.sub_le ..).trans H
    · simp [w, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  have hlevel (j : ℕ) (hj : j ∈ range S.card) :
      (level S w j).card ≤ K*(level B w j).card + d := by
    have he : level S w j ∩ B = level B w j := by
      ext v
      simp only [level, mem_inter, mem_filter]
      grind
    by_cases h : d ≤ (level S w j).card
    · have H := hit _ (mem_union_right _ (mem_image_of_mem _ hj)) h
      rw [he] at H
      exact H.trans (Nat.le_add_right _ _)
    · omega
  have hsum : (∑ v ∈ S, w v) ≤ K*(∑ v ∈ B, w v) + S.card*d := calc
    _ = _ := (sum_levels S w S.card fun v _ ↦ hw v).symm
    _ ≤ _ := sum_le_sum hlevel
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_levels B w _ fun v _ ↦ hw v]; simp
  have hBsum : (∑ v ∈ B, w v) ≤ K*(R ∩ (B ×ˢ B)).card := by
    rw [count_rows, mul_sum]
    exact sum_le_sum hrow
  calc
    R.card = ∑ v ∈ S, (row S R v).card := by simpa [inter_eq_left.mpr hR] using count_rows S R
    _ ≤ ∑ v ∈ S, (w v + d) := sum_le_sum fun v _ ↦ by dsimp [w]; omega
    _ = (∑ v ∈ S, w v) + S.card*d := by simp [sum_add_distrib]
    _ ≤ (K*(K*(R ∩ (B ×ˢ B)).card) + S.card*d) + S.card*d :=
      Nat.add_le_add_right (hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left K hBsum) _)) _
    _ = _ := by ring

/-- Rich edge sets lose at most a factor `2*K²`. -/
theorem rich_edge_count_of_hit {S B : Finset V} {R : Finset (V × V)} {d K : ℕ}
    (hB : B ⊆ S) (hR : R ⊆ S ×ˢ S)
    (hit : ∀ A ∈ edgeTests S R d, d ≤ A.card → A.card ≤ K*(A ∩ B).card)
    (hrich : 4*S.card*d ≤ R.card) : R.card ≤ (2*K^2)*(R ∩ (B ×ˢ B)).card := by
  have h := edge_count_of_hit hB hR hit
  rw [mul_assoc 4, show (4:ℕ) = 2*2 by decide, mul_assoc] at hrich
  rw [mul_assoc 2] at h ⊢
  omega

/-- Simultaneous finite sampler for an arbitrary family of ordered edge sets on
`S`. A simple bipartite graph between disjoint shores inside `S` is one instance:
represent each edge once, from the first shore to the second. There is no bound
on the ambient vertex type or index type. -/
theorem sample_with_edges {ι : Type*} (S : Finset V) (F : Finset (Finset V))
    (I : Finset ι) (R : ι → Finset (V × V)) {k d : ℕ} (hk : 2 ≤ k)
    (hF : ∀ A ∈ F, A ⊆ S) (hR : ∀ i ∈ I, R i ⊆ S ×ˢ S)
    (hd : threshold k (F.card + 2*S.card*I.card) ≤ d) :
    ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
      k*(B₁.card + B₂.card) ≤ 2*S.card ∧
      (∀ A ∈ F, d ≤ A.card →
        A.card ≤ (2*k)*(A ∩ B₁).card ∧ A.card ≤ (2*k)*(A ∩ B₂).card) ∧
      ∀ i ∈ I, 4*S.card*d ≤ (R i).card →
        (R i).card ≤ (8*k^2)*(R i ∩ (B₁ ×ˢ B₁)).card ∧
        (R i).card ≤ (8*k^2)*(R i ∩ (B₂ ×ˢ B₂)).card := by
  classical
  let E := I.biUnion (fun i ↦ edgeTests S (R i) d)
  have hE : E.card ≤ 2*S.card*I.card := by
    rw [mul_comm _ I.card]
    exact card_biUnion_le_card_mul I _ _ fun i _ ↦ edgeTests_card_le S (R i) d
  have hsub : ∀ A ∈ F ∪ E, A ⊆ S := by
    intro A hA
    rcases mem_union.1 hA with h | h
    · exact hF A h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.1 h
      exact edgeTests_subset hi
  obtain ⟨B₁,B₂,h₁,h₂,disj,hs,hit⟩ := sample S (F ∪ E) hk hsub
    ((card_union_le ..).trans (Nat.add_le_add_left hE F.card)) hd
  refine ⟨B₁,B₂,h₁,h₂,disj,hs, fun A hA ↦ hit A (mem_union_left E hA), ?_⟩
  intro i hi hm
  have hhit (A) (hA : A ∈ edgeTests S (R i) d) := hit A (mem_union_right F (mem_biUnion.2 ⟨i,hi,hA⟩))
  have hc : 2*(2*k)^2 = 8*k^2 := by ring
  rw [← hc]
  exact ⟨rich_edge_count_of_hit h₁ (hR i hi) (fun A hA h ↦ (hhit A hA h).1) hm,
    rich_edge_count_of_hit h₂ (hR i hi) (fun A hA h ↦ (hhit A hA h).2) hm⟩

end EG.Pools

namespace EG.Pools
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- The shortfall in a test in the original cardinality scale. -/
def deficit (K : ℕ) (A B : Finset V) : ℕ := A.card - K*(A ∩ B).card

/-- A deterministic upper bound for the number of edges unaccounted for at
sampling factor `K²`. Unlike the hard cutoff, this only charges actual deficits. -/
def edgeLoss (K : ℕ) (S : Finset V) (R : Finset (V × V)) (B : Finset V) : ℕ :=
  K*(∑ v ∈ S, deficit K (row S R v) B) +
    ∑ j ∈ range S.card, deficit K (level S (fun v ↦ (row S R v).card) j) B

theorem edge_count_le_add_loss {S B : Finset V} (K : ℕ) {R : Finset (V × V)}
    (hB : B ⊆ S) (hR : R ⊆ S ×ˢ S) :
    R.card ≤ K^2*(R ∩ (B ×ˢ B)).card + edgeLoss K S R B := by
  let w (v : V) := (row S R v).card
  have hw (v : V) : w v ≤ S.card := card_filter_le _ _
  have hrow (v : V) : w v ≤ K*(row B R v).card + deficit K (row S R v) B := by
    have he : row S R v ∩ B = row B R v := by ext u; simp only [row, mem_inter, mem_filter]; grind
    unfold deficit w
    rw [he]
    omega
  have hlevel (j : ℕ) : (level S w j).card ≤ K*(level B w j).card + deficit K (level S w j) B := by
    have he : level S w j ∩ B = level B w j := by ext v; simp only [level, mem_inter, mem_filter]; grind
    unfold deficit
    rw [he]
    omega
  have hBsum : (∑ v ∈ B, w v) ≤ K*(R ∩ (B ×ˢ B)).card + ∑ v ∈ S, deficit K (row S R v) B := calc
    _ ≤ ∑ v ∈ B, (K*(row B R v).card + deficit K (row S R v) B) := sum_le_sum fun v _ ↦ hrow v
    _ = K*(R ∩ (B ×ˢ B)).card + ∑ v ∈ B, deficit K (row S R v) B := by
      rw [sum_add_distrib, ← mul_sum, count_rows]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset hB) _
  calc
    R.card = ∑ j ∈ range S.card, (level S w j).card := by
      rw [sum_levels _ _ _ fun v _ ↦ hw v, ← inter_eq_left.mpr hR, count_rows]
    _ ≤ ∑ j ∈ range S.card, (K*(level B w j).card + deficit K (level S w j) B) :=
      sum_le_sum fun j _ ↦ hlevel j
    _ = K*(∑ v ∈ B, w v) + ∑ j ∈ range S.card, deficit K (level S w j) B := by
      rw [sum_add_distrib, ← mul_sum, sum_levels _ _ _ fun v _ ↦ hw v]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left K hBsum) _
    _ = _ := by dsimp [w, edgeLoss]; ring

/-- Summing `r^i` for `i < m` shows a uniform first-moment bound for deficits:
`m * r^m ≤ (2*k)^2`, including very small tests. -/
private theorem size_mul_rate_pow (k m : ℕ) (hk : 2 ≤ k) :
    (m : ℝ)*twoPoolsRate k ^ m ≤ ((2*k)^2 : ℕ) := by
  obtain ⟨hr,hr',_⟩ := rate_bounds hk
  let r := twoPoolsRate k
  have hlo : (m : ℝ)*r^m ≤ ∑ i ∈ range m, r^i := calc
    _ = ∑ _i ∈ range m, r^m := by simp
    _ ≤ _ := sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hr hr' (mem_range.1 hi).le
  let D := (2*k)^2
  have hD : (0 : ℝ) < (D : ℝ) := by dsimp [D]; positivity
  have he : 1-r = 1/(D : ℝ) := by
    dsimp [r, twoPoolsRate, D]
    push_cast
    rw [div_pow, one_pow]
    ring
  apply (div_le_one hD).1
  rw [div_eq_mul_one_div, ← he]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hr')
    _ = _ := geom_sum_mul_neg r m
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr _)

/-- The uniform expected total edge loss across all designated edge sets and
`k` colors. A budget proportional to the number of designated sets (rather
than a `log |S|` cutoff) is useful when this number is small. -/
def edgeBudget (k num n : ℕ) : ℕ := k*num*(2*k+1)*n*(2*k)^2

private theorem expect_loss {Ω : Type*} [Fintype Ω] {k : ℕ} (hk : 2 ≤ k) (S : Finset V)
    (P : Ω → Finset V) (hP : ∀ A ⊆ S, (𝔼 f, if A.card ≤ (2*k)*(A ∩ P f).card then
      (0 : ℝ) else 1) ≤ twoPoolsRate k ^ A.card) (R : Finset (V × V)) :
    (𝔼 f, (edgeLoss (2*k) S R (P f) : ℝ)) ≤ (((2*k+1)*S.card*(2*k)^2 : ℕ) : ℝ) := by
  classical
  let D := (2*k)^2
  have hl (A : Finset V) (hA : A ⊆ S) : (𝔼 f, (deficit (2*k) A (P f) : ℝ)) ≤ (D : ℝ) := calc
    _ ≤ 𝔼 f, (A.card : ℝ) * (if A.card ≤ (2*k)*(A ∩ P f).card then 0 else 1) := by
      apply expect_le_expect
      intro f _
      split_ifs with h
      · simp [deficit, Nat.sub_eq_zero_of_le h]
      · simp only [mul_one]
        exact_mod_cast (Nat.sub_le ..)
    _ ≤ _ := by rw [← mul_expect]; exact mul_le_mul_of_nonneg_left (hP A hA) (by positivity)
    _ ≤ (D : ℝ) := size_mul_rate_pow k A.card hk
  calc
    _ = ((2*k : ℕ) : ℝ)*(∑ v ∈ S, 𝔼 f, (deficit (2*k) (row S R v) (P f) : ℝ)) +
        ∑ j ∈ range S.card, 𝔼 f, (deficit (2*k) (level S (fun v ↦ (row S R v).card) j) (P f) : ℝ) := by
      simp only [edgeLoss, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, expect_add_distrib,
        ← mul_expect, expect_sum_comm]
    _ ≤ ((2*k : ℕ) : ℝ)*(∑ _v ∈ S, (D : ℝ)) + ∑ _j ∈ range S.card, (D : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ ↦ hl _ (filter_subset _ _))
        (by positivity)) (sum_le_sum fun j _ ↦ hl _ (filter_subset _ _))
    _ = _ := by simp [D]; ring

/-- Alternative to `sample_with_edges` when `m/|S|` need not grow with `log |S|`.
Only the *expected aggregate deficit* of all row and level tests is used.
No designated edge set has to satisfy any local degree condition. -/
theorem sample_with_edge_budget {ι : Type*} (S : Finset V) (F : Finset (Finset V))
    (I : Finset ι) (R : ι → Finset (V × V)) {k : ℕ} (hk : 2 ≤ k)
    (hF : ∀ A ∈ F, A ⊆ S) (hR : ∀ i ∈ I, R i ⊆ S ×ˢ S)
    (hsum : (∑ A ∈ F, (k : ℝ)*twoPoolsRate k ^ A.card) < 1/2) :
    ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
      k*(B₁.card + B₂.card) ≤ 2*S.card ∧
      (∀ A ∈ F, A.card ≤ (2*k)*(A ∩ B₁).card ∧ A.card ≤ (2*k)*(A ∩ B₂).card) ∧
      ∀ i ∈ I, 4*edgeBudget k I.card S.card ≤ (R i).card →
        (R i).card ≤ (8*k^2)*(R i ∩ (B₁ ×ˢ B₁)).card ∧
        (R i).card ≤ (8*k^2)*(R i ∩ (B₂ ×ˢ B₂)).card := by
  classical
  have : NeZero k := ⟨by omega⟩
  obtain ⟨P, hP, small, tail⟩ := poolExperiment hk S
  let K := 2*k
  let L := edgeBudget k I.card S.card
  let T := 2*L+1
  let fails (f : S → Fin k) (c : Fin k) := ∑ A ∈ F,
    if A.card ≤ K*(A ∩ P f c).card then 0 else 1
  let loss (f : S → Fin k) (c : Fin k) := ∑ i ∈ I, edgeLoss K S (R i) (P f c)
  let cost (f : S → Fin k) := T*(∑ c, fails f c) + ∑ c, loss f c
  have efail (c : Fin k) : (𝔼 f, (fails f c : ℝ)) ≤ ∑ A ∈ F, twoPoolsRate k ^ A.card := by
    simp only [fails, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, expect_sum_comm]
    exact sum_le_sum fun A hA ↦ tail A (hF A hA) c
  have efail' : (𝔼 f, ((∑ c, fails f c : ℕ) : ℝ)) < 1/2 := calc
    _ = ∑ c, 𝔼 f, (fails f c : ℝ) := by simp only [Nat.cast_sum, expect_sum_comm]
    _ ≤ ∑ _c : Fin k, ∑ A ∈ F, twoPoolsRate k ^ A.card := sum_le_sum fun c _ ↦ efail c
    _ = ∑ A ∈ F, (k : ℝ)*twoPoolsRate k ^ A.card := by simp [mul_sum]
    _ < 1/2 := hsum
  have eloss : (𝔼 f, ((∑ c, loss f c : ℕ) : ℝ)) ≤ (L : ℝ) := calc
    _ = ∑ c, ∑ i ∈ I, 𝔼 f, (edgeLoss K S (R i) (P f c) : ℝ) := by
      simp only [loss, Nat.cast_sum, expect_sum_comm]
    _ ≤ ∑ _c : Fin k, ∑ _i ∈ I, (((2*k+1)*S.card*(2*k)^2 : ℕ) : ℝ) :=
      sum_le_sum fun c _ ↦ sum_le_sum fun i _ ↦
        expect_loss hk S (fun f ↦ P f c) (fun A hA ↦ tail A hA c) (R i)
    _ = (L : ℝ) := by simp [L, edgeBudget]; ring
  have hT : 0 < (T : ℝ) := by dsimp [T]; positivity
  have eCost : (𝔼 f, (cost f : ℝ)) < (T : ℝ) := by
    simp only [cost, Nat.cast_add, Nat.cast_mul, expect_add_distrib, ← mul_expect]
    have H := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left efail' hT) eloss
    exact H.trans_le (by dsimp [T]; push_cast; linarith)
  obtain ⟨f,_,hf⟩ := exists_lt_of_expect_lt univ_nonempty eCost
  have hc : cost f < T := by exact_mod_cast hf
  dsimp only [cost] at hc
  have hz : ∑ c, fails f c = 0 := by
    by_contra! hp
    have H := Nat.mul_le_mul_left T (show 1 ≤ ∑ c, fails f c by omega)
    omega
  have hits (c : Fin k) (A : Finset V) (hA : A ∈ F) : A.card ≤ K*(A ∩ P f c).card := by
    have H₁ : (if A.card ≤ K*(A ∩ P f c).card then 0 else 1) ≤ fails f c :=
      single_le_sum_of_canonicallyOrdered (f := fun X ↦ if X.card ≤ K*(X ∩ P f c).card then 0 else 1) hA
    have H₂ : fails f c ≤ ∑ j, fails f j := single_le_sum_of_canonicallyOrdered (mem_univ c)
    by_contra hn
    simp [hn,hz] at H₁ H₂
    omega
  have retains (c : Fin k) (i : ι) (hi : i ∈ I) (hm : 4*L ≤ (R i).card) :
      (R i).card ≤ (8*k^2)*(R i ∩ (P f c ×ˢ P f c)).card := by
    have H₁ : edgeLoss K S (R i) (P f c) ≤ loss f c :=
      single_le_sum_of_canonicallyOrdered (f := fun j ↦ edgeLoss K S (R j) (P f c)) hi
    have H₂ : loss f c ≤ ∑ j, loss f j := single_le_sum_of_canonicallyOrdered (mem_univ c)
    have H₃ := edge_count_le_add_loss K (hP f c) (hR i hi)
    have he : 8*k^2 = 2*K^2 := by dsimp [K]; ring
    rw [he, mul_assoc]
    dsimp only [T] at hc
    omega
  obtain ⟨c,d,hd,hs⟩ := small f
  exact ⟨P f c,P f d,hP f c,hP f d,hd,hs,fun A hA ↦ ⟨hits c A hA,hits d A hA⟩,
    fun i hi hm ↦ ⟨retains c i hi hm,retains d i hi hm⟩⟩

/-- A purely arithmetic comparison, with no hypothesis relating `z` to `n`. -/
theorem edgeBudget_le_of_num_le {k z num n : ℕ} (hk : 2 ≤ k) (hkz : k ≤ z)
    (hnum : num ≤ 4*z^2) : 4*edgeBudget k num n ≤ n*z^40 := by
  have h₂ : 2 ≤ z := hk.trans hkz
  have h₃ : 2*k+1 ≤ 3*z := by omega
  have hpow : 192 ≤ z^34 := calc
    192 ≤ 2^8 := by decide
    _ ≤ z^8 := Nat.pow_le_pow_left h₂ 8
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    4*edgeBudget k num n ≤ 4*(z*(4*z^2)*(3*z)*n*(2*z)^2) := by unfold edgeBudget; gcongr
    _ = n*(192*z^6) := by ring
    _ ≤ n*(z^34*z^6) := by gcongr
    _ = n*z^40 := by rw [← pow_add]

private theorem sqrt_threshold (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ n ≥ N, (n : ℝ)^5 * ((k : ℝ)*twoPoolsRate k ^ n.sqrt) < 1/2 := by
  obtain ⟨hr,_,_⟩ := rate_bounds hk
  have hr' : twoPoolsRate k < 1 := by
    unfold twoPoolsRate
    exact sub_lt_self _ (by positivity)
  have hc : (0 : ℝ) < 4^5*(k : ℝ) := by positivity
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_mul_const_pow_of_lt_one 10 hr hr').eventually_lt_const
      (by positivity : (0 : ℝ) < (1/2)/(4^5*(k : ℝ))))
  refine ⟨(max 1 M)^2, fun n hn ↦ ?_⟩
  have hfloor := Nat.le_sqrt'.2 hn
  have hm : 1 ≤ n.sqrt := (le_max_left 1 M).trans hfloor
  have hm' : M ≤ n.sqrt := (le_max_right 1 M).trans hfloor
  have hn' : n ≤ 4*n.sqrt^2 := calc
    n ≤ n.sqrt.succ^2 := (Nat.lt_succ_sqrt' n).le
    _ ≤ (2*n.sqrt)^2 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  have hp : (n : ℝ)^5 ≤ (4*(n.sqrt : ℝ)^2)^5 := by exact_mod_cast Nat.pow_le_pow_left hn' 5
  calc
    _ ≤ (4*(n.sqrt : ℝ)^2)^5 * ((k : ℝ)*twoPoolsRate k ^ n.sqrt) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ((n.sqrt : ℝ)^10*twoPoolsRate k ^ n.sqrt) * (4^5*(k : ℝ)) := by ring
    _ < _ := (lt_div_iff₀ hc).1 (hM _ hm')

/-- Square-root tests, at most `n^5` of them, and at most `4*z²` designated
edge sets each of size at least `n*z^40`. The lower cutoff for `n` depends only
on `k`. It is enough to assume `2 ≤ k ≤ z`; `z` can even be fixed as `n` grows.
Both pools retain at least `1/(2*k)` of each test and `1/(8*k²)` of each edge
set; their total size is at most `2*n/k`. -/
theorem sample_rich (k : ℕ) (hk : 2 ≤ k) :
    ∃ N : ℕ, ∀ {V ι : Type*} [DecidableEq V] (S : Finset V) (F : Finset (Finset V))
      (I : Finset ι) (R : ι → Finset (V × V)) (z : ℕ),
      N ≤ S.card → k ≤ z → F.card ≤ S.card^5 → I.card ≤ 4*z^2 →
      (∀ A ∈ F, A ⊆ S ∧ S.card.sqrt ≤ A.card) →
      (∀ i ∈ I, R i ⊆ S ×ˢ S ∧ S.card*z^40 ≤ (R i).card) →
      ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
        k*(B₁.card+B₂.card) ≤ 2*S.card ∧
        (∀ A ∈ F, A.card ≤ (2*k)*(A ∩ B₁).card ∧ A.card ≤ (2*k)*(A ∩ B₂).card) ∧
        ∀ i ∈ I, (R i).card ≤ (8*k^2)*(R i ∩ (B₁ ×ˢ B₁)).card ∧
          (R i).card ≤ (8*k^2)*(R i ∩ (B₂ ×ˢ B₂)).card := by
  obtain ⟨N,hN⟩ := sqrt_threshold k hk
  refine ⟨N,?_⟩
  intro V ι _ S F I R z hn hkz hnum hI hF hR
  obtain ⟨hr,hr',_⟩ := rate_bounds hk
  have hsum : (∑ A ∈ F, (k : ℝ)*twoPoolsRate k ^ A.card) < 1/2 := calc
    _ ≤ ∑ _A ∈ F, (k : ℝ)*twoPoolsRate k ^ S.card.sqrt := sum_le_sum fun A hA ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr' (hF A hA).2) (by positivity)
    _ = (F.card : ℝ)*((k : ℝ)*twoPoolsRate k ^ S.card.sqrt) := by simp
    _ ≤ (S.card : ℝ)^5*((k : ℝ)*twoPoolsRate k ^ S.card.sqrt) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
    _ < 1/2 := hN _ hn
  obtain ⟨B₁,B₂,h₁,h₂,hd,hs,hh,he⟩ := sample_with_edge_budget S F I R hk
    (fun A hA ↦ (hF A hA).1) (fun i hi ↦ (hR i hi).1) hsum
  exact ⟨B₁,B₂,h₁,h₂,hd,hs,hh,fun i hi ↦ he i hi ((edgeBudget_le_of_num_le hk hkz hI).trans
    (hR i hi).2)⟩

/-- Restriction commutes with the ordered-cut representation. In particular,
`Rel.interedges r U W` is definitionally the filtered product on the left. -/
theorem restrict_cut (r : V → V → Prop) [DecidableRel r] (U W B : Finset V) :
    ((U ×ˢ W).filter fun p ↦ r p.1 p.2) ∩ (B ×ˢ B) =
      ((U ∩ B) ×ˢ (W ∩ B)).filter fun p ↦ r p.1 p.2 := by
  ext ⟨u,w⟩
  simp [and_assoc, and_comm, and_left_comm]

/-- For `n^t` tests the cutoff is at most an explicit constant depending on
`k,t` times the bit length of `n`. Also valid at `n=0` and `t=0`. -/
theorem threshold_pow_le (k n t : ℕ) :
    threshold k (n^t) ≤ ((2*k)^2*(Nat.log 2 k+2+t))*(Nat.log 2 n+1) := by
  have hlog : Nat.log 2 (k*n^t) ≤ Nat.log 2 k+1 + (Nat.log 2 n+1)*t := calc
    _ ≤ Nat.log 2 (2^(Nat.log 2 k+1) * (2^(Nat.log 2 n+1))^t) := Nat.log_mono_right
      (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) k).le
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le t))
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.log_pow (by decide)]
  unfold threshold
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

/-- The logarithmic sampler with the family bound stated as a polynomial in
`|S|`. Small tests may be present; no conclusion is claimed for those tests. -/
theorem sample_polynomial (S : Finset V) (F : Finset (Finset V)) (t : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (hF : ∀ A ∈ F, A ⊆ S) (hnum : F.card ≤ S.card^t) :
    ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
      k*(B₁.card+B₂.card) ≤ 2*S.card ∧ ∀ A ∈ F,
        ((2*k)^2*(Nat.log 2 k+2+t))*(Nat.log 2 S.card+1) ≤ A.card →
        A.card ≤ (2*k)*(A ∩ B₁).card ∧ A.card ≤ (2*k)*(A ∩ B₂).card :=
  sample S F hk hF hnum (threshold_pow_le ..)

end EG.Pools
