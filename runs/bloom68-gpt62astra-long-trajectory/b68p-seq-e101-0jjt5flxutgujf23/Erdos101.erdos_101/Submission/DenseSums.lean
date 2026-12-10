import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-! # A dense restricted-sum graph has a subset with small difference set

`dense_graph_bsg` is the natural-number, restricted-sumset form of the
Balog–Szemerédi–Gowers lemma. The proof uses a single neighborhood of the
bipartite graph, prunes it, and counts length-four paths. We factor the path
count through the set of popular differences of pairs of edge labels. All
thresholds are expressed by multiplication, so there are no rounding or
small-cardinality exceptions.
-/

namespace Erdos101Research

open Finset
open scoped Pointwise

section Graph

variable {α β : Type*}

private def codegreeScale (k : ℕ) : ℕ := 8 * (2 * k) ^ 2

/-- Select a large neighborhood `X` in which at most an eighth of the ordered pairs
are bad. The only restriction on a bad pair is an upper bound on its codegree. -/
private theorem dense_neighborhood (A : Finset α) (B : Finset β)
    (edge : α → β → Prop) (good : α → α → Prop)
    [∀ a b, Decidable (edge a b)] [∀ a x, Decidable (good a x)]
    {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hA : A.card ≤ n) (hB : B.card ≤ n)
    (he : n * n ≤ k * ((A ×ˢ B).filter (fun p => edge p.1 p.2)).card)
    (hbad : ∀ a ∈ A, ∀ x ∈ A, ¬good a x →
      codegreeScale k * (B.filter (fun b => edge a b ∧ edge x b)).card ≤ n) :
    ∃ X ⊆ A, n ≤ (2 * k) * X.card ∧
      8 * ((X ×ˢ X).filter (fun p => ¬good p.1 p.2)).card ≤ X.card * X.card := by
  let X (b : β) := A.filter (fun a => edge a b)
  let F := (A ×ˢ A).filter (fun p => ¬good p.1 p.2)
  let r (p : α × α) (b : β) := edge p.1 b ∧ edge p.2 b
  let Y (b : β) := F.bipartiteBelow r b
  have hF : F.card ≤ n * n := calc
    _ ≤ (A ×ˢ A).card := card_filter_le ..
    _ = A.card * A.card := card_product ..
    _ ≤ _ := Nat.mul_le_mul hA hA
  -- Count bad triples (a,x,b) in both directions.
  have htrip : codegreeScale k * (∑ b ∈ B, (Y b).card) ≤ n * n * n := calc
    _ = codegreeScale k * ∑ p ∈ F, (B.bipartiteAbove r p).card := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ = ∑ p ∈ F, codegreeScale k * (B.bipartiteAbove r p).card := mul_sum ..
    _ ≤ ∑ _p ∈ F, n := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpA, hpg⟩ := mem_filter.mp hp
      obtain ⟨ha, hx⟩ := mem_product.mp hpA
      exact hbad _ ha _ hx hpg
    _ = F.card * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hF
  have hsum : ((A ×ˢ B).filter (fun p => edge p.1 p.2)).card = ∑ b ∈ B, (X b).card := by
    simp only [X, card_eq_sum_ones, sum_filter, sum_product_right]
  rw [hsum] at he
  obtain rfl | hBn := B.eq_empty_or_nonempty
  · simp at he
    omega
  -- Average an integer-valued score: reward the size, penalize the bad pairs.
  have havg : (∑ b ∈ B, (n * n + codegreeScale k * (Y b).card)) ≤
      ∑ b ∈ B, (2 * k) * n * (X b).card := calc
    _ = B.card * (n * n) + codegreeScale k * (∑ b ∈ B, (Y b).card) := by
      simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_sum]
    _ ≤ n * (n * n) + n * n * n := Nat.add_le_add (Nat.mul_le_mul_right _ hB) htrip
    _ = 2 * n * (n * n) := by ring
    _ ≤ 2 * n * (k * (∑ b ∈ B, (X b).card)) := Nat.mul_le_mul_left _ he
    _ = (2 * k) * n * (∑ b ∈ B, (X b).card) := by ring
    _ = _ := mul_sum ..
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le hBn havg
  have hsize : n ≤ (2 * k) * (X b).card := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    calc
      n * n ≤ n * n + codegreeScale k * (Y b).card := Nat.le_add_right ..
      _ ≤ _ := hb
      _ = _ := by ac_rfl
  have hy : Y b = ((X b) ×ˢ (X b)).filter (fun p => ¬good p.1 p.2) := by
    ext p
    simp [Y, F, r, X, and_assoc, and_comm, and_left_comm]
  refine ⟨X b, filter_subset .., hsize, ?_⟩
  rw [← hy]
  have hk' : 0 < (2 * k) ^ 2 := Nat.pow_pos (Nat.mul_pos (by decide) hk)
  apply Nat.le_of_mul_le_mul_left (c := (2 * k) ^ 2) _ hk'
  calc
    _ = codegreeScale k * (Y b).card := by unfold codegreeScale; ac_rfl
    _ ≤ n * n + codegreeScale k * (Y b).card := Nat.le_add_left ..
    _ ≤ _ := hb
    _ ≤ (2 * k) * ((2 * k) * (X b).card) * (X b).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize)
    _ = _ := by ring

/-- Keep rows with at most a quarter bad entries. Two retained rows have good
entries in common in at least half of the original columns. -/
private theorem prune_rows (X : Finset α) (good : α → α → Prop)
    [∀ a x, Decidable (good a x)] (hpos : 0 < X.card)
    (hfew : 8 * ((X ×ˢ X).filter (fun p => ¬good p.1 p.2)).card ≤ X.card * X.card) :
    ∃ U ⊆ X, X.card ≤ 2 * U.card ∧ ∀ a ∈ U, ∀ a' ∈ U,
      X.card ≤ 2 * (X.filter (fun x => good a x ∧ good a' x)).card := by
  classical
  let row (a : α) := X.filter (fun x => ¬good a x)
  let keep (a : α) := 4 * (row a).card ≤ X.card
  let U := X.filter keep
  let V := X.filter (fun a => ¬keep a)
  have hsplit : U.card + V.card = X.card := card_filter_add_card_filter_not keep
  have hsum : ((X ×ˢ X).filter (fun p => ¬good p.1 p.2)).card = ∑ a ∈ X, (row a).card := by
    simp only [row, card_eq_sum_ones, sum_filter, sum_product]
  have hV : 2 * V.card ≤ X.card := by
    apply Nat.le_of_mul_le_mul_right (c := X.card) _ hpos
    calc
      _ = 2 * (∑ _a ∈ V, X.card) := by simp [mul_assoc]
      _ ≤ 2 * (∑ a ∈ V, 4 * (row a).card) := by
        apply Nat.mul_le_mul_left _ (sum_le_sum ?_)
        intro a ha
        exact (lt_of_not_ge (mem_filter.mp ha).2).le
      _ ≤ 2 * (∑ a ∈ X, 4 * (row a).card) :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset ..))
      _ = 8 * ((X ×ˢ X).filter (fun p => ¬good p.1 p.2)).card := by
        rw [hsum, ← mul_sum, ← mul_assoc]; rfl
      _ ≤ _ := hfew
  refine ⟨U, filter_subset .., by omega, ?_⟩
  intro a ha a' ha'
  have ha₁ : 4 * (row a).card ≤ X.card := (mem_filter.mp ha).2
  have ha₂ : 4 * (row a').card ≤ X.card := (mem_filter.mp ha').2
  let p (x : α) := good a x ∧ good a' x
  have hsub : X.filter (fun x => ¬p x) ⊆ row a ∪ row a' := by
    intro x hx
    obtain ⟨hx, hnp⟩ := mem_filter.mp hx
    by_cases hax : good a x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, fun ha'x => hnp ⟨hax, ha'x⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, hax⟩)
  have hnot := (card_le_card hsub).trans (card_union_le (row a) (row a'))
  have hpart := X.card_filter_add_card_filter_not p
  change X.card ≤ 2 * (X.filter p).card
  omega

end Graph

section DifferenceCounts

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- The ordered representations of `d` as a difference of two elements of `S`. -/
private def diffReps (S : Finset G) (d : G) : Finset (G × G) :=
  (S ×ˢ S).filter (fun p => p.1 - p.2 = d)

/-- Popular differences are few, since their representation fibers are disjoint. -/
private theorem count_popular (D S : Finset G) {n t : ℕ}
    (hD : ∀ d ∈ D, n ≤ t * (diffReps S d).card) :
    D.card * n ≤ t * (S.card * S.card) := calc
  _ = ∑ _d ∈ D, n := by simp
  _ ≤ ∑ d ∈ D, t * (diffReps S d).card := sum_le_sum hD
  _ = t * (∑ d ∈ D, (diffReps S d).card) := (mul_sum ..).symm
  _ = t * ((S ×ˢ S).filter (fun p => p.1 - p.2 ∈ D)).card :=
    congrArg (t * ·) (sum_card_fiberwise_eq_card_filter (S ×ˢ S) D (fun p => p.1 - p.2))
  _ ≤ t * (S ×ˢ S).card := Nat.mul_le_mul_left _ (card_filter_le ..)
  _ = _ := by rw [card_product]

/-- Distinct middle vertices give distinct ordered labels representing `d`. We use
this twice: first with edge sums as labels, then with popular differences as labels. -/
private theorem common_le_reps {α : Type*} (X : Finset α) (S : Finset G)
    (f g : α → G) {d : G} (hf : Function.Injective f) (hd : ∀ x, f x - g x = d) :
    (X.filter (fun x => f x ∈ S ∧ g x ∈ S)).card ≤ (diffReps S d).card := by
  apply card_le_card_of_injOn (fun x => (f x, g x))
  · intro x hx
    obtain ⟨_, hfx, hgx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mk_mem_product hfx hgx, hd x⟩
  · intro x _ y _ he
    exact hf (congrArg Prod.fst he)

/-- Explicit dense graph BSG bound. If at least `n²/k` pairs in `A × B` have
sum in `C`, where all three sets have size at most `n`, then a subset of at
least `n/(4k)` elements has difference constant at most `16384 k⁶`. -/
theorem dense_graph_bsg_explicit (k : ℕ) (hk : 1 ≤ k) (A B C : Finset G) (n : ℕ)
    (hn : 0 < n) (hA : A.card ≤ n) (hB : B.card ≤ n) (hC : C.card ≤ n)
    (he : n * n ≤ k * ((A ×ˢ B).filter (fun w => w.1 + w.2 ∈ C)).card) :
    ∃ A' ⊆ A, n ≤ (4 * k) * A'.card ∧ (A' - A').card ≤ (16384 * k ^ 6) * A'.card := by
  let P := (A - A).filter (fun d => n ≤ codegreeScale k * (diffReps C d).card)
  let good (a x : G) := a - x ∈ P
  have hP : P.card ≤ codegreeScale k * n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      _ ≤ codegreeScale k * (C.card * C.card) :=
        count_popular P C (fun _ hd => (mem_filter.mp hd).2)
      _ ≤ codegreeScale k * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hC hC)
      _ = _ := (Nat.mul_assoc ..).symm
  -- Each common neighbor b represents a − x by the two labels (a+b,x+b).
  have hbad (a : G) (ha : a ∈ A) (x : G) (hx : x ∈ A) (h : ¬good a x) :
      codegreeScale k * (B.filter (fun b => a + b ∈ C ∧ x + b ∈ C)).card ≤ n := by
    have hlt : codegreeScale k * (diffReps C (a - x)).card < n :=
      lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨sub_mem_sub ha hx, h'⟩))
    exact (Nat.mul_le_mul_left _ (common_le_reps B C (a + ·) (x + ·)
      (add_right_injective a) (add_sub_add_right_eq_sub a x))).trans hlt.le
  obtain ⟨X, hXA, hsize, hfew⟩ :=
    dense_neighborhood A B (fun a b => a + b ∈ C) good hk hn hA hB he hbad
  obtain ⟨U, hUX, hhalf, hcommon⟩ :=
    prune_rows X good (Nat.pos_of_mul_pos_left (hn.trans_le hsize)) hfew
  have half_bound {m : ℕ} (hm : X.card ≤ 2 * m) : n ≤ (4 * k) * m := calc
    _ ≤ (2 * k) * X.card := hsize
    _ ≤ (2 * k) * (2 * m) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring
  have hU := half_bound hhalf
  -- For fixed endpoints a,a', each shared good x represents a − a' in P − P.
  have hrepr (d : G) (hd : d ∈ U - U) : n ≤ (4 * k) * (diffReps P d).card := by
    obtain ⟨a, ha, a', ha', rfl⟩ := mem_sub.mp hd
    exact (half_bound (hcommon _ ha _ ha')).trans (Nat.mul_le_mul_left _
      (common_le_reps X P (a - ·) (a' - ·) sub_right_injective (sub_sub_sub_cancel_right a a')))
  have hdiff : (U - U).card ≤ (4 * k) * (codegreeScale k) ^ 2 * n := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    calc
      _ ≤ (4 * k) * (P.card * P.card) := count_popular (U - U) P hrepr
      _ ≤ (4 * k) * ((codegreeScale k * n) * (codegreeScale k * n)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hP)
      _ = _ := by ring
  refine ⟨U, hUX.trans hXA, hU, hdiff.trans ?_⟩
  calc
    _ ≤ (4 * k) * (codegreeScale k) ^ 2 * ((4 * k) * U.card) := Nat.mul_le_mul_left _ hU
    _ = _ := by unfold codegreeScale; ring

end DifferenceCounts

/-- Uniform Balog–Szemerédi–Gowers lemma for a dense restricted-sum graph in an
additive commutative group. The witnesses depend only on the density parameter `k`. -/
theorem dense_graph_bsg {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (hk : 1 ≤ k) :
    ∃ K L : ℕ, ∀ (A B C : Finset G) (n : ℕ), 0 < n → A.card ≤ n → B.card ≤ n → C.card ≤ n →
      n * n ≤ k * ((A ×ˢ B).filter (fun w => w.1 + w.2 ∈ C)).card →
      ∃ A' ⊆ A, n ≤ L * A'.card ∧ (A' - A').card ≤ K * A'.card :=
  ⟨16384 * k ^ 6, 4 * k, dense_graph_bsg_explicit k hk⟩

end Erdos101Research
