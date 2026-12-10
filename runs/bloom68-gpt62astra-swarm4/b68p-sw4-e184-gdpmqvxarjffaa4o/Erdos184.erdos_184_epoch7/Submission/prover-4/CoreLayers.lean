import FormalConjecturesUtil

/-!
# Robust cumulative neighbor layers in an expanding core

The first layer consists of the root and its actual neighbors. Every subsequent
step adds precisely the previously unreached vertices with at least `g`
choices in the preceding cumulative layer. No finiteness of the ambient
vertex type is required.
-/

namespace Erdos184.Core

open Finset
open scoped Classical BigOperators

variable {V : Type*} (G : SimpleGraph V)

/-- Retain `A` and add the vertices of `Q \ A` with at least `g` neighbors in `A`. -/
noncomputable def robustStep (Q A : Finset V) (g : ℕ) : Finset V :=
  A ∪ (Q \ A).filter (fun z ↦ g ≤ (A.filter (G.Adj z)).card)

/-- Cumulative layers rooted at `x`. Step zero to one is an ordinary neighbor
step; only later steps require `g` choices. -/
noncomputable def robustLayer (Q : Finset V) (x : V) (g : ℕ) : ℕ → Finset V
  | 0 => {x}
  | 1 => Q.filter (G.Adj x) ∪ {x}
  | i + 2 => robustStep G Q (robustLayer Q x g (i + 1)) g

@[simp] theorem robustLayer_zero (Q : Finset V) (x : V) (g : ℕ) :
    robustLayer G Q x g 0 = {x} := rfl

@[simp] theorem robustLayer_one (Q : Finset V) (x : V) (g : ℕ) :
    robustLayer G Q x g 1 = Q.filter (G.Adj x) ∪ {x} := rfl

/-- The threshold step applies from every positive layer onward. -/
theorem robustLayer_succ (Q : Finset V) (x : V) (g : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    robustLayer G Q x g (i + 1) = robustStep G Q (robustLayer G Q x g i) g := by
  cases i with
  | zero => omega
  | succ j => rfl

theorem robustLayer_mono (Q : Finset V) (x : V) (g : ℕ) :
    Monotone (robustLayer G Q x g) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  cases i with
  | zero => exact subset_union_right
  | succ j => exact subset_union_left

theorem robustLayer_subset {Q : Finset V} {x : V} (g : ℕ) (hx : x ∈ Q) (i : ℕ) :
    robustLayer G Q x g i ⊆ Q := by
  induction i with
  | zero => exact singleton_subset_iff.mpr hx
  | succ i ih =>
    cases i with
    | zero => exact union_subset (filter_subset ..) (singleton_subset_iff.mpr hx)
    | succ j => exact union_subset ih ((filter_subset ..).trans sdiff_subset)

/-- The exact membership test at a threshold step. In particular, the root's
direct neighbors do not have to satisfy the threshold on entering layer one. -/
theorem mem_robustLayer_new_iff {Q : Finset V} {x z : V} {g i : ℕ} (hi : 1 ≤ i) :
    z ∈ robustLayer G Q x g (i + 1) \ robustLayer G Q x g i ↔
      z ∈ Q ∧ z ∉ robustLayer G Q x g i ∧ g ≤ ((robustLayer G Q x g i).filter (G.Adj z)).card := by
  rw [robustLayer_succ G Q x g hi]
  simp only [robustStep, mem_sdiff, mem_union, mem_filter]
  tauto

theorem robustLayer_many_neighbors {Q : Finset V} {x : V} {g i : ℕ} {z : V} (hi : 1 ≤ i)
    (hz : z ∈ robustLayer G Q x g (i + 1) \ robustLayer G Q x g i) :
    g ≤ ((robustLayer G Q x g i).filter (G.Adj z)).card :=
  ((mem_robustLayer_new_iff G hi).mp hz).2.2

private lemma card_interedges_layer_sum (B A : Finset V) :
    (G.interedges B A).card = ∑ z ∈ B, (A.filter (G.Adj z)).card := by
  simp only [SimpleGraph.interedges_def, card_filter, sum_product]

/-- Apply the expansion assumption to a singleton inside the core. -/
theorem robustLayer_min_degree {Q : Finset V} {h : ℕ}
    (hexp : ∀ A ⊆ Q, h * min A.card (Q \ A).card ≤ (G.interedges A (Q \ A)).card)
    (hQ : 2 ≤ Q.card) {x : V} (hx : x ∈ Q) : h ≤ (Q.filter (G.Adj x)).card := by
  have hs : {x} ⊆ Q := singleton_subset_iff.mpr hx
  have hc := card_sdiff_add_card_eq_card hs
  rw [card_singleton] at hc
  have hcut := hexp {x} hs
  rw [card_singleton, min_eq_left (by omega), Nat.mul_one, card_interedges_layer_sum,
    sum_singleton] at hcut
  exact hcut.trans (card_le_card (filter_subset_filter _ sdiff_subset))

theorem robustLayer_one_card {Q : Finset V} {x : V} {h g : ℕ}
    (hexp : ∀ A ⊆ Q, h * min A.card (Q \ A).card ≤ (G.interedges A (Q \ A)).card)
    (hQ : 2 ≤ Q.card) (hx : x ∈ Q) : h ≤ (robustLayer G Q x g 1).card :=
  (robustLayer_min_degree G hexp hQ hx).trans (card_le_card subset_union_left)

/-- At most `|Q \ A|` neighbors can be lost by restricting the neighborhood to `A`. -/
private lemma degree_le_layer_add_outside (Q A : Finset V) (z : V) :
    (Q.filter (G.Adj z)).card ≤ (A.filter (G.Adj z)).card + (Q \ A).card := by
  refine (card_le_card (t := A.filter (G.Adj z) ∪ (Q \ A)) ?_).trans (card_union_le ..)
  intro v hv
  obtain ⟨hvQ, hadj⟩ := mem_filter.mp hv
  by_cases hvA : v ∈ A
  · exact mem_union_left _ (mem_filter.mpr ⟨hvA, hadj⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hvQ, hvA⟩)

/-- Count the cut vertex by vertex. Bad vertices cost at most `m * g` in
total; each good vertex contributes at most `m`. -/
private lemma layer_cut_upper (A B : Finset V) (g m : ℕ) (hA : A.card ≤ m) (hB : B.card ≤ m) :
    (G.interedges B A).card ≤ m * g +
      (B.filter (fun z ↦ g ≤ (A.filter (G.Adj z)).card)).card * m := by
  let d := fun z ↦ (A.filter (G.Adj z)).card
  let T := B.filter (fun z ↦ g ≤ d z)
  change _ ≤ m * g + T.card * m
  have hT : T ⊆ B := filter_subset ..
  have hbad : ∀ z ∈ B \ T, d z ≤ g := by
    intro z hz
    by_contra! hlt
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hlt.le⟩)
  calc
    (G.interedges B A).card = ∑ z ∈ B, d z := card_interedges_layer_sum G B A
    _ = (∑ z ∈ B \ T, d z) + ∑ z ∈ T, d z := (sum_sdiff hT).symm
    _ ≤ (∑ _z ∈ B \ T, g) + ∑ _z ∈ T, m :=
      add_le_add (sum_le_sum hbad) (sum_le_sum fun z _hz ↦ (card_filter_le A (G.Adj z)).trans hA)
    _ = (B \ T).card * g + T.card * m := by simp
    _ ≤ m * g + T.card * m :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hB)) _

/-- Once `A` has size at least `h`, a threshold step either finishes or
increases its size by at least `b`. Stated also for `A` not obtained via the
recursion. -/
theorem robustStep_growth {Q A : Finset V} {m h g b : ℕ}
    (hexp : ∀ C ⊆ Q, h * min C.card (Q \ C).card ≤ (G.interedges C (Q \ C)).card)
    (hQ : 2 ≤ Q.card) (hm : Q.card ≤ m) (hgsmall : 8 * m * g ≤ h ^ 2)
    (hbsmall : 8 * m * b ≤ h ^ 2) (hAQ : A ⊆ Q) (hA : h ≤ A.card) :
    robustStep G Q A g = Q ∨ A.card + b ≤ (robustStep G Q A g).card := by
  let B := Q \ A
  let T := B.filter (fun z ↦ g ≤ (A.filter (G.Adj z)).card)
  change A ∪ T = Q ∨ A.card + b ≤ (A ∪ T).card
  have hBQ : B ⊆ Q := sdiff_subset
  have hTB : T ⊆ B := filter_subset ..
  have hAm : A.card ≤ m := (card_le_card hAQ).trans hm
  have hBm : B.card ≤ m := (card_le_card hBQ).trans hm
  have hmpos : 0 < m := by omega
  by_cases hsmall : 2 * B.card ≤ h
  · -- The remainder is small: even losing every neighbor in it leaves enough choices.
    left
    have hg : 8 * g ≤ h := by
      apply Nat.le_of_mul_le_mul_right _ hmpos
      calc
        8 * g * m = 8 * m * g := by ring
        _ ≤ h ^ 2 := hgsmall
        _ ≤ h * m := by rw [pow_two]; exact Nat.mul_le_mul_left _ (hA.trans hAm)
    refine Finset.Subset.antisymm (union_subset hAQ (hTB.trans hBQ)) fun z hzQ ↦ ?_
    by_cases hzA : z ∈ A
    · exact mem_union_left _ hzA
    · apply mem_union_right _
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzQ, hzA⟩, ?_⟩
      have hdeg := robustLayer_min_degree G hexp hQ hzQ
      have hloss : (Q.filter (G.Adj z)).card ≤ (A.filter (G.Adj z)).card + B.card :=
        degree_le_layer_add_outside G Q A z
      omega
  · -- Both cut sides have at least half the threshold; a few good vertices cannot carry the cut.
    right
    have hcut := hexp B hBQ
    have hc : Q \ B = A := Finset.sdiff_sdiff_eq_self hAQ
    rw [hc] at hcut
    have hmin : h ≤ 2 * min B.card A.card := by
      rcases le_total B.card A.card with hle | hle
      · rw [min_eq_left hle]; omega
      · rw [min_eq_right hle]; omega
    have hlarge : h ^ 2 ≤ 2 * (G.interedges B A).card := calc
      h ^ 2 = h * h := pow_two h
      _ ≤ h * (2 * min B.card A.card) := Nat.mul_le_mul_left _ hmin
      _ = 2 * (h * min B.card A.card) := by ring
      _ ≤ 2 * (G.interedges B A).card := Nat.mul_le_mul_left _ hcut
    have hup : (G.interedges B A).card ≤ m * g + T.card * m := layer_cut_upper G A B g m hAm hBm
    have hmany : b ≤ T.card := by
      by_contra! hlt
      have ht : 8 * (T.card * m) < h ^ 2 := calc
        8 * (T.card * m) = (8 * m) * T.card := by ring
        _ < 8 * m * b := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
        _ ≤ h ^ 2 := hbsmall
      have hg : 8 * (m * g) ≤ h ^ 2 := by simpa only [Nat.mul_assoc] using hgsmall
      omega
    have hd : Disjoint A T := Disjoint.mono_right hTB disjoint_sdiff
    rw [card_union_of_disjoint hd]
    exact Nat.add_le_add_left hmany _

/-- All post-neighborhood steps grow by `b` unless they cover the core. -/
theorem robustLayer_growth {Q : Finset V} {x : V} {m h g b i : ℕ}
    (hexp : ∀ A ⊆ Q, h * min A.card (Q \ A).card ≤ (G.interedges A (Q \ A)).card)
    (hx : x ∈ Q) (hQ : 2 ≤ Q.card) (hm : Q.card ≤ m) (hgsmall : 8 * m * g ≤ h ^ 2)
    (hbsmall : 8 * m * b ≤ h ^ 2) (hi : 1 ≤ i) :
    robustLayer G Q x g (i + 1) = Q ∨
      (robustLayer G Q x g i).card + b ≤ (robustLayer G Q x g (i + 1)).card := by
  rw [robustLayer_succ G Q x g hi]
  apply robustStep_growth G hexp hQ hm hgsmall hbsmall (robustLayer_subset G g hx i)
  exact (robustLayer_one_card G hexp hQ hx).trans (card_le_card (robustLayer_mono G Q x g hi))

/-- Every vertex is reached by depth `m / b + 2`. Otherwise there would have
been `m / b + 1` growth steps, already accounting for more than `m` vertices. -/
theorem robustLayer_cover {Q : Finset V} {x : V} {m h g b : ℕ}
    (hexp : ∀ A ⊆ Q, h * min A.card (Q \ A).card ≤ (G.interedges A (Q \ A)).card)
    (hx : x ∈ Q) (hQ : 2 ≤ Q.card) (hm : Q.card ≤ m) (hb : 0 < b)
    (hgsmall : 8 * m * g ≤ h ^ 2) (hbsmall : 8 * m * b ≤ h ^ 2) :
    robustLayer G Q x g (m / b + 2) = Q := by
  let N := robustLayer G Q x g
  have hcount : ∀ k : ℕ, N (k + 1) = Q ∨ b * k ≤ (N (k + 1)).card := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rcases ih with hdone | hk
      · left
        refine Finset.Subset.antisymm (robustLayer_subset G g hx _) ?_
        calc
          Q = N (k + 1) := hdone.symm
          _ ⊆ N (k + 1 + 1) := robustLayer_mono G Q x g (Nat.le_succ _)
      · rcases robustLayer_growth G hexp hx hQ hm hgsmall hbsmall (i := k + 1) (by omega)
          with hdone | hgrow
        · exact Or.inl hdone
        · right
          rw [Nat.mul_succ]
          exact (Nat.add_le_add_right hk b).trans hgrow
  rcases hcount (m / b + 1) with hdone | hover
  · exact hdone
  · have hmax : (N (m / b + 1 + 1)).card ≤ m := (card_le_card (robustLayer_subset G g hx _)).trans hm
    have hstrict := Nat.lt_mul_div_succ m hb
    omega

/-- The first layer containing `z`, with default `0` for an unreached vertex.
By `robustLayer_cover`, the default is never used on the expanding core. -/
noncomputable def robustRank (Q : Finset V) (x : V) (g : ℕ) (z : V) : ℕ :=
  if h : ∃ i, z ∈ robustLayer G Q x g i then Nat.find h else 0

/-- A reached vertex belongs to its rank layer, and its rank is minimal. -/
theorem robustRank_spec {Q : Finset V} {x z : V} {g i : ℕ} (hz : z ∈ robustLayer G Q x g i) :
    z ∈ robustLayer G Q x g (robustRank G Q x g z) ∧ robustRank G Q x g z ≤ i := by
  have hh : ∃ j, z ∈ robustLayer G Q x g j := ⟨i, hz⟩
  rw [robustRank, dif_pos hh]
  exact ⟨Nat.find_spec hh, Nat.find_min' hh hz⟩

@[simp] theorem robustRank_root (Q : Finset V) (x : V) (g : ℕ) : robustRank G Q x g x = 0 :=
  Nat.eq_zero_of_le_zero (robustRank_spec G (show x ∈ robustLayer G Q x g 0 by simp)).2

theorem robustRank_zero_iff {Q : Finset V} {x z : V} {g i : ℕ} (hz : z ∈ robustLayer G Q x g i) :
    robustRank G Q x g z = 0 ↔ z = x := by
  constructor
  · intro hr
    have hmem := (robustRank_spec G hz).1
    simpa only [hr, robustLayer_zero, mem_singleton] using hmem
  · rintro rfl
    exact robustRank_root G Q _ g

theorem robustRank_one_adj {Q : Finset V} {x z : V} {g i : ℕ} (hz : z ∈ robustLayer G Q x g i)
    (hr : robustRank G Q x g z = 1) : G.Adj x z := by
  have hmem := (robustRank_spec G hz).1
  rw [hr, robustLayer_one, mem_union, mem_singleton] at hmem
  rcases hmem with h | rfl
  · exact (mem_filter.mp h).2
  · simp at hr

/-- A fixed set for the sampler: neighbors of `z` in the cumulative layer
immediately before its first entry. Use for vertices of rank at least two. -/
noncomputable def robustPrior (Q : Finset V) (x : V) (g : ℕ) (z : V) : Finset V :=
  (robustLayer G Q x g (robustRank G Q x g z - 1)).filter (G.Adj z)

/-- Every candidate lies in the core, is adjacent to `z`, and has smaller rank. -/
theorem robustPrior_spec {Q : Finset V} {x z w : V} {g : ℕ} (hx : x ∈ Q)
    (hr : 0 < robustRank G Q x g z) (hw : w ∈ robustPrior G Q x g z) :
    w ∈ Q ∧ G.Adj z w ∧ robustRank G Q x g w < robustRank G Q x g z := by
  obtain ⟨hwN, hwAdj⟩ := mem_filter.mp hw
  have hle := (robustRank_spec G hwN).2
  exact ⟨robustLayer_subset G g hx _ hwN, hwAdj, by omega⟩

theorem robustPrior_card {Q : Finset V} {x z : V} {g i : ℕ} (hz : z ∈ robustLayer G Q x g i)
    (hr : 2 ≤ robustRank G Q x g z) : g ≤ (robustPrior G Q x g z).card := by
  let j := robustRank G Q x g z - 1
  have hj : j + 1 = robustRank G Q x g z := by dsimp only [j]; omega
  have hpos : 1 ≤ j := by dsimp only [j]; omega
  have hnew : z ∈ robustLayer G Q x g (j + 1) \ robustLayer G Q x g j := by
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hj]; exact (robustRank_spec G hz).1
    · intro hzj
      have := (robustRank_spec G hzj).2
      omega
  exact robustLayer_many_neighbors G hpos hnew

/-- Forbid fewer than `g` candidate endpoints (including endpoints of forbidden
incident edges); a lower-rank neighbor remains. -/
theorem robustPrior_exists_avoiding {Q F : Finset V} {x z : V} {g i : ℕ}
    (hz : z ∈ robustLayer G Q x g i) (hr : 2 ≤ robustRank G Q x g z) (hF : F.card < g) :
    ∃ w ∈ robustPrior G Q x g z, w ∉ F :=
  exists_mem_notMem_of_card_lt_card (hF.trans_le (robustPrior_card G hz hr))

/-- Rank-based interface for a sampler or router, with one fixed neighbor set per
vertex. Instantiate `hcover` with `robustLayer_cover`. -/
theorem robustRank_of_cover {Q : Finset V} {x : V} {g D : ℕ}
    (hcover : robustLayer G Q x g D = Q) {z : V} (hz : z ∈ Q) :
    robustRank G Q x g z ≤ D ∧ (robustRank G Q x g z = 0 ↔ z = x) ∧
      (robustRank G Q x g z = 1 → G.Adj x z) ∧
      (2 ≤ robustRank G Q x g z → g ≤ (robustPrior G Q x g z).card) := by
  have hzD : z ∈ robustLayer G Q x g D := by rwa [hcover]
  exact ⟨(robustRank_spec G hzD).2, robustRank_zero_iff G hzD,
    robustRank_one_adj G hzD, robustPrior_card G hzD⟩

end Erdos184.Core
