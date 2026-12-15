import FormalConjecturesUtil

/-!
# A uniform sparse sumset estimate

A dense graph of sums gives a large subset with small difference set. We prove this by
finding a neighborhood in which most pairs have a popular difference, then counting
representations of differences again after pruning. For the resulting subset,
Plünnecke–Ruzsa and a pigeonhole argument force many translates along one progression
inside a set of bounded growth.
-/

namespace Four

open Finset
open scoped Pointwise NNRat

namespace AdditiveBound

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The representations of `d` in the difference set of `C`. -/
private def reps (C : Finset G) (d : G) : Finset (G × G) :=
  (C ×ˢ C).filter fun p => p.1 - p.2 = d

private lemma sum_reps (C P : Finset G) : ∑ d ∈ P, #(reps C d) ≤ #C * #C := by
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter (C ×ˢ C) P (fun p => p.1 - p.2)]
  exact (card_filter_le _ _).trans_eq (card_product _ _)

/-- Popular differences have at least `n / M` representations. -/
private def popular (C : Finset G) (n M : ℕ) : Finset G :=
  (C - C).filter fun d => n ≤ M * #(reps C d)

private lemma card_popular {C : Finset G} {n : ℕ} (hn : 0 < n) (hC : #C ≤ n) (M : ℕ) :
    #(popular C n M) ≤ M * n := by
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    #(popular C n M) * n = ∑ _d ∈ popular C n M, n := by simp
    _ ≤ ∑ d ∈ popular C n M, M * #(reps C d) :=
      sum_le_sum fun _ hd => (mem_filter.mp hd).2
    _ = M * ∑ d ∈ popular C n M, #(reps C d) := (mul_sum ..).symm
    _ ≤ M * (n * n) := Nat.mul_le_mul_left _ ((sum_reps C _).trans (Nat.mul_le_mul hC hC))
    _ = _ := (mul_assoc ..).symm

private def bad (P U : Finset G) : Finset (G × G) :=
  (U ×ˢ U).filter fun p => p.1 - p.2 ∉ P

private def neighbors (A C : Finset G) (b : G) : Finset G :=
  A.filter fun a => a + b ∈ C

private lemma edge_count (A B C : Finset G) :
    #((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C) = ∑ b ∈ B, #(neighbors A C b) := by
  rw [card_filter, sum_product, sum_comm]
  simp only [neighbors, card_filter]

/-- A common neighbor gives a representation of the difference of its two endpoints. -/
private lemma few_common_neighbors (B C : Finset G) {n M : ℕ} {x y : G}
    (h : x - y ∉ popular C n M) :
    M * #(B.filter fun b => x + b ∈ C ∧ y + b ∈ C) ≤ n := by
  by_cases hd : x - y ∈ C - C
  · have hsmall : M * #(reps C (x - y)) < n :=
      lt_of_not_ge fun h' => h (mem_filter.mpr ⟨hd, h'⟩)
    refine le_trans (Nat.mul_le_mul_left _ ?_) hsmall.le
    refine card_le_card_of_injOn (fun b => (x + b, y + b)) ?_ ?_
    · intro b hb
      obtain ⟨hx, hy⟩ := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mk_mem_product hx hy, add_sub_add_right_eq_sub ..⟩
    · exact fun _ _ _ _ he => add_left_cancel (Prod.ext_iff.mp he).1
  · have he : (B.filter fun b => x + b ∈ C ∧ y + b ∈ C) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hx, hy⟩ := (mem_filter.mp hb).2
      exact hd (mem_sub.mpr ⟨_, hx, _, hy, add_sub_add_right_eq_sub ..⟩)
    simp [he]

/-- Double count triples consisting of a bad pair and one of its common neighbors. -/
private lemma sum_bad {A : Finset G} (B C : Finset G) {n : ℕ} (hA : #A ≤ n) (M : ℕ) :
    M * ∑ b ∈ B, #(bad (popular C n M) (neighbors A C b)) ≤ n * n * n := by
  let P := popular C n M
  let R (b : G) (p : G × G) := p.1 + b ∈ C ∧ p.2 + b ∈ C
  have hcount (b : G) : bad P (neighbors A C b) = bipartiteAbove R (bad P A) b := by
    ext p
    simp only [bad, neighbors, mem_filter, mem_product, mem_bipartiteAbove, R]
    tauto
  change M * ∑ b ∈ B, #(bad P (neighbors A C b)) ≤ _
  simp_rw [hcount]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R, mul_sum]
  calc
    _ ≤ ∑ _p ∈ bad P A, n :=
      sum_le_sum fun _ hp => few_common_neighbors B C (mem_filter.mp hp).2
    _ = #(bad P A) * n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ <|
      (card_filter_le _ _).trans ((card_product A A).le.trans (Nat.mul_le_mul hA hA))

private def cutoff (q : ℕ) := 8 * ((2 * q) * (2 * q))

/-- Average the neighborhood size with a penalty for every bad pair. -/
private lemma good_neighborhood {A B C : Finset G} {n q : ℕ}
    (hn : 0 < n) (hA : #A ≤ n) (hB : #B ≤ n)
    (hd : n * n < q * #((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C)) :
    ∃ U ⊆ A, n ≤ 2 * q * #U ∧ 8 * #(bad (popular C n (cutoff q)) U) ≤ #U * #U := by
  let M := cutoff q
  let P := popular C n M
  rw [edge_count] at hd
  have hsum : (∑ b ∈ B, (n * n + M * #(bad P (neighbors A C b)))) <
      ∑ b ∈ B, 2 * q * n * #(neighbors A C b) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum]
    have h := Nat.mul_lt_mul_of_pos_right hd hn
    calc
      _ ≤ n * n * n + n * n * n := Nat.add_le_add
        ((Nat.mul_le_mul_right (n * n) hB).trans_eq (mul_assoc n n n).symm) (sum_bad B C hA M)
      _ < _ := (Nat.add_lt_add h h).trans_eq (by ring)
  obtain ⟨b, _, hb⟩ := exists_lt_of_sum_lt hsum
  let U := neighbors A C b
  change n * n + M * #(bad P U) < 2 * q * n * #U at hb
  have hlarge : n < 2 * q * #U := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    exact ((Nat.le_add_right ..).trans_lt hb).trans_eq (by ring)
  refine ⟨U, filter_subset _ _, hlarge.le, ?_⟩
  have ht : 0 < 2 * q := Nat.pos_of_mul_pos_right (hn.trans hlarge)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ht ht)
  calc
    _ = M * #(bad P U) := by unfold P M cutoff; ring
    _ ≤ 2 * q * n * #U := (Nat.le_add_left ..).trans hb.le
    _ ≤ 2 * q * (2 * q * #U) * #U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlarge.le)
    _ = _ := by ring

private def misses (P U : Finset G) (a : G) : Finset G :=
  U.filter fun u => a - u ∉ P

/-- Discard the vertices with more than a quarter of the neighborhood as bad partners. -/
private lemma prune {P U : Finset G} (hU : 0 < #U) (hbad : 8 * #(bad P U) ≤ #U * #U) :
    ∃ X ⊆ U, #U ≤ 2 * #X ∧ ∀ a ∈ X, 4 * #(misses P U a) ≤ #U := by
  let p (a : G) := 4 * #(misses P U a) ≤ #U
  let X := U.filter p
  let Y := U.filter fun a => ¬p a
  have hb : #(bad P U) = ∑ a ∈ U, #(misses P U a) := by
    unfold bad
    rw [card_filter, sum_product]
    simp only [misses, card_filter]
  have hsum : #Y * #U ≤ 4 * #(bad P U) := by
    calc
      #Y * #U = ∑ _a ∈ Y, #U := by simp
      _ ≤ ∑ a ∈ Y, 4 * #(misses P U a) :=
        sum_le_sum fun _ ha => (lt_of_not_ge (mem_filter.mp ha).2).le
      _ ≤ ∑ a ∈ U, 4 * #(misses P U a) := sum_le_sum_of_subset (filter_subset _ _)
      _ = _ := by rw [hb, mul_sum]
  have hY : 2 * #Y ≤ #U := by
    apply Nat.le_of_mul_le_mul_right _ hU
    rw [mul_assoc]
    omega
  have hpart : #X + #Y = #U := card_filter_add_card_filter_not p
  exact ⟨X, filter_subset _ _, by omega, fun _ ha => (mem_filter.mp ha).2⟩

/-- Each common good partner gives a different representation in `P - P`. -/
private lemma many_reps {P U X : Finset G} (hX : ∀ a ∈ X, 4 * #(misses P U a) ≤ #U)
    {d : G} (hd : d ∈ X - X) : #U ≤ 2 * #(reps P d) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hd
  let S := misses P U a ∪ misses P U b
  have hs : #(U \ S) ≤ #(reps P (a - b)) := by
    refine card_le_card_of_injOn (fun u => (a - u, b - u)) ?_ ?_
    · intro u hu
      obtain ⟨huU, huS⟩ := mem_sdiff.mp hu
      have hau : a - u ∈ P := by
        by_contra h
        exact huS (mem_union.mpr (.inl (mem_filter.mpr ⟨huU, h⟩)))
      have hbu : b - u ∈ P := by
        by_contra h
        exact huS (mem_union.mpr (.inr (mem_filter.mpr ⟨huU, h⟩)))
      exact mem_filter.mpr ⟨mk_mem_product hau hbu, sub_sub_sub_cancel_right ..⟩
    · exact fun _ _ _ _ he => sub_right_inj.mp (Prod.ext_iff.mp he).1
  have hsub : S ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcount := card_sdiff_add_card_eq_card hsub
  have hS : #S ≤ #(misses P U a) + #(misses P U b) := card_union_le _ _
  have ha' := hX a ha
  have hb' := hX b hb
  omega

private def growth (q : ℕ) := 4 * (cutoff q * (2 * q)) ^ 2

/-- A dense restricted sumset forces a large subset with bounded difference growth. -/
private lemma small_diff {A B C : Finset G} {n q : ℕ} (hn : 0 < n)
    (hA : #A ≤ n) (hB : #B ≤ n) (hC : #C ≤ n)
    (hd : n * n < q * #((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C)) :
    ∃ X ⊆ A, n ≤ 4 * q * #X ∧ #(X - X) ≤ growth q * #X := by
  let P := popular C n (cutoff q)
  let L := cutoff q * (2 * q)
  obtain ⟨U, hUA, hlarge, hbad⟩ := good_neighborhood hn hA hB hd
  have hU := Nat.pos_of_mul_pos_left (hn.trans_le hlarge)
  have hP : #P ≤ L * #U := (card_popular hn hC (cutoff q)).trans
    ((Nat.mul_le_mul_left _ hlarge).trans_eq (mul_assoc ..).symm)
  obtain ⟨X, hXU, hsize, hX⟩ := prune hU hbad
  have hdiff : #(X - X) ≤ 2 * L ^ 2 * #U := by
    apply Nat.le_of_mul_le_mul_right _ hU
    calc
      #(X - X) * #U = ∑ _d ∈ X - X, #U := by simp
      _ ≤ ∑ d ∈ X - X, 2 * #(reps P d) := sum_le_sum fun _ hd => many_reps hX hd
      _ = 2 * ∑ d ∈ X - X, #(reps P d) := (mul_sum ..).symm
      _ ≤ 2 * (#P * #P) := Nat.mul_le_mul_left _ (sum_reps P _)
      _ ≤ 2 * ((L * #U) * (L * #U)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hP hP)
      _ = _ := by ring
  refine ⟨X, hXU.trans hUA, ?_, ?_⟩
  · exact hlarge.trans ((Nat.mul_le_mul_left _ hsize).trans_eq (by ring))
  · change #(X - X) ≤ 4 * L ^ 2 * #X
    exact hdiff.trans ((Nat.mul_le_mul_left _ hsize).trans_eq (by ring))

/-- Pass from one difference estimate to all iterated sums and differences. -/
private lemma iterated_growth {X : Finset G} {K : ℕ} (hX : X.Nonempty)
    (hK : #(X - X) ≤ K * #X) (m n : ℕ) :
    #(m • X - n • X) ≤ K ^ (m + n) * #X := by
  have hp : (0 : ℚ≥0) < #X := by exact_mod_cast card_pos.mpr hX
  have hr : (#(X - X) : ℚ≥0) / #X ≤ K := (div_le_iff₀ hp).mpr (by exact_mod_cast hK)
  have h : (#(m • X - n • X) : ℚ≥0) ≤ (K : ℚ≥0) ^ (m + n) * #X :=
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X m n).trans (by gcongr)
  exact_mod_cast h

private def boxBound (K k : ℕ) := ∏ i : Fin k, K ^ (i.val + 1)

/-- Send `(x, u)` to the vector `i ↦ i • x + u i`. The coordinates each land in a
small sumset. A collision gives the same nonzero difference working at every index. -/
private lemma collision {X : Finset G} {K k : ℕ} (hX : X.Nonempty)
    (hK : #(X - X) ≤ K * #X) (hlarge : boxBound K k < #X) :
    ∃ d : G, d ≠ 0 ∧ ∀ j ∈ range k, j • d ∈ X - X := by
  let S : Finset (G × (Fin k → G)) := X ×ˢ Fintype.piFinset fun _ : Fin k => X
  let T : Finset (Fin k → G) := Fintype.piFinset fun i : Fin k => (i.val + 1) • X
  let f (p : G × (Fin k → G)) (i : Fin k) := i.val • p.1 + p.2 i
  have hf : Set.MapsTo f S T := by
    rintro ⟨x, u⟩ hp
    obtain ⟨hx, hu⟩ := mem_product.mp hp
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [succ_nsmul]
    exact add_mem_add (nsmul_mem_nsmul hx) (Fintype.mem_piFinset.mp hu i)
  have hsum (m : ℕ) : #(m • X) ≤ K ^ m * #X := by
    simpa only [zero_smul, sub_zero, Nat.add_zero] using iterated_growth hX hK m 0
  have hsmall : #T < #S := by
    unfold T S
    rw [card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    calc
      _ ≤ ∏ i : Fin k, (K ^ (i.val + 1) * #X) := prod_le_prod' fun _ _ => hsum _
      _ = boxBound K k * ∏ _i : Fin k, #X := prod_mul_distrib
      _ < _ := Nat.mul_lt_mul_of_pos_right hlarge (prod_pos fun _ _ => card_pos.mpr hX)
  obtain ⟨⟨x, u⟩, hx, ⟨y, v⟩, hy, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hsmall hf
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (Prod.ext rfl (funext fun i => add_left_cancel (congrFun he i)))
  refine ⟨x - y, sub_ne_zero.mpr hxy, ?_⟩
  intro j hj
  let i : Fin k := ⟨j, mem_range.mp hj⟩
  have e : j • x + u i = j • y + v i := congrFun he i
  rw [smul_sub, sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _))]
  exact sub_mem_sub (Fintype.mem_piFinset.mp (mem_product.mp hy).2 i)
    (Fintype.mem_piFinset.mp (mem_product.mp hx).2 i)

/-- Every translate is in `X + X - X`, and no point belongs to more than four
of the translates (use the progression starting at that point with step `-d`). -/
private lemma count_translates {A X : Finset G} {k : ℕ} {d : G} (hXA : X ⊆ A)
    (hs : ∀ (x d : G), d ≠ 0 → ∀ s : Finset ℕ,
      (∀ j ∈ s, x + j • d ∈ A) → #s ≤ 4)
    (hd : d ≠ 0) (hmem : ∀ j ∈ range k, j • d ∈ X - X) :
    k * #X ≤ #(X + X - X) * 4 := by
  rw [← card_range k]
  refine card_mul_le_card_mul (fun (j : ℕ) (z : G) => z + j • (-d) ∈ X) ?_ ?_
  · intro j hj
    refine card_le_card_of_injOn (fun a => a + j • d) ?_ (fun _ _ _ _ => add_right_cancel)
    intro a ha
    apply (mem_bipartiteAbove _).mpr
    constructor
    · obtain ⟨b, hb, c, hc, he⟩ := mem_sub.mp (hmem j hj)
      change a + j • d ∈ X + X - X
      rw [← he, ← add_sub_assoc]
      exact sub_mem_sub (add_mem_add ha hb) hc
    · rw [smul_neg, add_neg_cancel_right]
      exact ha
  · intro z _
    exact hs z (-d) (neg_ne_zero.mpr hd) _ fun _ hj =>
      hXA ((mem_bipartiteBelow _).mp hj).2

/-- The sparse progression hypothesis bounds the cardinality of any subset of
bounded difference growth by a constant depending only on that growth. -/
private lemma bounded_size {A X : Finset G} {K : ℕ} (hXA : X ⊆ A)
    (hs : ∀ (x d : G), d ≠ 0 → ∀ s : Finset ℕ,
      (∀ j ∈ s, x + j • d ∈ A) → #s ≤ 4)
    (hK : #(X - X) ≤ K * #X) : #X ≤ boxBound K (4 * K ^ 3 + 1) := by
  by_contra! hlarge
  have hX : X.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hlarge)
  have ht : #(X + X - X) ≤ K ^ 3 * #X := by
    simpa only [two_nsmul, one_nsmul] using iterated_growth hX hK 2 1
  obtain ⟨d, hd, hmem⟩ := collision hX hK hlarge
  have hc := count_translates hXA hs hd hmem
  have hcontra : (4 * K ^ 3 + 1) * #X ≤ 4 * K ^ 3 * #X :=
    hc.trans ((Nat.mul_le_mul_right 4 ht).trans_eq (by ring))
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right hcontra (card_pos.mpr hX))

end AdditiveBound

open AdditiveBound in
/-- Uniformly over the group, the number of pairs summing into `C` is `o(n²)` if
there are at most four indices of `A` along every nonconstant progression. -/
theorem additive_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {G : Type} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G] {n : ℕ},
      N ≤ n → ∀ A B C : Finset G, A.card ≤ n → B.card ≤ n → C.card ≤ n →
      (∀ (x d : G), d ≠ 0 → ∀ s : Finset ℕ, (∀ j ∈ s, x + j • d ∈ A) → s.card ≤ 4) →
      (((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C).card : ℝ) < δ * n ^ 2 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
  have hqδ : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδ).mp hq
  let K := growth q
  let L := boxBound K (4 * K ^ 3 + 1)
  refine ⟨4 * q * L + 1, ?_⟩
  intro G _ _ _ n hn A B C hA hB hC hs
  have hnpos := Nat.zero_lt_of_lt (Nat.succ_le_iff.mp hn)
  by_contra! h
  have hd : n * n < q * #((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C) := by
    have h' : (n : ℝ) * n < (q : ℝ) * #((A ×ˢ B).filter fun p => p.1 + p.2 ∈ C) := by
      calc
        (n : ℝ) * n = 1 * (n : ℝ) ^ 2 := by ring
        _ < (q * δ) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right hqδ (pow_pos (Nat.cast_pos.mpr hnpos) _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    exact_mod_cast h'
  obtain ⟨X, hXA, hsize, hdif⟩ := small_diff hnpos hA hB hC hd
  have hmax : #X ≤ L := bounded_size hXA hs hdif
  exact Nat.not_succ_le_self _ (hn.trans (hsize.trans (Nat.mul_le_mul_left _ hmax)))

end Four
