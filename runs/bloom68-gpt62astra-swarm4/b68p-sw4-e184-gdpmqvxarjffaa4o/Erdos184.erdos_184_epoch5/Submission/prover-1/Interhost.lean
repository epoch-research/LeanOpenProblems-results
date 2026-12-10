import Submission.HighminBase

/-! # Favorite hosts and rare edges outside a small outlier set -/

open Finset SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

open scoped Classical in
private noncomputable def hostDegree (G : SimpleGraph V) (x : V) (C : Finset V) : ℕ :=
  ((G.neighborFinset x) ∩ C).card

open scoped Classical in
/-- Count walks `u-x-v` with ends in `A` and `B`, first by their middle vertex,
then by their ordered pair of ends. -/
private theorem host_walks (G : SimpleGraph V) (A B : Finset V) :
    ∑ x, hostDegree G x A * hostDegree G x B =
      ∑ u ∈ A, ∑ v ∈ B, ((G.neighborFinset u) ∩ (G.neighborFinset v)).card := by
  let a (u x : V) : ℕ := if G.Adj u x then 1 else 0
  have expand (x : V) (C : Finset V) : hostDegree G x C = ∑ u ∈ C, a u x := by
    dsimp only [hostDegree, a]
    rw [← card_filter]
    exact congrArg Finset.card (by ext u; simp [G.adj_comm, and_comm])
  have common (u v : V) : ∑ x, a u x * a v x =
      ((G.neighborFinset u) ∩ (G.neighborFinset v)).card := by
    calc
      ∑ x, a u x * a v x = ∑ x : V, (if G.Adj u x ∧ G.Adj v x then 1 else 0 : ℕ) :=
        sum_congr rfl fun x _ ↦ by by_cases h : G.Adj u x <;> simp [a, h]
      _ = _ := by
        rw [← card_filter]
        exact congrArg Finset.card (by ext x; simp)
  simp only [expand, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ ↦ common u v

open scoped Classical in
/-- An ordered pair in distinct hosts has fewer than `t` common neighbors.
Disjointness ensures there are at most `|V|²` ordered pairs to charge. -/
private theorem interhost_products (G : SimpleGraph V) {k t : ℕ} {Cs : Finset (Finset V)}
    (hC : HostFamily (codeG G t) k Cs) :
    ∑ x, ∑ A ∈ Cs, ∑ B ∈ Cs.erase A, hostDegree G x A * hostDegree G x B ≤
      Fintype.card V * Fintype.card V * t := by
  have pair_bound {A B : Finset V} (hA : A ∈ Cs) (hB : B ∈ Cs) (hne : A ≠ B) :
      ∑ x, hostDegree G x A * hostDegree G x B ≤ A.card * B.card * t := by
    rw [host_walks]
    calc
      ∑ u ∈ A, ∑ v ∈ B, ((G.neighborFinset u) ∩ (G.neighborFinset v)).card ≤
          ∑ _u ∈ A, ∑ _v ∈ B, t := by
        refine sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦ ?_
        have huv : u ≠ v := by
          rintro rfl
          exact disjoint_left.mp (hC.disj hA hB hne) hu hv
        exact Nat.le_of_not_le fun h ↦ hC.nonadj A hA B hB hne u hu v hv ⟨huv, h⟩
      _ = _ := by simp [Nat.mul_assoc]
  have pack : ∑ A ∈ Cs, A.card ≤ Fintype.card V := calc
    ∑ A ∈ Cs, A.card = (Cs.biUnion id).card := (card_biUnion hC.disj).symm
    _ ≤ _ := card_le_univ _
  calc
    ∑ x, ∑ A ∈ Cs, ∑ B ∈ Cs.erase A, hostDegree G x A * hostDegree G x B =
        ∑ A ∈ Cs, ∑ B ∈ Cs.erase A, ∑ x, hostDegree G x A * hostDegree G x B := by
      rw [sum_comm]
      exact sum_congr rfl fun A _ ↦ sum_comm
    _ ≤ ∑ A ∈ Cs, ∑ B ∈ Cs.erase A, A.card * B.card * t :=
      sum_le_sum fun _ hA ↦ sum_le_sum fun _ hB ↦
        pair_bound hA (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm
    _ ≤ ∑ A ∈ Cs, ∑ B ∈ Cs, A.card * B.card * t :=
      sum_le_sum fun A _ ↦ sum_le_sum_of_subset (erase_subset A Cs)
    _ = (∑ A ∈ Cs, A.card) * (∑ B ∈ Cs, B.card) * t := by
      rw [sum_mul_sum]
      simp only [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul pack pack)

open scoped Classical in
/-- Except for separator vertices, every neighbor is counted in some host. -/
private theorem degree_le_host_sum (G : SimpleGraph V) (Cs : Finset (Finset V)) (x : V) :
    G.degree x ≤ (∑ C ∈ Cs, hostDegree G x C) + (sep Cs).card := by
  have sub : G.neighborFinset x ⊆ (Cs.biUnion fun C ↦ G.neighborFinset x ∩ C) ∪ sep Cs := by
    intro y hy
    by_cases h : y ∈ Cs.biUnion id
    · obtain ⟨C, hC, hyC⟩ := mem_biUnion.mp h
      exact mem_union_left _ (mem_biUnion.mpr ⟨C, hC, mem_inter.mpr ⟨hy, hyC⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, h⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right card_biUnion_le _))

open scoped Classical in
/-- The total number of neighbors in hosts other than the favorite is small. -/
private theorem nonfavorite_sum (G : SimpleGraph V) {k : ℕ} (hk : 64 ≤ k)
    (hN : Fintype.card V ≤ 2 * k ^ 1000) (hd : ∀ x, k ^ 999 ≤ G.degree x)
    {Cs : Finset (Finset V)} (hC : HostFamily (codeG G (k ^ 100)) k Cs)
    (f : V → Finset V) (hf : ∀ x, f x ∈ Cs)
    (hmax : ∀ x C, C ∈ Cs → hostDegree G x C ≤ hostDegree G x (f x)) :
    ∑ x, ∑ C ∈ Cs.erase (f x), hostDegree G x C ≤ 8 * k ^ 1101 := by
  let D (x : V) := ∑ C ∈ Cs, hostDegree G x C
  let m (x : V) := ∑ C ∈ Cs.erase (f x), hostDegree G x C
  have hk₁ : 1 ≤ k := by omega
  have hs : 2 * (sep Cs).card ≤ k ^ 999 := calc
    2 * (sep Cs).card ≤ k * k ^ 964 := Nat.mul_le_mul (by omega) hC.sep_le
    _ = k ^ 965 := by simpa only [Nat.reduceAdd] using (pow_succ' k 964).symm
    _ ≤ _ := pow_le_pow_right' hk₁ (by decide : 965 ≤ 999)
  have lower (x : V) : k ^ 999 ≤ 2 * D x := by
    have hcov : G.degree x ≤ D x + (sep Cs).card := degree_le_host_sum G Cs x
    have hdeg := hd x
    omega
  -- Erasing the favorite leaves the smallest possible sum after one erasure.
  have pointwise (x : V) : D x * m x ≤
      ∑ A ∈ Cs, ∑ B ∈ Cs.erase A, hostDegree G x A * hostDegree G x B := by
    dsimp only [D]
    rw [sum_mul]
    refine sum_le_sum fun A hA ↦ ?_
    rw [← mul_sum]
    apply Nat.mul_le_mul_left
    have e₁ := sum_erase_add Cs (hostDegree G x) (hf x)
    have e₂ := sum_erase_add Cs (hostDegree G x) hA
    have h := hmax x A hA
    dsimp only [m]
    omega
  have weighted : ∑ x, D x * m x ≤ Fintype.card V * Fintype.card V * k ^ 100 :=
    (sum_le_sum fun x _ ↦ pointwise x).trans (interhost_products G hC)
  refine Nat.le_of_mul_le_mul_left (c := k ^ 999) ?_ (pow_pos hk₁ _)
  calc
    k ^ 999 * ∑ x, m x = ∑ x, k ^ 999 * m x := mul_sum ..
    _ ≤ ∑ x, (2 * D x) * m x := sum_le_sum fun x _ ↦ Nat.mul_le_mul_right _ (lower x)
    _ = 2 * ∑ x, D x * m x := by simp only [mul_sum, Nat.mul_assoc]
    _ ≤ 2 * (Fintype.card V * Fintype.card V * k ^ 100) := Nat.mul_le_mul_left _ weighted
    _ ≤ 2 * ((2 * k ^ 1000) * (2 * k ^ 1000) * k ^ 100) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hN hN))
    _ = k ^ 999 * (8 * k ^ 1101) := by ring

open scoped Classical in
/-- Charge a rare edge off the separator to an endpoint which does not favor
its other endpoint's host. The sum of degrees counts both orientations. -/
private theorem rare_degree_sum (G : SimpleGraph V) {Cs : Finset (Finset V)}
    (c f : V → Finset V) (hc : ∀ x, c x ∈ Cs) (hcx : ∀ x, x ∉ sep Cs → x ∈ c x) :
    ∑ x, (away (rare G c f) (sep Cs)).degree x ≤
      2 * ∑ x, ∑ C ∈ Cs.erase (f x), hostDegree G x C := by
  let R := away (rare G c f) (sep Cs)
  let out (x : V) := univ.filter fun y ↦ R.Adj x y ∧ f x ≠ c y
  let inc (x : V) := univ.filter fun y ↦ x ∈ out y
  have charge (x : V) : R.degree x ≤ (out x).card + (inc x).card := by
    have sub : R.neighborFinset x ⊆ out x ∪ inc x := by
      intro y hy
      have h := (R.mem_neighborFinset x y).mp hy
      rcases h.1.2.2 with hxy | hyx
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h, hxy⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
          mem_filter.mpr ⟨mem_univ _, R.adj_symm h, hyx⟩⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  have flip : ∑ x, (inc x).card = ∑ x, (out x).card := calc
    ∑ x, (inc x).card = ∑ x : V, ∑ y : V, (if x ∈ out y then 1 else 0 : ℕ) :=
      sum_congr rfl fun x _ ↦ card_filter _ _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ (card_eq_sum_ite (subset_univ (out y))).symm
  have out_le (x : V) : (out x).card ≤ ∑ C ∈ Cs.erase (f x), hostDegree G x C := by
    have sub : out x ⊆ (Cs.erase (f x)).biUnion fun C ↦ G.neighborFinset x ∩ C := by
      intro y hy
      obtain ⟨h, hxy⟩ := (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨c y, mem_erase.mpr ⟨hxy.symm, hc y⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr h.1.1, hcx y h.2.2⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  calc
    ∑ x, R.degree x ≤ ∑ x, ((out x).card + (inc x).card) := sum_le_sum fun x _ ↦ charge x
    _ = 2 * ∑ x, (out x).card := by rw [sum_add_distrib, flip, two_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun x _ ↦ out_le x)

open scoped Classical in
/-- Delete the vertices of degree greater than `t` in the graph already
restricted away from `S`. The degree sum pays `t` for every deletion. -/
private theorem prune_away (G : SimpleGraph V) (S : Finset V) (t : ℕ) :
    ∃ B : Finset V, B.card * t ≤ ∑ x, (away G S).degree x ∧
      ∀ x, (away G (S ∪ B)).degree x ≤ t := by
  let R := away G S
  let B := univ.filter fun x ↦ t < R.degree x
  refine ⟨B, ?_, ?_⟩
  · calc
      B.card * t = ∑ _x ∈ B, t := by simp
      _ ≤ ∑ x ∈ B, R.degree x := sum_le_sum fun x hx ↦ ((mem_filter.mp hx).2).le
      _ ≤ ∑ x, R.degree x := sum_le_sum_of_subset (subset_univ B)
  · have sub : away G (S ∪ B) ≤ R := by
      intro x y h
      exact ⟨h.1, fun hx ↦ h.2.1 (mem_union_left _ hx), fun hy ↦ h.2.2 (mem_union_left _ hy)⟩
    intro x
    by_cases hx : x ∈ B
    · have hiso : (away G (S ∪ B)).IsIsolated x := fun _ h ↦ h.2.1 (mem_union_right _ hx)
      rw [hiso.degree_eq_zero]
      exact Nat.zero_le _
    · exact (degree_le_of_le sub).trans
        (Nat.le_of_not_gt fun h ↦ hx (mem_filter.mpr ⟨mem_univ _, h⟩))

open scoped Classical in
/-- Assign a containing host off the separator and a favorite host at every
vertex. After removing a small outlier set, all remaining rare degrees are small. -/
theorem favorite_partition {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : 64 ≤ k) (hN : Fintype.card V ≤ 2 * k ^ 1000) (hd : ∀ x, k ^ 999 ≤ G.degree x)
    {Cs : Finset (Finset V)} (hC : HostFamily (codeG G (k ^ 100)) k Cs) :
    ∃ (c f : V → Finset V) (B : Finset V),
      (∀ x, c x ∈ Cs) ∧ (∀ x, f x ∈ Cs) ∧ (∀ x, x ∉ sep Cs → x ∈ c x) ∧
      B.card ≤ k ^ 947 ∧ (∀ x, (away (rare G c f) (sep Cs ∪ B)).degree x ≤ k ^ 160) := by
  have containing (x : V) : ∃ C ∈ Cs, x ∉ sep Cs → x ∈ C := by
    by_cases h : x ∈ Cs.biUnion id
    · obtain ⟨C, hC, hx⟩ := mem_biUnion.mp h
      exact ⟨C, hC, fun _ ↦ hx⟩
    · obtain ⟨C, hmem⟩ := hC.ne
      exact ⟨C, hmem, fun hx ↦ False.elim (hx (mem_sdiff.mpr ⟨mem_univ _, h⟩))⟩
  choose c hc hcx using containing
  choose f hf hmax using fun x : V ↦ exists_max_image Cs (hostDegree G x) hC.ne
  obtain ⟨B, hB, hdeg⟩ := prune_away (rare G c f) (sep Cs) (k ^ 160)
  refine ⟨c, f, B, hc, hf, hcx, ?_, hdeg⟩
  have hk₁ : 1 ≤ k := by omega
  refine Nat.le_of_mul_le_mul_right (c := k ^ 160) ?_ (pow_pos hk₁ _)
  calc
    B.card * k ^ 160 ≤ ∑ x, (away (rare G c f) (sep Cs)).degree x := hB
    _ ≤ 2 * ∑ x, ∑ C ∈ Cs.erase (f x), hostDegree G x C := rare_degree_sum G c f hc hcx
    _ ≤ 2 * (8 * k ^ 1101) := Nat.mul_le_mul_left _ (nonfavorite_sum G hk hN hd hC f hf hmax)
    _ = 16 * k ^ 1101 := by rw [← Nat.mul_assoc]
    _ ≤ k * k ^ 1101 := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ 1102 := by simpa only [Nat.reduceAdd] using (pow_succ' k 1101).symm
    _ ≤ k ^ (947 + 160) := pow_le_pow_right' hk₁ (by decide : 1102 ≤ 947 + 160)
    _ = k ^ 947 * k ^ 160 := pow_add ..

end Erdos184.Highmin
