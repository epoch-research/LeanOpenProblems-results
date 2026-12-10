import Submission.CfsModel

/-! # Layers with many predecessor neighbors in an expanding vertex set -/

namespace EGApprox
open Finset

variable {V : Type*}

open scoped Classical in
private noncomputable def lyNbr (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (G.Adj v)

private lemma ly_sum_left (G : SimpleGraph V) (S T : Finset V) :
    edgesBetween G S T = ∑ v ∈ S, (lyNbr G T v).card := by
  classical
  simp only [edgesBetween, lyNbr, card_eq_sum_ones, sum_filter, sum_product]

private lemma ly_sum_right (G : SimpleGraph V) (S T : Finset V) :
    edgesBetween G S T = ∑ v ∈ T, (lyNbr G S v).card := by
  classical
  simp only [edgesBetween, lyNbr, card_eq_sum_ones, sum_filter, sum_product_right]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [G.adj_comm u v]

private lemma ly_min_degree {G : SimpleGraph V} {W : Finset V} {d : ℕ}
    (he : Expands G W d) (hW : 1 < W.card) {v : V} (hv : v ∈ W) :
    d ≤ (lyNbr G W v).card := by
  classical
  have hs := singleton_subset_iff.mpr hv
  have h := he {v} hs
  have hsize : 1 ≤ (W \ {v}).card := by
    rw [card_sdiff_of_subset hs, card_singleton]; omega
  rw [card_singleton, min_eq_left hsize, mul_one, ly_sum_left, sum_singleton] at h
  exact h.trans (card_le_card (filter_subset_filter _ sdiff_subset))

open scoped Classical in
/-- New vertices qualifying for the next level; the root is never a counted neighbor. -/
private noncomputable def lyNew (G : SimpleGraph V) (W : Finset V) (x : V) (r : ℕ)
    (S : Finset V) : Finset V :=
  (W \ S).filter fun v ↦ r ≤ (lyNbr G (S.erase x) v).card

open scoped Classical in
private lemma lyNew_subset (G : SimpleGraph V) (W : Finset V) (x : V) (r : ℕ) (S : Finset V) :
    lyNew G W x r S ⊆ W \ S := filter_subset _ _

open scoped Classical in
private lemma ly_next_subset (G : SimpleGraph V) {W S : Finset V} (x : V) (r : ℕ) (hS : S ⊆ W) :
    S ∪ lyNew G W x r S ⊆ W := union_subset hS ((lyNew_subset ..).trans sdiff_subset)

open scoped Classical in
private lemma ly_degree_split (G : SimpleGraph V) (W S : Finset V) (x v : V) :
    (lyNbr G W v).card ≤ (lyNbr G (S.erase x) v).card + (W \ S).card + 1 := by
  have hsub : lyNbr G W v ⊆ lyNbr G (S.erase x) v ∪ insert x (W \ S) := by
    intro u hu
    obtain ⟨huW, hadj⟩ := mem_filter.mp hu
    by_cases hux : u = x
    · exact mem_union_right _ (mem_insert.mpr (.inl hux))
    by_cases huS : u ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hux, huS⟩, hadj⟩)
    · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨huW, huS⟩))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have := card_insert_le x (W \ S)
  omega

open scoped Classical in
/-- An unqualified vertex sends at most `r` edges to `S` (including its possible root edge).
A qualifying vertex sends at most `W.card`. -/
private lemma ly_cut_upper (G : SimpleGraph V) (W S : Finset V) (x : V) (r : ℕ) (hSW : S ⊆ W) :
    edgesBetween G S (W \ S) ≤ W.card * r + (lyNew G W x r S).card * W.card := by
  let T := W \ S
  let B := lyNew G W x r S
  have hBT : B ⊆ T := lyNew_subset ..
  have hbad : ∀ v ∈ T \ B, (lyNbr G S v).card ≤ r := by
    intro v hv
    obtain ⟨hvT, hvB⟩ := mem_sdiff.mp hv
    have h : ¬ r ≤ (lyNbr G (S.erase x) v).card :=
      fun hq ↦ hvB (mem_filter.mpr ⟨hvT, hq⟩)
    rw [lyNbr, filter_erase] at h
    have := pred_card_le_card_erase (s := lyNbr G S v) (a := x)
    change ¬ r ≤ ((lyNbr G S v).erase x).card at h
    omega
  have hgood : ∀ v ∈ B, (lyNbr G S v).card ≤ W.card :=
    fun v _ ↦ (card_filter_le S (G.Adj v)).trans (card_le_card hSW)
  have hs₁ := sum_le_card_nsmul (T \ B) (fun v ↦ (lyNbr G S v).card) r hbad
  have hs₂ := sum_le_card_nsmul B (fun v ↦ (lyNbr G S v).card) W.card hgood
  have hTW : T \ B ⊆ W := sdiff_subset.trans sdiff_subset
  rw [ly_sum_right]
  change (∑ v ∈ T, (lyNbr G S v).card) ≤ W.card * r + B.card * W.card
  rw [← sum_sdiff (f := fun v ↦ (lyNbr G S v).card) hBT]
  simp only [nsmul_eq_mul] at hs₁ hs₂
  exact add_le_add (hs₁.trans (Nat.mul_le_mul_right r (card_le_card hTW))) hs₂

open scoped Classical in
private lemma ly_grow {G : SimpleGraph V} {W S : Finset V} (x : V) {k : ℕ} (hk : 0 < k)
    (hn : W.card ≤ k ^ 100) (he : Expands G W (8 * k ^ 95))
    (hd : ∀ v ∈ W, 8 * k ^ 95 ≤ (lyNbr G W v).card)
    (hSW : S ⊆ W) (hs : 4 * k ^ 95 ≤ S.card) :
    S ∪ lyNew G W x (k ^ 89) S = W ∨
      S.card + k ^ 90 ≤ (S ∪ lyNew G W x (k ^ 89) S).card := by
  by_cases ht : (W \ S).card < 4 * k ^ 95
  · left
    apply Subset.antisymm (ly_next_subset G x _ hSW)
    intro v hv
    by_cases hvS : v ∈ S
    · exact mem_union_left _ hvS
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨hv, hvS⟩, ?_⟩
    have hdeg := hd v hv
    have hpart := ly_degree_split G W S x v
    have hpow : k ^ 89 ≤ k ^ 95 := Nat.pow_le_pow_right hk (by decide)
    omega
  · right
    let B := lyNew G W x (k ^ 89) S
    have hlower : 32 * k ^ 190 ≤ edgesBetween G S (W \ S) := calc
      32 * k ^ 190 = 8 * k ^ 95 * (4 * k ^ 95) := by ring
      _ ≤ 8 * k ^ 95 * min S.card (W \ S).card :=
        Nat.mul_le_mul_left _ (le_min hs (Nat.le_of_not_gt ht))
      _ ≤ _ := he S hSW
    have hb : k ^ 90 ≤ B.card := by
      by_contra! hsmall
      have hr : k ^ 89 ≤ k ^ 90 := Nat.pow_le_pow_right hk (by decide)
      have h₁ : W.card * k ^ 89 ≤ k ^ 190 := calc
        W.card * k ^ 89 ≤ k ^ 100 * k ^ 90 := Nat.mul_le_mul hn hr
        _ = k ^ 190 := (pow_add k 100 90).symm
      have h₂ : B.card * W.card ≤ k ^ 190 := calc
        B.card * W.card ≤ k ^ 90 * k ^ 100 := Nat.mul_le_mul hsmall.le hn
        _ = k ^ 190 := (pow_add k 90 100).symm
      have hupper := (ly_cut_upper G W S x (k ^ 89) hSW).trans (add_le_add h₁ h₂)
      have hp : 0 < k ^ 190 := pow_pos hk _
      omega
    have hdis : Disjoint S B := disjoint_sdiff.mono_right (lyNew_subset ..)
    rw [card_union_of_disjoint hdis]
    exact Nat.add_le_add_left hb _

/-- A polynomial-depth rich layering for any choice of distinct terminals in the expander. -/
lemma layered_of_expands {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W : Finset V) (k : ℕ) (hk : 1000 ≤ k) (hn : W.card ≤ k ^ 100)
    (he : Expands G W (8 * k ^ 95)) : Layered G W (2 + k ^ 10) (k ^ 89) := by
  -- Use the same classical finite-set decisions as in the model.
  rename_i hfin hdec
  clear hdec hfin
  classical
  intro x hx y hy hxy
  have hk0 : 0 < k := by omega
  have hW : 1 < W.card := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
  have hd : ∀ v ∈ W, 8 * k ^ 95 ≤ (lyNbr G W v).card :=
    fun _ hv ↦ ly_min_degree he hW hv
  -- Stage zero comprises levels zero and one. Keep y out even if it is adjacent to x.
  let S₀ := insert x ((lyNbr G W x).erase y)
  have h0W : S₀ ⊆ W := insert_subset hx ((erase_subset ..).trans (filter_subset ..))
  have hy0 : y ∉ S₀ := by simp [S₀, hxy.symm]
  have h0adj {v : V} (hv : v ∈ S₀) : v = x ∨ G.Adj x v := by
    rcases mem_insert.mp hv with hv | hv
    · exact .inl hv
    · exact .inr (mem_filter.mp (mem_erase.mp hv).2).2
  have h0large : 4 * k ^ 95 ≤ S₀.card := by
    have hdeg := hd x hx
    have h₁ := pred_card_le_card_erase (s := lyNbr G W x) (a := y)
    have h₂ : ((lyNbr G W x).erase y).card ≤ S₀.card := card_le_card (subset_insert x _)
    have hp : 0 < k ^ 95 := pow_pos hk0 _
    omega
  let S : ℕ → Finset V := Nat.rec S₀ fun _ A ↦ A ∪ lyNew G W x (k ^ 89) A
  have hzero : S 0 = S₀ := rfl
  have hnext (i : ℕ) : S (i + 1) = S i ∪ lyNew G W x (k ^ 89) (S i) := rfl
  have hinc (i : ℕ) : S i ⊆ S (i + 1) := subset_union_left
  have hSW (i : ℕ) : S i ⊆ W := by
    induction i with
    | zero => exact h0W
    | succ i ih => exact ly_next_subset G x (k ^ 89) ih
  have hs (i : ℕ) : 4 * k ^ 95 ≤ (S i).card :=
    h0large.trans (card_le_card (monotone_nat_of_le_succ hinc (Nat.zero_le i)))
  have hsize (i : ℕ) : S i = W ∨ S₀.card + i * k ^ 90 ≤ (S i).card := by
    induction i with
    | zero => right; simp [hzero]
    | succ i ih =>
      rcases ih with hf | hi
      · left
        apply Subset.antisymm (hSW (i + 1))
        rw [← hf]
        exact hinc i
      · rcases ly_grow x hk0 hn he hd (hSW i) (hs i) with h | h
        · exact .inl h
        · right
          change (S i).card + k ^ 90 ≤ (S (i + 1)).card at h
          rw [Nat.succ_mul]
          omega
  have hfull : S (k ^ 10) = W := by
    rcases hsize (k ^ 10) with hf | h
    · exact hf
    · have hu := card_le_card (hSW (k ^ 10))
      have hp : 0 < S₀.card := card_pos.mpr ⟨x, mem_insert_self ..⟩
      rw [show k ^ 10 * k ^ 90 = k ^ 100 from (pow_add k 10 90).symm] at h
      omega
  -- First-inclusion stage; outside W the predicate is vacuous.
  let inStage (v : V) (i : ℕ) : Prop := v ∈ W → v ∈ S i
  let stageDec (v : V) : DecidablePred (inStage v) := fun _ ↦ Classical.propDecidable _
  have reached (v : V) : ∃ i, inStage v i :=
    ⟨k ^ 10, fun hv ↦ by simpa only [hfull] using hv⟩
  let first (v : V) := Nat.find (reached v)
  have hmem (v : V) (hv : v ∈ W) : v ∈ S (first v) := Nat.find_spec (reached v) hv
  have hmin (v : V) {i : ℕ} (hv : v ∈ S i) : first v ≤ i :=
    Nat.find_min' (reached v) (fun _ ↦ hv)
  let lv (v : V) := if v = x then 0 else first v + 1
  refine ⟨lv, by simp [lv], ?_, ?_, ?_, ?_⟩
  · have hfirst : first y ≠ 0 := by
      intro h
      exact hy0 (by simpa only [h, hzero] using hmem y hy)
    simp only [lv, if_neg hxy.symm]
    omega
  · intro v hv
    have hfirst : first v ≤ k ^ 10 := hmin v (by rwa [hfull])
    by_cases hvx : v = x
    · simp [lv, hvx]
    · simp only [lv, if_neg hvx]; omega
  · intro v hv hlow
    by_cases hvx : v = x
    · exact .inl hvx
    · simp only [lv, if_neg hvx] at hlow
      have h : first v = 0 := by omega
      exact h0adj (by simpa only [h, hzero] using hmem v hv)
  · intro v hv hhigh
    have hvx : v ≠ x := by rintro rfl; simp [lv] at hhigh
    cases h : first v with
    | zero => simp [lv, hvx, h] at hhigh
    | succ j =>
      have hnew : v ∈ lyNew G W x (k ^ 89) (S j) := by
        have hvj := hmem v hv
        rw [h, hnext] at hvj
        refine (mem_union.mp hvj).resolve_left ?_
        intro hvold
        have := hmin v hvold
        omega
      have hq := (mem_filter.mp hnew).2
      apply hq.trans (card_le_card ?_)
      intro u hu
      obtain ⟨huE, huAdj⟩ := mem_filter.mp hu
      obtain ⟨hux, huj⟩ := mem_erase.mp huE
      have hfu := hmin u huj
      apply mem_filter.mpr
      refine ⟨hSW j huj, huAdj, ?_, ?_⟩
      · simp [lv, hux]
      · simp only [lv, if_neg hux, if_neg hvx, h]
        omega

end EGApprox
