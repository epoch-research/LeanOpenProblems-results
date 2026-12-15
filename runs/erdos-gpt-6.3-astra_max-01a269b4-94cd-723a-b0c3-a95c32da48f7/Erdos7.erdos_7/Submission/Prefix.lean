import Submission.Congruences

/-!
# Counting on a product of residue spaces

First remove forbidden pure powers, separately at each prime. A mixed
congruence fixes a prefix (possibly empty) at each coordinate. Its relative
volume in the remaining box is at most the product of the corresponding
prefix weights. This works without a bound on the exponents in the input.
-/

namespace Erdos7.Prefix

open Finset

/-- The local congruence condition on a set of representatives. -/
def cell (X : Finset ℕ) (p e : ℕ) (a : ℤ) : Finset ℕ :=
  X.filter fun n ↦ ((p ^ e : ℕ) : ℤ) ∣ (n : ℤ) - a

lemma cell_card {p K e : ℕ} (hp : 0 < p) (he : e ≤ K)
    {X : Finset ℕ} (hX : X ⊆ range (p^K)) (a : ℤ) :
    (cell X p e a).card ≤ p^(K-e) := by
  have h := pow_pos hp e
  rw [← card_range (p^(K-e))]
  apply card_le_card_of_injOn (fun n ↦ n / p^e)
  · intro n hn
    have hl := mem_range.mp (hX (mem_filter.mp hn).1)
    exact mem_range.mpr <| (Nat.div_lt_iff_lt_mul h).mpr (by
      rw [← pow_add, Nat.sub_add_cancel he]; exact hl)
  · intro n hn m hm hnm
    have h1 := (Int.modEq_iff_dvd.mpr (mem_filter.mp hn).2).symm
    have h2 := Int.modEq_iff_dvd.mpr (mem_filter.mp hm).2
    have h3 : n % p^e = m % p^e := Int.natCast_modEq_iff.mp (h1.trans h2)
    change n / p^e = m / p^e at hnm
    exact (Nat.div_add_mod n (p^e)).symm.trans (by rw [hnm, h3, Nat.div_add_mod])

/-- Deletion of one class of each positive depth up to `K`. -/
def remaining (p K : ℕ) (a : ℕ → ℤ) :=
  range (p ^ K) \ (range K).biUnion (fun j ↦ cell (range (p ^ K)) p (j+1) (a (j+1)))

lemma remaining_sub (p K : ℕ) (a : ℕ → ℤ) : remaining p K a ⊆ range (p ^ K) :=
  sdiff_subset

lemma remaining_avoids {p K j : ℕ} (hj : j < K) (a : ℕ → ℤ) :
    cell (remaining p K a) p (j+1) (a (j+1)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro n hn
  obtain ⟨h1, h2⟩ := mem_filter.mp hn
  obtain ⟨h3, h4⟩ := mem_sdiff.mp h1
  exact h4 (mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨h3, h2⟩⟩)

private lemma geom (p K : ℕ) :
    (∑ j ∈ range K, p ^ (K - (j+1))) * p + 1 =
    p ^ K + ∑ j ∈ range K, p ^ (K - (j+1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ]
    nlinarith

lemma remaining_size {p : ℕ} (hp : 3 ≤ p) (K : ℕ) (a : ℕ → ℤ) :
    (p - 2) * (∑ j ∈ range K, p ^ (K - (j+1))) < (remaining p K a).card := by
  let U := (range K).biUnion (fun j ↦ cell (range (p ^ K)) p (j+1) (a (j+1)))
  let b := ∑ j ∈ range K, p ^ (K - (j+1))
  have hu : U.card ≤ b := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun j hj ↦ cell_card (by omega) (mem_range.mp hj) (Subset.refl _) _
  have h : p ^ K ≤ (remaining p K a).card + b := by
    have he : (remaining p K a).card + (range (p ^ K) ∩ U).card = p ^ K := by
      simpa only [remaining, U, card_range] using card_sdiff_add_card_inter (range (p ^ K)) U
    exact he.ge.trans <| Nat.add_le_add_left ((card_le_card inter_subset_right).trans hu) _
  have hg : b * p + 1 = p ^ K + b := geom p K
  change (p-2) * b < _
  have h3 : p = p - 2 + 2 := by omega
  conv at hg => lhs; rw [h3]
  nlinarith

/-- Cost relative to `d` remaining letters. -/
def wt (p K d e : ℕ) : ℚ := if e = 0 then 1 else (p : ℚ) ^ (K-e) / d

lemma wt_nonneg (p K d e : ℕ) : 0 ≤ wt p K d e := by
  unfold wt
  split <;> positivity

lemma wt_sum {p : ℕ} (hp : 3 ≤ p) (K : ℕ) (a : ℕ → ℤ) :
    (∑ j ∈ range K, wt p K (remaining p K a).card (j+1)) <
      1 / (p - 2 : ℕ) := by
  have hl := remaining_size hp K a
  have hp' : 0 < p - 2 := by omega
  have hd : 0 < (remaining p K a).card := by omega
  simp only [wt, Nat.succ_ne_zero, ↓reduceIte, ← sum_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hl

lemma cell_wt {p K e : ℕ} (hp : 0 < p) (he : e ≤ K)
    {X : Finset ℕ} (hX : X ⊆ range (p^K)) (hd : 0 < X.card) (a : ℤ) :
    ((cell X p e a).card : ℚ) ≤ wt p K X.card e * X.card := by
  unfold wt
  split
  · rw [one_mul]
    exact_mod_cast card_le_card (filter_subset _ _)
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast cell_card hp he hX a

section Box

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Shape fixing just the indicated axis. -/
def pure (i : I) (k : ℕ) : I → ℕ := fun j ↦ if j = i then k else 0

/-- All shapes of bounded depth. -/
def shapes (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun _ ↦ range (K+1)

lemma mem_shapes {e : I → ℕ} {K : ℕ} : e ∈ shapes I K ↔ ∀ i, e i ≤ K := by
  simp [shapes, Fintype.mem_piFinset]

/-- The nonempty shapes avoiding the pure powers. -/
def mixed (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) : Finset (I → ℕ) :=
  (shapes I K).filter fun e ↦ e ≠ 0 ∧ ∀ i, ∀ j ∈ range K, e ≠ pure i (j+1)

variable (p : I → ℕ) (K : ℕ) (a : (I → ℕ) → ℤ)

/-- Surviving residues after removal of pure powers. -/
def good (i : I) : Finset ℕ := remaining (p i) K fun e ↦ a (pure i e)

omit [Fintype I] in
lemma good_pos (hp : ∀ i, 3 ≤ p i) (i : I) : 0 < (good p K a i).card :=
  lt_of_le_of_lt (Nat.zero_le _) (remaining_size (hp i) K _)

def box (e : I → ℕ) :=
  Fintype.piFinset fun i ↦ cell (good p K a i) (p i) (e i) (a e)

lemma box_bound (hp : ∀ i, 3 ≤ p i) {e : I → ℕ} (he : e ∈ shapes I K) :
    ((box p K a e).card : ℚ) ≤
      (∏ i, wt (p i) K (good p K a i).card (e i)) *
        (Fintype.piFinset (good p K a)).card := by
  simp only [box, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
  exact prod_le_prod (by intros; positivity) fun i _ ↦
    cell_wt (lt_of_lt_of_le (by decide : 0 < 3) (hp i)) (mem_shapes.mp he i)
      (remaining_sub _ _ _) (good_pos p K a hp i) _

/-- The total contribution of terms of degree at least two. -/
def cross (f : I → ℚ) : ℚ := (∏ i, (1 + f i)) - 1 - ∑ i, f i

lemma cross_mono {f g : I → ℚ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    cross f ≤ cross g := by
  have aux (s : Finset I) : (∏ i ∈ s, (1 + f i)) - ∑ i ∈ s, f i ≤
      (∏ i ∈ s, (1 + g i)) - ∑ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi, sum_insert hi, sum_insert hi]
      have h1 : 1 ≤ ∏ j ∈ s, (1 + f j) :=
        one_le_prod (fun j _ ↦ le_add_of_nonneg_right (hf j))
      have h2 : ∏ j ∈ s, (1 + f j) ≤ ∏ j ∈ s, (1 + g j) :=
        prod_le_prod (fun j _ ↦ add_nonneg zero_le_one (hf j))
          (fun j _ ↦ add_le_add_right (h j) 1)
      have h3 := mul_le_mul (h i) (sub_le_sub h2 (le_refl (1 : ℚ)))
        (sub_nonneg.mpr h1) ((hf i).trans (h i))
      linarith
  unfold cross
  linarith [aux univ]

omit [Fintype I] in
private lemma pure_inj (i i' : I) (j j' : ℕ) (he : pure i (j+1) = pure i' (j'+1)) :
    i = i' ∧ j = j' := by
  have h := congrFun he i
  simp [pure] at h
  split at h
  · grind
  · omega

lemma mixed_sum_le (f : I → ℕ → ℚ) (hf : ∀ i j, 0 ≤ f i j) (h0 : ∀ i, f i 0 = 1) :
    ∑ e ∈ mixed I K, ∏ i, f i (e i) ≤ cross (fun i ↦ ∑ j ∈ range K, f i (j+1)) := by
  let W := fun e : I → ℕ ↦ ∏ i, f i (e i)
  let A := fun i : I ↦ (range K).image fun j ↦ pure i (j+1)
  have hA (i : I) (e : I → ℕ) : e ∈ A i ↔ ∃ j < K, pure i (j+1) = e := by
    simp [A]
  let B := univ.biUnion A
  have hm (e : I → ℕ) : e ∈ B ↔ ∃ i, ∃ j < K, pure i (j+1) = e := by
    simp only [B, mem_biUnion, mem_univ, true_and, hA]
  have hw (i : I) (j : ℕ) : W (pure i (j+1)) = f i (j+1) := by
    unfold W
    rw [prod_eq_single i (by intro b _ hb; simp [pure, hb, h0]) (by simp)]
    simp [pure]
  have hB : ∑ e ∈ B, W e = ∑ i, ∑ j ∈ range K, f i (j+1) := by
    unfold B
    rw [sum_biUnion]
    · refine sum_congr rfl fun i _ ↦ ?_
      unfold A
      rw [sum_image (by intro j _ j' _ h; exact (pure_inj _ _ _ _ h).2)]
      exact sum_congr rfl fun j _ ↦ hw i j
    · intro i _ i' _ hij
      apply disjoint_left.mpr
      intro e he he'
      obtain ⟨j, _, hj⟩ := (hA _ _).mp he
      obtain ⟨j', _, hj'⟩ := (hA _ _).mp he'
      exact hij (pure_inj _ _ _ _ (hj.trans hj'.symm)).1
  have hd : Disjoint (mixed I K) B := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨i,j,hj,hij⟩ := (hm _).mp he'
    exact (mem_filter.mp he).2.2 i j (mem_range.mpr hj) hij.symm
  have hne : (0 : I → ℕ) ∉ mixed I K ∪ B := by
    intro he
    rcases mem_union.mp he with he|he
    · exact (mem_filter.mp he).2.1 rfl
    · obtain ⟨i,j,_,hij⟩ := (hm _).mp he
      simpa [pure] using congrFun hij i
  have hsub : insert 0 (mixed I K ∪ B) ⊆ shapes I K := by
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact mem_shapes.mpr (by simp)
    rcases mem_union.mp he with he|he
    · exact (mem_filter.mp he).1
    obtain ⟨i,j,hj,rfl⟩ := (hm _).mp he
    exact mem_shapes.mpr (by intro k; unfold pure; split <;> omega)
  have hp := sum_le_sum_of_subset_of_nonneg (f := W) hsub
    (fun e _ _ ↦ prod_nonneg (fun i _ ↦ hf _ _))
  have hsum : ∑ e ∈ shapes I K, W e = ∏ i, (1 + ∑ j ∈ range K, f i (j+1)) := by
    unfold shapes W
    rw [← prod_univ_sum]
    exact prod_congr rfl fun i _ ↦ by rw [sum_range_succ', h0, add_comm]
  have hw0 : W 0 = 1 := by simp [W, h0]
  rw [sum_insert hne, hw0, sum_union hd, hB, hsum] at hp
  change ∑ e ∈ mixed I K, W e ≤ _
  unfold cross
  linarith

/-- Coverage in an abstract digit box, with one cylinder of each nonzero shape. -/
def Covered : Prop :=
  ∀ x : I → ℕ, ∃ e ∈ shapes I K, e ≠ 0 ∧
    ∀ i, ((p i ^ e i : ℕ) : ℤ) ∣ (x i : ℤ) - a e

lemma good_covered (h : Covered p K a) :
    Fintype.piFinset (good p K a) ⊆ (mixed I K).biUnion (box p K a) := by
  intro x hx
  obtain ⟨e, he, hn, hd⟩ := h x
  have hcell (i : I) : x i ∈ cell (good p K a i) (p i) (e i) (a e) :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mp hx i, hd i⟩
  refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hn, ?_⟩, Fintype.mem_piFinset.mpr hcell⟩
  intro i j hj heq
  have hm := hcell i
  rw [heq] at hm
  have he' : pure i (j+1) i = j+1 := by simp [pure]
  rw [he'] at hm
  have ht := remaining_avoids (p := p i) (mem_range.mp hj) (fun k ↦ a (pure i k))
  exact notMem_empty (x i) (ht ▸ hm)

/-- A necessary inequality for a cover, at arbitrary finite depths. -/
theorem cross_ge_one (hp : ∀ i, 3 ≤ p i) (h : Covered p K a) :
    1 ≤ cross (fun i ↦ 1 / (p i - 2 : ℕ)) := by
  let f (i : I) := wt (p i) K (good p K a i).card
  let X := Fintype.piFinset (good p K a)
  have hs : 0 < (X.card : ℚ) := by
    unfold X
    rw [Fintype.card_piFinset]
    exact_mod_cast prod_pos (fun i _ ↦ good_pos p K a hp i)
  have hv : (X.card : ℚ) ≤ ∑ e ∈ mixed I K, ((box p K a e).card : ℚ) := by
    exact_mod_cast (card_le_card (good_covered p K a h)).trans card_biUnion_le
  have h1 : 1 ≤ ∑ e ∈ mixed I K, ∏ i, f i (e i) := by
    rw [← mul_le_mul_iff_left₀ hs, one_mul, sum_mul]
    exact hv.trans <| sum_le_sum fun e he ↦ box_bound p K a hp (mem_filter.mp he).1
  apply (h1.trans (mixed_sum_le K f (fun i j ↦ wt_nonneg _ _ _ _) (by simp [f, wt]))).trans
  exact cross_mono (fun i ↦ sum_nonneg fun j _ ↦ wt_nonneg _ _ _ _)
    (fun i ↦ (wt_sum (hp i) K (fun e ↦ a (pure i e))).le)

end Box
end Erdos7.Prefix
