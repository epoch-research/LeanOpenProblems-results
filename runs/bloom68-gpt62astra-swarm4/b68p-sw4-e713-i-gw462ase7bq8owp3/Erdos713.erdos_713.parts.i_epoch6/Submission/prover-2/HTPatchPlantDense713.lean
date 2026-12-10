import Submission.HTPatchDefs713

/-! A positive-density relation contains arbitrarily large finite rectangles.
Keep the high-degree columns. Even after finitely many rows have been used,
each surviving column sees many unused rows; averaging chooses the next row. -/
open Finset Filter
open scoped Classical
namespace HTTrain713.Plant

private lemma flags_swap {V : Type*} (P : V → V → Prop) (U T : Finset V) :
    ∑ x ∈ U, (T.filter (P x)).card = ∑ y ∈ T, (U.filter fun x => P x y).card := by
  simp only [card_filter]
  exact sum_comm

/-- No disjointness of the two shores, nor any symmetry, is assumed. -/
theorem dense_rectangle (q : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Fin n → Fin n → Prop,
      μ * (n : ℝ)^2 ≤ ((relset P).card : ℝ) →
      ∃ A B : Finset (Fin n), q ≤ A.card ∧ q ≤ B.card ∧ ∀ a ∈ A, ∀ y ∈ B, P a y := by
  let d := μ / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < d^q * (2*d) := by positivity
  have tend : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop q, tend.eventually_ge_atTop ((q:ℝ)/d),
    tend.eventually_ge_atTop ((q:ℝ)/(d^q*(2*d)))] with n hn hn₁ hn₂
  change (q:ℝ)/d ≤ n at hn₁
  change (q:ℝ)/(d^q*(2*d)) ≤ n at hn₂
  have hq₁ : (q:ℝ) ≤ d*n := by simpa [mul_comm] using (div_le_iff₀ hd).mp hn₁
  have hq₂ : (q:ℝ) ≤ d^q*(2*d*n) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (div_le_iff₀ hc).mp hn₂
  intro P hm
  let deg (y : Fin n) := (univ.filter fun x => P x y).card
  let G := univ.filter fun y => 2*d*n ≤ (deg y : ℝ)
  have tot : (relset P).card = ∑ y, deg y := by
    rw [← flags_swap P univ univ]
    simp only [relset, card_filter, Fintype.sum_prod_type]
  have htop : ∀ y, (deg y : ℝ) ≤ (if y ∈ G then (n:ℝ) else 0) + 2*d*n := by
    intro y
    by_cases hy : y ∈ G
    · rw [if_pos hy]
      have hle : deg y ≤ n := by simpa [deg] using card_le_univ (univ.filter fun x => P x y)
      exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right (by positivity))
    · have hy' : ¬ 2*d*n ≤ (deg y : ℝ) := by simpa [G] using hy
      rw [if_neg hy, zero_add]; exact le_of_lt (lt_of_not_ge hy')
  have hG : 2*d*n ≤ (G.card : ℝ) := by
    have hb := sum_le_sum (s := univ) (fun y _ => htop y)
    rw [sum_add_distrib, ← sum_filter] at hb
    simp only [filter_mem_eq_inter, univ_inter, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hb
    rw [tot, Nat.cast_sum] at hm
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply le_of_mul_le_mul_right (a := (n:ℝ)) _ hnpos
    dsimp only [d] at hb ⊢
    nlinarith
  have build (k : ℕ) (hk : k ≤ q) : ∃ A T : Finset (Fin n), A.card = k ∧ T ⊆ G ∧
      (∀ a ∈ A, ∀ y ∈ T, P a y) ∧ d^k * (2*d*n) ≤ (T.card : ℝ) := by
    induction k with
    | zero => exact ⟨∅, G, rfl, Subset.rfl, by simp, by simpa using hG⟩
    | succ k ih =>
      obtain ⟨A,T,hA,hT,hrect,hsize⟩ := ih (by omega)
      let U := Aᶜ
      have hU : U.Nonempty := by
        apply card_pos.mp
        simp only [U, card_compl, Fintype.card_fin, hA]; omega
      have rem (y) (hy : y ∈ T) : d*n ≤ ((U.filter fun x => P x y).card : ℝ) := by
        have hhi : 2*d*n ≤ (deg y : ℝ) := (mem_filter.mp (hT hy)).2
        have hsub : (univ.filter fun x => P x y) ⊆ (U.filter fun x => P x y) ∪ A := by
          intro x hx
          by_cases ha : x ∈ A
          · exact mem_union_right _ ha
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr ha, (mem_filter.mp hx).2⟩)
        have hle : (deg y : ℝ) ≤ (U.filter fun x => P x y).card + (A.card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
        rw [hA] at hle
        have hk' : (k : ℝ) ≤ q := by exact_mod_cast (show k ≤ q by omega)
        linarith
      have hsum : ∑ _x ∈ U, d * (T.card : ℝ) ≤ ∑ x ∈ U, ((T.filter (P x)).card : ℝ) := calc
        _ = (U.card : ℝ) * (d*T.card) := by simp
        _ ≤ (n:ℝ) * (d*T.card) := by
          gcongr
          exact_mod_cast (show U.card ≤ n by simpa using card_le_univ U)
        _ = ∑ _y ∈ T, d*n := by simp; ring
        _ ≤ ∑ y ∈ T, ((U.filter fun x => P x y).card : ℝ) := sum_le_sum rem
        _ = _ := by exact_mod_cast (flags_swap P U T).symm
      obtain ⟨a,ha,hcap⟩ := exists_le_of_sum_le hU hsum
      have ha' : a ∉ A := mem_compl.mp ha
      refine ⟨insert a A,T.filter (P a), by simp [ha', hA], (filter_subset ..).trans hT, ?_, ?_⟩
      · intro x hx y hy
        rcases mem_insert.mp hx with rfl|hx
        · exact (mem_filter.mp hy).2
        · exact hrect x hx y (mem_filter.mp hy).1
      · calc
          _ = d*(d^k*(2*d*n)) := by rw [pow_succ]; ring
          _ ≤ d*T.card := mul_le_mul_of_nonneg_left hsize hd.le
          _ ≤ _ := hcap
  obtain ⟨A,T,hA,_,hrect,hsize⟩ := build q le_rfl
  exact ⟨A,T,hA.ge,by exact_mod_cast hq₂.trans hsize,hrect⟩

end HTTrain713.Plant
