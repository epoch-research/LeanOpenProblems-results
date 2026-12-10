import FormalConjecturesUtil

/-! # Signed energy of nested residue classes -/

open scoped BigOperators

namespace E126

/-- At a fixed prime and depth, equally labelled pairs outnumber oppositely labelled ones,
counting ordered pairs and including the diagonal. -/
private lemma label_energy_nonneg {α : Type*} [DecidableEq α]
    (B : Finset ℕ) (K : ℕ → α) (F : α → α) (hF : Function.Involutive F)
    (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ ∑ b ∈ B, ∑ c ∈ B,
      ((if K b = K c then w else 0) - (if K b = F (K c) then w else 0)) := by
  classical
  let U := B.image K ∪ (B.image K).image F
  let f (t : α) : ℝ := (B.filter fun c => K c = t).card
  have hU (b : ℕ) (hb : b ∈ B) : K b ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem K hb)
  have hmap (t : α) (ht : t ∈ U) : F t ∈ U := by
    rcases Finset.mem_union.mp ht with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem F h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_left _ (by simpa only [hF u] using hu)
  have hsq : (∑ t ∈ U, (f (F t))^2) = ∑ t ∈ U, (f t)^2 :=
    Finset.sum_nbij' F F hmap hmap (fun t _ => hF t) (fun t _ => hF t) (fun _ _ => rfl)
  have hpos : 0 ≤ ∑ t ∈ U, f t * (f t - f (F t)) := by
    have hsum : (∑ t ∈ U, (f t - f (F t))^2) = 2 * ∑ t ∈ U, f t * (f t - f (F t)) := by
      calc
        _ = ∑ t ∈ U, (2 * (f t * (f t - f (F t))) - (f t)^2 + (f (F t))^2) := by
          apply Finset.sum_congr rfl
          intros
          ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq]; ring
    have h := Finset.sum_nonneg (s := U) fun t _ => sq_nonneg (f t - f (F t))
    linarith
  have hcount (t : α) : (∑ c ∈ B, if K c = t then w else 0) = f t * w := by
    rw [← Finset.sum_filter]
    simp [f, nsmul_eq_mul]
  have hrow (b : ℕ) : (∑ c ∈ B,
      ((if K b = K c then w else 0) - (if K b = F (K c) then w else 0))) =
      (f (K b) - f (F (K b))) * w := by
    have hi (c : ℕ) : K b = F (K c) ↔ K c = F (K b) := by
      constructor <;> intro h <;> rw [h, hF]
    simp_rw [Finset.sum_sub_distrib, hi, eq_comm (a := K b), hcount]
    ring
  simp_rw [hrow]
  rw [← Finset.sum_fiberwise_of_maps_to hU]
  calc
    0 ≤ (∑ t ∈ U, f t * (f t - f (F t))) * w := mul_nonneg hpos hw
    _ = ∑ t ∈ U, ∑ b ∈ B with K b = t, (f (K b) - f (F (K b))) * w := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      calc
        _ = ∑ _b ∈ B with K _b = t, (f t - f (F t)) * w := by
          simp only [Finset.sum_const, nsmul_eq_mul, f]
          ring
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [(Finset.mem_filter.mp hb).2]

/-- A fiber in which all vertices face a fixed row at prime `q` through depth `k`
has bounded size, from positivity of the signed energy and the diagonal error. -/
theorem energy_fiber {ι : ℕ → ℕ → Type*} [∀ (p j : ℕ), DecidableEq (ι p j)]
    (K : (p j : ℕ) → ℕ → ι p j) (F : (p j : ℕ) → ι p j → ι p j)
    (hF : ∀ p j, Function.Involutive (F p j)) (B S : Finset ℕ)
    (L : ℕ → ℕ) (H : ℝ) (a q k : ℕ) (hB : B.Nonempty) (hq : q ∈ S)
    (hk : k ≤ L q) (hcap : ∀ p ∈ S, (L p : ℝ) * Real.log p ≤ H)
    (hdiffLE : ∀ b ∈ B, ∀ c ∈ B, b ≠ c →
      (∑ p ∈ S, ∑ j ∈ Finset.range (L p), (if K p j b = K p j c then Real.log p else 0)) ≤
      (∑ p ∈ S, ∑ j ∈ Finset.range (L p), (if K p j b = F p j (K p j c) then Real.log p else 0)))
    (hmatch : ∀ b ∈ B, ∀ j < k, K q j a = F q j (K q j b))
    (hself : ∀ j < k, K q j a = F q j (K q j a) → q = 2 ∧ j = 0) :
    (B.card : ℝ) * ((k : ℝ) * Real.log q - (if q = 2 then Real.log 2 else 0)) ≤
      (S.card : ℝ) * H := by
  let D (p j b c : ℕ) := (if K p j b = K p j c then Real.log p else 0) -
    (if K p j b = F p j (K p j c) then Real.log p else 0)
  let E (p j : ℕ) := ∑ b ∈ B, ∑ c ∈ B, D p j b c
  have hnon (p j : ℕ) : 0 ≤ E p j :=
    label_energy_nonneg B (K p j) (F p j) (hF p j) (Real.log p) (Real.log_natCast_nonneg p)
  have hswap : (∑ p ∈ S, ∑ j ∈ Finset.range (L p), E p j) =
      ∑ b ∈ B, ∑ c ∈ B, ∑ p ∈ S, ∑ j ∈ Finset.range (L p), D p j b c := by
    calc
      _ = ∑ p ∈ S, ∑ b ∈ B, ∑ c ∈ B, ∑ j ∈ Finset.range (L p), D p j b c := by
        apply Finset.sum_congr rfl
        intro p hp
        unfold E
        rw [Finset.sum_comm (s := Finset.range (L p)) (t := B)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm (s := S) (t := B)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hupper : (∑ p ∈ S, ∑ j ∈ Finset.range (L p), E p j) ≤
      (B.card : ℝ) * ((S.card : ℝ) * H) := by
    calc
      _ = _ := hswap
      _ ≤ ∑ b ∈ B, ∑ c ∈ B, (if c = b then (S.card : ℝ) * H else 0) := by
        apply Finset.sum_le_sum
        intro b hb
        apply Finset.sum_le_sum
        intro c hc
        by_cases hbc : b = c
        · subst c
          simp only [ite_true]
          calc
            _ ≤ ∑ p ∈ S, ∑ _j ∈ Finset.range (L p), Real.log p := by
              apply Finset.sum_le_sum
              intro p hp
              apply Finset.sum_le_sum
              intro j hj
              simp only [D, ite_true]
              exact sub_le_self _ (by split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl)
            _ ≤ ∑ _p ∈ S, H := by
              apply Finset.sum_le_sum
              intro p hp
              simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hcap p hp
            _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
        · simp only [if_neg (Ne.symm hbc), D, Finset.sum_sub_distrib, sub_nonpos]
          exact hdiffLE b hb c hc hbc
      _ = _ := by
        apply Eq.trans ?_ (by simp only [Finset.sum_const, nsmul_eq_mul] :
          (∑ _b ∈ B, (S.card : ℝ) * H) = _)
        exact Finset.sum_congr rfl fun b hb => by simp [Finset.sum_ite_eq', hb]
  let m : ℝ := (B.card : ℝ)^2
  have hgood (j : ℕ) (hj : j < k) (hj' : ¬(q = 2 ∧ j = 0)) : E q j = m * Real.log q := by
    have hkey (b : ℕ) (hb : b ∈ B) : K q j b = F q j (K q j a) := by
      rw [hmatch b hb j hj, hF q j]
    have hns : K q j a ≠ F q j (K q j a) := fun he => hj' (hself j hj he)
    calc
      _ = ∑ _b ∈ B, ∑ _c ∈ B, Real.log q := by
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr rfl
        intro c hc
        simp only [D, hkey b hb, hkey c hc, ite_true, hF q j (K q j a), if_neg (Ne.symm hns), sub_zero]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, m]; ring
  have hlower : m * ((k : ℝ) * Real.log q - (if q = 2 then Real.log 2 else 0)) ≤
      ∑ p ∈ S, ∑ j ∈ Finset.range (L p), E p j := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, (if q = 2 ∧ j = 0 then 0 else m * Real.log q) := by
        by_cases hq2 : q = 2
        · subst q
          cases k with
          | zero =>
            simp only [Nat.cast_zero, zero_mul, ite_true, zero_sub, Finset.range_zero, Finset.sum_empty]
            have hm : 0 ≤ m := sq_nonneg _
            have hw : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith
          | succ k =>
            simp [Finset.sum_range_succ', nsmul_eq_mul]
            ring_nf
            exact le_rfl
        · simp [hq2, nsmul_eq_mul]
          ring_nf
          exact le_rfl
      _ ≤ ∑ j ∈ Finset.range k, E q j := by
        apply Finset.sum_le_sum
        intro j hj
        split_ifs with h
        · exact hnon _ _
        · exact (hgood _ (Finset.mem_range.mp hj) h).ge
      _ ≤ ∑ j ∈ Finset.range (L q), E q j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun j _ _ => hnon q j)
      _ ≤ _ := Finset.single_le_sum (f := fun p => ∑ j ∈ Finset.range (L p), E p j)
        (fun p _ => Finset.sum_nonneg fun j _ => hnon p j) hq
  have h := hlower.trans hupper
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB
  dsimp only [m] at h
  rw [pow_two, mul_assoc] at h
  exact le_of_mul_le_mul_left h hcard

end E126
