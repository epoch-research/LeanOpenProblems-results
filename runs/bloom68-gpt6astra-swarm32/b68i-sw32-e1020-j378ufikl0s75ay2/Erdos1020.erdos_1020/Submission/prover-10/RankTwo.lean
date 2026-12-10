import Submission.FamilyBridge

/-! The rank-two matching bound, by elementary classification of shifted pairs. -/

namespace Erdos1020.RankTwo

open Finset

/-- Convexity of the shifted graph count between its two endpoint constructions. -/
lemma quadratic_endpoint (n s p : ℚ) (hs : 0 ≤ s) (hp : 0 ≤ p) (hps : p ≤ s) :
    n * (n - 1) / 2 - (n - p) * (n - p - 1) / 2 +
        (2 * s + 1 - 2 * p) * (2 * s + 1 - 2 * p - 1) / 2 ≤
      max ((2 * s + 1) * (2 * s + 1 - 1) / 2)
        (n * (n - 1) / 2 - (n - s) * (n - s - 1) / 2) := by
  let A := (2 * s + 1) * (2 * s + 1 - 1) / 2
  let B := n * (n - 1) / 2 - (n - s) * (n - s - 1) / 2
  let J := n * (n - 1) / 2 - (n - p) * (n - p - 1) / 2 +
    (2 * s + 1 - 2 * p) * (2 * s + 1 - 2 * p - 1) / 2
  change J ≤ max A B
  by_cases hs0 : s = 0
  · have hp0 : p = 0 := by linarith
    subst s
    subst p
    simp [J, A, B]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  apply (mul_le_mul_iff_left₀ hspos).mp
  have hchord : J * s ≤ (s - p) * A + p * B := by
    have hdeficit := mul_nonneg (mul_nonneg hs hp) (sub_nonneg.mpr hps)
    dsimp [J, A, B]
    nlinarith
  calc
    J * s ≤ (s - p) * A + p * B := hchord
    _ ≤ (s - p) * max A B + p * max A B := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left A B) (sub_nonneg.mpr hps))
      (mul_le_mul_of_nonneg_left (le_max_right A B) hp)
    _ = max A B * s := by ring

/-- Natural-subtraction form of the endpoint bound, including `s = 0`. -/
lemma endpoint_bound (n s p : ℕ) (hsn : 2 * s + 1 ≤ n) (hps : p ≤ s) :
    n.choose 2 - (n - p).choose 2 + (2 * s + 1 - 2 * p).choose 2 ≤
      max ((2 * s + 1).choose 2) (n.choose 2 - (n - s).choose 2) := by
  have hp : p ≤ n := by omega
  have hs : s ≤ n := by omega
  have hpp : 2 * p ≤ 2 * s + 1 := by omega
  have hb₁ := Nat.choose_le_choose 2 (Nat.sub_le n p)
  have hb₂ := Nat.choose_le_choose 2 (Nat.sub_le n s)
  have h := quadratic_endpoint (n : ℚ) (s : ℚ) (p : ℚ)
    (by positivity) (by positivity) (by exact_mod_cast hps)
  have hh : ((n.choose 2 - (n - p).choose 2 +
      (2 * s + 1 - 2 * p).choose 2 : ℕ) : ℚ) ≤
      max (((2 * s + 1).choose 2 : ℕ) : ℚ)
        ((n.choose 2 - (n - s).choose 2 : ℕ) : ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_sub hb₁, Nat.cast_sub hb₂,
      Nat.cast_choose_two, Nat.cast_sub hpp, Nat.cast_sub hp, Nat.cast_sub hs,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
  exact_mod_cast hh

/-- A shifted pair contains every pair dominated in the two ordered coordinates. -/
lemma pair_mem_of_le {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsShifted F) {a b p q : Fin n} (hab : a < b) (hpq : p < q)
    (hpa : p ≤ a) (hqb : q ≤ b) (he : {a, b} ∈ F) : {p, q} ∈ F := by
  have hpb : p < b := lt_of_le_of_lt hpa hab
  have hpbF : {p, b} ∈ F := by
    rcases eq_or_lt_of_le hpa with h | h
    · simpa only [h] using he
    · have hmem := hF.leftCompressed {a, b} he p a h (by simp)
        (by simp [ne_of_lt h, ne_of_lt hpb])
      simpa [Finset.erase_insert, ne_of_lt hab, ne_of_gt hab] using hmem
  rcases eq_or_lt_of_le hqb with h | h
  · simpa only [h] using hpbF
  · have hmem := hF.leftCompressed {p, b} hpbF q b h (by simp)
      (by simp [ne_of_gt hpq, ne_of_lt h])
    simpa [Finset.erase_insert_of_ne, ne_of_lt hpb, ne_of_gt hpb,
      Finset.pair_comm] using hmem

/-- The canonical disjoint pairs force a missing pair in any matching-free family. -/
lemma exists_missing_pair {n k : ℕ} (hn : 2 * k ≤ n)
    (F : Finset (Finset (Fin n))) (hfree : ¬ HasMatching F k) :
    ∃ p q : Fin n, p.val < k ∧ q.val = 2 * k - 1 - p.val ∧ {p, q} ∉ F := by
  let lo (i : Fin k) : Fin n := ⟨i.val, by omega⟩
  let hi (i : Fin k) : Fin n := ⟨2 * k - 1 - i.val, by omega⟩
  let edge (i : Fin k) : Finset (Fin n) := {lo i, hi i}
  have hinj : Function.Injective edge := by
    intro i j hij
    have hx : lo i ∈ edge j := by rw [← hij]; simp [edge]
    simp only [edge, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · exact Fin.ext (show i.val = j.val from congrArg (fun x : Fin n => x.val) h)
    · have hv := congrArg Fin.val h
      dsimp [lo, hi] at hv
      omega
  have hdisj (i j : Fin k) (hij : i ≠ j) : Disjoint (edge i) (edge j) := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    simp only [edge, Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases hxi with rfl | rfl <;> rcases hxj with h | h
    all_goals
      have hv := congrArg Fin.val h
      dsimp [lo, hi] at hv
      omega
  by_contra h
  push Not at h
  apply hfree
  refine ⟨Finset.univ.image edge, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact h (lo i) (hi i) i.isLt rfl
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro e he d hd hed
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
    exact hdisj i j (fun h => hed (congrArg edge h))

/-- If a shifted pair is missing, every edge hits the prefix or lies in the tail clique. -/
lemma card_le_of_missing_pair {n : ℕ} (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized 2) (hshift : IsShifted F)
    (p q : Fin n) (hpq : p < q) (hmiss : {p, q} ∉ F) :
    F.card ≤ n.choose 2 - (n - p.val).choose 2 + (q.val - p.val).choose 2 := by
  let U : Finset (Fin n) := Finset.univ
  let C := U \ Finset.Iio p
  let T := Finset.Ico p q
  let A := U.powersetCard 2 \ C.powersetCard 2
  have hsub : F ⊆ A ∪ T.powersetCard 2 := by
    intro e he
    have hecard := hsize he
    by_cases heC : e ∈ C.powersetCard 2
    · apply Finset.mem_union_right
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hecard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hecard
      have hC := (Finset.mem_powersetCard.mp heC).1
      have hpa : p ≤ a := by
        have ha := (Finset.mem_sdiff.mp (hC (show a ∈ ({a, b} : Finset (Fin n)) by simp))).2
        simpa only [Finset.mem_Iio, not_lt] using ha
      have hpb : p ≤ b := by
        have hb := (Finset.mem_sdiff.mp (hC (show b ∈ ({a, b} : Finset (Fin n)) by simp))).2
        simpa only [Finset.mem_Iio, not_lt] using hb
      have habq : a < q ∧ b < q := by
        rcases lt_or_gt_of_ne hab with hab | hba
        · have hbq : b < q := by
            by_contra h
            exact hmiss (pair_mem_of_le hshift hab hpq hpa (le_of_not_gt h) he)
          exact ⟨lt_trans hab hbq, hbq⟩
        · have haq : a < q := by
            by_contra h
            have he' : {b, a} ∈ F := by simpa only [Finset.pair_comm] using he
            exact hmiss (pair_mem_of_le hshift hba hpq hpb (le_of_not_gt h) he')
          exact ⟨haq, lt_trans hba haq⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Ico.mpr ⟨hpa, habq.1⟩
      · have hx' := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_Ico.mpr ⟨hpb, habq.2⟩
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hecard⟩, heC⟩
  have hCcard : C.card = n - p.val := by
    change (U \ Finset.Iio p).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Fin.card_Iio]
  have hAcard : A.card = n.choose 2 - (n - p.val).choose 2 := by
    change (U.powersetCard 2 \ C.powersetCard 2).card = _
    rw [Finset.card_sdiff_of_subset
      (Finset.powersetCard_mono (Finset.sdiff_subset : C ⊆ U)),
      Finset.card_powersetCard, Finset.card_powersetCard, hCcard]
    simp [U]
  calc
    F.card ≤ (A ∪ T.powersetCard 2).card := Finset.card_le_card hsub
    _ ≤ A.card + (T.powersetCard 2).card := Finset.card_union_le _ _
    _ = _ := by rw [hAcard, Finset.card_powersetCard, Fin.card_Ico]

/-- The Erdős--Gallai matching bound for rank-two finite families.
The proof only uses shifting, the canonical disjoint pairs, and quadratic convexity. -/
theorem matching_free_card_le {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n)
    (F : Finset (Finset (Fin n)))
    (hsize : (F : Set (Finset (Fin n))).Sized 2) (hfree : ¬ HasMatching F k) :
    F.card ≤ max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) := by
  obtain ⟨G, hGcard, hGsize, hGfree, hGshift⟩ :=
    exists_shifted_matching_free F hsize hfree
  obtain ⟨p, q, hpk, hq, hmiss⟩ := exists_missing_pair hn G hGfree
  have hpq : p < q := by change p.val < q.val; omega
  have hcount := card_le_of_missing_pair G hGsize hGshift p q hpq hmiss
  have hbase : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have htail : q.val - p.val = 2 * (k - 1) + 1 - 2 * p.val := by omega
  have hnk : n - (k - 1) = n - k + 1 := by omega
  rw [hGcard, htail] at hcount
  exact hcount.trans (by
    simpa only [hbase, hnk] using endpoint_bound n (k - 1) p.val (by omega) (by omega))

end Erdos1020.RankTwo
