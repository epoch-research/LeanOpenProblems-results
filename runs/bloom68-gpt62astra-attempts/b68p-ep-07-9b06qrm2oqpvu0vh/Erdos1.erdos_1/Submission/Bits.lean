import Mathlib

namespace E1

open Finset

theorem binaryRow {d m : ℕ} {C : ℝ} (hm : 1 ≤ m) (a : Fin (d+1) → ℕ)
    (hcap : ∀ i, (a i : ℝ) ≤ C * ((2:ℝ)^m)^d)
    (hs : ∀ c : Fin (d+1) → ℤ, (∀ i, |c i| < (2:ℤ)^m) →
      (∑ i, c i * (a i : ℤ)) = 0 → c = 0) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S,_⟩ : A.powerset) => S.sum id).Injective ∧
      N ≠ 0 ∧ (N:ℝ) ≤ C * 2^A.card := by
  classical
  let D : Finset (Fin (d+1) × ℕ) := univ ×ˢ range m
  let w (p : Fin (d+1) × ℕ) := 2 ^ p.2 * a p.1
  let row (s : Finset (Fin (d+1) × ℕ)) (i : Fin (d+1)) :=
    (range m).filter (fun j => (i, j) ∈ s)
  let digit (s : Finset (Fin (d+1) × ℕ)) (i : Fin (d+1)) : ℕ :=
    ∑ j ∈ row s i, 2 ^ j
  have mem_row {s : Finset (Fin (d+1) × ℕ)} (h : s ⊆ D) (p : Fin (d+1) × ℕ) :
      p.2 ∈ row s p.1 ↔ p ∈ s := by
    simp only [row, mem_filter, Prod.eta]
    exact ⟨And.right, fun hp => ⟨(mem_product.mp (h hp)).2, hp⟩⟩
  have row_sum {s : Finset (Fin (d+1) × ℕ)} (h : s ⊆ D) :
      s.sum w = ∑ i, digit s i * a i := by
    calc
      s.sum w = ∑ i, ∑ j ∈ row s i, w (i, j) :=
        sum_finset_product s univ (row s) (fun p => by simp [mem_row h p])
      _ = _ := by simp only [digit, sum_mul, w]
  have hdigit (s : Finset (Fin (d+1) × ℕ)) (i : Fin (d+1)) :
      (digit s i : ℤ) < (2 : ℤ)^m := by
    have hn : digit s i < 2^m :=
      Nat.geomSum_lt le_rfl fun j hj => mem_range.mp (mem_filter.mp hj).1
    exact_mod_cast hn
  -- Equal indexed sums give a bounded integer relation between the original entries.
  have indexed {s t : Finset (Fin (d+1) × ℕ)} (hsD : s ⊆ D) (htD : t ⊆ D)
      (hst : s.sum w = t.sum w) : s = t := by
    rw [row_sum hsD, row_sum htD] at hst
    have heq : ∑ i, (digit s i : ℤ) * (a i : ℤ) = ∑ i, (digit t i : ℤ) * (a i : ℤ) := by
      exact_mod_cast hst
    let c (i : Fin (d+1)) : ℤ := (digit s i : ℤ) - (digit t i : ℤ)
    have hc : c = 0 := hs c (fun i => by
      have h₁ := hdigit s i
      have h₂ := hdigit t i
      dsimp only [c]
      rw [abs_lt]
      omega) (by simpa only [c, sub_mul, sum_sub_distrib, sub_eq_zero] using heq)
    have hrows (i : Fin (d+1)) : row s i = row t i := by
      apply geomSum_injective (n := 2) le_rfl
      change digit s i = digit t i
      have hi : (digit s i : ℤ) - (digit t i : ℤ) = 0 := congrFun hc i
      omega
    apply Finset.ext
    intro p
    rw [← mem_row hsD p, ← mem_row htD p, hrows]
  -- Singletons versus singletons or the empty set detect collisions and zero weights.
  have winj : Set.InjOn w (↑D : Set _) := by
    intro p hp q hq hpq
    have h : ({p} : Finset _) = {q} :=
      indexed (singleton_subset_iff.mpr hp) (singleton_subset_iff.mpr hq) (by simpa using hpq)
    simpa using h
  have wpos {p : Fin (d+1) × ℕ} (hp : p ∈ D) : 0 < w p := by
    by_contra! he
    have hz : w p = 0 := by omega
    have h : ({p} : Finset _) = ∅ :=
      indexed (singleton_subset_iff.mpr hp) (empty_subset D) (by simpa using hz)
    exact singleton_ne_empty _ h
  let A := D.image w
  have hcard : A.card = (d+1)*m := by
    rw [show A.card = D.card from card_image_of_injOn winj]
    simp [D]
  obtain ⟨k, _, hk⟩ := exists_max_image univ a univ_nonempty
  have hak : 0 < a k := by
    have h0 : (k, 0) ∈ D := by simpa [D] using (show 0 < m by omega)
    simpa [w] using wpos h0
  refine ⟨2^m * a k, A, ?_, ?_, (Nat.mul_pos (by positivity) hak).ne', ?_⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    refine mem_Icc.mpr ⟨wpos hp, Nat.mul_le_mul ?_ (hk _ (mem_univ _))⟩
    exact Nat.pow_le_pow_right (by decide) (mem_range.mp (mem_product.mp hp).2).le
  · rintro ⟨s, hsA⟩ ⟨t, htA⟩ hsum
    apply Subtype.ext
    change s = t
    obtain ⟨s', hs', rfl⟩ := subset_image_iff.mp (mem_powerset.mp hsA : s ⊆ D.image w)
    obtain ⟨t', ht', rfl⟩ := subset_image_iff.mp (mem_powerset.mp htA : t ⊆ D.image w)
    apply congrArg (Finset.image w)
    apply indexed hs' ht'
    change (s'.image w).sum id = (t'.image w).sum id at hsum
    simpa only [sum_image (winj.mono hs'), sum_image (winj.mono ht'), id_eq] using hsum
  · push_cast
    calc
      (2 : ℝ)^m * (a k : ℝ) ≤ 2^m * (C * (2^m)^d) :=
        mul_le_mul_of_nonneg_left (hcap k) (by positivity)
      _ = C * 2^A.card := by rw [hcard, Nat.mul_comm (d+1) m, pow_mul, pow_succ]; ring

end E1
