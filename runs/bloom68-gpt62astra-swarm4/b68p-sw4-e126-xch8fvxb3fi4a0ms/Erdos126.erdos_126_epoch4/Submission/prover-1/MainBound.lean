import Submission.ClassCap

/-! # Bounding the size of a primitive set by its prime support

If there are only `d` primes, the congruence class bound shows that for each fixed
anchor `a` only polynomially many `b` have large excess relative to `a`. Away from
these exceptional neighbors, `gcd a b` accounts for almost all of `max a b` in
logarithmic size. A second anchor, chosen using primitivity, rules this out.
-/

namespace Erdos126

/-- For a positive set with no common prime divisor among the specified primes, a
polynomial in their number bounds the size of the set. -/
theorem primitive_bound {A S : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hS : ∀ p ∈ S, p.Prime)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (hprim : ∀ p ∈ S, ∃ a ∈ A, ¬ p ∣ a) : A.card ≤ 100 * (S.card+1)^4 := by
  classical
  by_cases hsmall : A.card ≤ 1
  · nlinarith [Nat.one_le_pow 4 (S.card+1) (by omega)]
  obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  let x := A.max' ⟨a₁, ha₁⟩
  have hx : x ∈ A := A.max'_mem _
  have hxmax (a) (ha : a ∈ A) : a ≤ x := A.le_max' a ha
  have hx2 : 2 ≤ x := by
    have := hxmax _ ha₁
    have := hxmax _ ha₂
    have := hpos _ ha₁
    have := hpos _ ha₂
    omega
  let H := Real.log x
  have hH : 0 < H := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let D : ℝ := S.card + 1
  have hD' : 0 < D := by dsimp [D]; positivity
  let t := H / (16 * D^2)
  have ht : 0 < t := div_pos hH (mul_pos (by norm_num) (sq_pos_of_pos hD'))
  have ht' : t * (16 * D^2) = H := by dsimp [t]; field_simp
  let bad (a : ℕ) := S.biUnion fun p => A.filter fun b => t ≤ xcess p a b
  have badcard (a) (ha : a ∈ A) : (bad a).card ≤ 33 * (S.card+1)^4 := by
    have hlog2 : Real.log 2 ≤ H := Real.log_le_log (by norm_num) (by exact_mod_cast hx2)
    have hlog : Real.log (2*x : ℕ) ≤ 2 * H := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
      unfold H at *
      linarith
    have hf (p) (hp : p ∈ S) : ((A.filter fun b => t ≤ xcess p a b).card : ℝ) ≤
        1 + 32 * S.card * D^2 := by
      refine (class_cap hpos hxmax hS hsum ha hp ht).trans ?_
      gcongr
      rw [div_le_iff₀ ht]
      calc
        (S.card : ℝ) * Real.log (2*x : ℕ) ≤ S.card * (2*H) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
        _ = 32 * S.card * D^2 * t := by rw [← ht']; ring
    have htot : ((bad a).card : ℝ) ≤ S.card * (1 + 32 * S.card * D^2) := calc
      _ ≤ ((∑ p ∈ S, (A.filter fun b => t ≤ xcess p a b).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := S)
          (t := fun p => A.filter fun b => t ≤ xcess p a b))
      _ = ∑ p ∈ S, ((A.filter fun b => t ≤ xcess p a b).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _ ∈ S, (1 + 32 * S.card * D^2) := Finset.sum_le_sum hf
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h_bd : ((bad a).card : ℝ) ≤ 33 * ((S.card:ℝ)+1)^4 := by
      apply htot.trans
      dsimp only [D]
      have hs : 0 ≤ (S.card:ℝ) := Nat.cast_nonneg _
      nlinarith only [hs, sq_nonneg (S.card:ℝ), pow_nonneg hs 3, pow_nonneg hs 4]
    exact_mod_cast h_bd
  -- Outside the exceptional neighbors the gap to the common divisor is small.
  have small_gap {a b} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hgood : b ∉ bad a) :
      Real.log (max a b : ℕ) - Real.log (a.gcd b) ≤ 2 * S.card * t := by
    have hex (p) (hp : p ∈ S) : xcess p a b ≤ t := by
      apply le_of_lt
      by_contra! hh
      exact hgood (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hb, hh⟩⟩)
    have htot := two_mul_sum_xcess_ge S (hpos _ ha) (hpos _ hb) (hsum _ ha _ hb hne)
    have h' := S.sum_le_card_nsmul (fun p => xcess p a b) t hex
    simp only [nsmul_eq_mul] at h'
    linarith
  let E (a : ℕ) := insert a (bad a)
  have hE (a) (ha : a ∈ A) : (E a).card ≤ 33 * (S.card+1)^4 + 1 :=
    (Finset.card_insert_le a _).trans (Nat.add_le_add_right (badcard a ha) _)
  have hpoly : 1 ≤ (S.card + 1)^4 := Nat.one_le_pow 4 _ (by omega)
  by_cases hall : A ⊆ E x
  · have := (Finset.card_le_card hall).trans (hE _ hx); omega
  obtain ⟨c, hc, hc'⟩ := Finset.not_subset.mp hall
  have hcg : c ∉ bad x := fun h => hc' (Finset.mem_insert_of_mem h)
  have hxc : x ≠ c := by rintro rfl; exact hc' (Finset.mem_insert_self _ _)
  have hclose := small_gap hx hc hxc hcg
  rw [max_eq_left (hxmax _ hc)] at hclose
  have hsupp : (x.gcd c).primeFactors ⊆ S :=
    (Nat.primeFactors_mono (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (by omega : x+c ≠ 0)).trans (hsum _ hx _ hc hxc)
  have hsumg := sum_wval_eq S (Nat.gcd_pos_of_pos_left _ (hpos _ hx)) hsupp
  -- One prime accounts for a substantial part of the maximal element.
  have hp_exists : ∃ p ∈ S, 4 * S.card * t < wval p x := by
    by_contra! hh
    have hsum' := S.sum_le_card_nsmul (fun p => wval p (x.gcd c)) (4*S.card*t) (by
      intro p hp
      rw [wval_gcd p (hpos _ hx) (hpos _ hc)]
      exact (min_le_left _ _).trans (hh p hp))
    rw [hsumg, nsmul_eq_mul] at hsum'
    change H - _ ≤ _ at hclose
    have hgain : 2*S.card*t + S.card*(4*S.card*t) < H := by
      rw [← ht']
      dsimp [D]
      nlinarith only [ht, mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) ht.le,
        mul_nonneg (sq_nonneg (S.card:ℝ)) ht.le]
    linarith
  obtain ⟨p, hp, hplarge⟩ := hp_exists
  obtain ⟨u, hu, hpu⟩ := hprim _ hp
  have hwu : wval p u = 0 := wval_eq_zero_of_not_dvd hpu
  -- A point avoiding both anchors would be both close to and far from this p-divisibility.
  have hcover : A ⊆ E x ∪ E u := by
    intro b hb
    by_contra! h
    have hxb : x ≠ b := by rintro rfl; exact h (Finset.mem_union_left _ (Finset.mem_insert_self ..))
    have hub : u ≠ b := by rintro rfl; exact h (Finset.mem_union_right _ (Finset.mem_insert_self ..))
    have hbxg : b ∉ bad x := fun hb' => h (Finset.mem_union_left _ (Finset.mem_insert_of_mem hb'))
    have hbug : b ∉ bad u := fun hb' => h (Finset.mem_union_right _ (Finset.mem_insert_of_mem hb'))
    have hxg := small_gap hx hb hxb hbxg
    have hug := small_gap hu hb hub hbug
    have hxb' := wval_sub_wval_le (p:=p) (hpos _ hx) (hpos _ hb)
    have hbu' := wval_sub_wval_le (p:=p) (hpos _ hb) (hpos _ hu)
    rw [max_comm, Nat.gcd_comm] at hbu'
    linarith
  have hcard' := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have := hE _ hx
  have := hE _ hu
  omega

end Erdos126
