import FormalConjecturesUtil

/-!
# Expansion of a separated integer linear form into binary weights

If an integer linear form has no nonzero integral zero in the open cube of radius
`2^k`, each of its coefficients can be expanded into a block of `k` binary
weights. Distinctness follows by grouping contributions within each block.
-/

namespace Erdos1
open Finset

private theorem radix_image {ι : Type*} [DecidableEq ι] (U : Finset ι) (w : ι → ℕ)
    (hu : ∀ S ⊆ U, ∀ T ⊆ U, S.sum w = T.sum w → S = T) :
    Set.InjOn w ↑U ∧ (fun (s : (U.image w).powerset) ↦ s.val.sum id).Injective := by
  have hi : Set.InjOn w ↑U := by
    intro a ha b hb h
    have h' : ({a} : Finset ι) = {b} := hu {a} (singleton_subset_iff.mpr ha) {b}
      (singleton_subset_iff.mpr hb) (by simpa using h)
    simpa using h'
  refine ⟨hi, ?_⟩
  rintro ⟨S,hS⟩ ⟨T,hT⟩ he
  change S.sum id = T.sum id at he
  obtain ⟨S',hs,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hS)
  obtain ⟨T',ht,rfl⟩ := subset_image_iff.mp (mem_powerset.mp hT)
  rw [Finset.sum_image (hi.mono hs), Finset.sum_image (hi.mono ht)] at he
  exact Subtype.ext (congrArg (Finset.image w) (hu S' hs T' ht he))

/-- Binary expansion of integer coefficients with separated box sums. -/
theorem radix_weights {d k : ℕ} (a : Fin (d+1) → ℤ) (hk : 0 < k)
    (hker : ∀ z : Fin (d+1) → ℤ, (∀ i, |z i| < (2:ℤ)^k) → (∑ i, a i * z i) = 0 → z = 0)
    {e : ℚ} (hsz : ∀ i, |(a i : ℚ)| ≤ e * (2:ℚ)^(k*d)) :
    ∃ (N : ℕ) (A : Finset ℕ),
       (A ⊆ Icc 1 N ∧ (fun (s : A.powerset) ↦ s.val.sum id).Injective) ∧
       N ≠ 0 ∧ (N : ℚ) ≤ e * (2:ℚ)^A.card := by
  classical
  let U := (univ : Finset (Fin (d+1))) ×ˢ (range k)
  let w (p : Fin (d+1) × ℕ) : ℕ := (a p.1).natAbs * 2^p.2
  let bits (S : Finset (Fin (d+1) × ℕ)) (i : Fin (d+1)) := (range k).filter (fun j ↦ (i,j) ∈ S)
  let digit (S : Finset (Fin (d+1) × ℕ)) (i : Fin (d+1)) : ℕ := ∑ j ∈ bits S i, 2^j
  have hsd (S) (hS : S ⊆ U) : S.sum w = ∑ i, (a i).natAbs * digit S i := by
    have hf : U.filter (· ∈ S) = S := by simpa only [filter_mem_eq_inter] using inter_eq_right.mpr hS
    calc
      S.sum w = (U.filter (· ∈ S)).sum w := by rw [hf]
      _ = ∑ i, (a i).natAbs * digit S i := by
        simp only [U, w, digit, bits, Finset.sum_filter, Finset.sum_product, Finset.mul_sum, mul_ite, mul_zero]
  have hdig (S i) : digit S i < 2^k := by
    have hh : digit S i ≤ ∑ j ∈ range k, 2^j :=
      Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    have hgeom : (∑ j ∈ range k, 2^j) + 1 = 2^k := by
      simpa using geom_sum_mul_add (1:ℕ) k
    omega
  have hu (S) (hS : S ⊆ U) (T) (hT : T ⊆ U) (h : S.sum w = T.sum w) : S = T := by
    rw [hsd S hS, hsd T hT] at h
    let diff (i : Fin (d+1)) : ℤ := (digit S i : ℤ) - (digit T i : ℤ)
    let z (i : Fin (d+1)) : ℤ := if a i < 0 then -diff i else diff i
    have hz (i) : |z i| < (2:ℤ)^k := by
      have hs : (digit S i : ℤ) < (2:ℤ)^k := by exact_mod_cast hdig S i
      have ht : (digit T i : ℤ) < (2:ℤ)^k := by exact_mod_cast hdig T i
      have hb : |diff i| < (2:ℤ)^k := by dsimp [diff]; rw [abs_lt]; omega
      by_cases ha : a i < 0 <;> simpa [z,ha] using hb
    have hz' : ∑ i, a i * z i = 0 := by
      have h' : (∑ i, ((a i).natAbs:ℤ) * digit S i) = ∑ i, ((a i).natAbs:ℤ) * digit T i := by
        exact_mod_cast h
      have hx i : a i * z i = ((a i).natAbs:ℤ) * diff i := by
        rw [Int.natCast_natAbs]
        by_cases ha : a i < 0
        · simp [z,ha,abs_of_neg ha]
        · simp [z,ha,abs_of_nonneg (le_of_not_gt ha)]
      simp_rw [hx, diff, mul_sub, sum_sub_distrib, h', sub_self]
    have zz := hker z hz hz'
    have hbits (i) : bits S i = bits T i := by
      apply Finset.geomSum_injective (show 2 ≤ 2 from le_rfl)
      change digit S i = digit T i
      have hi := congrFun zz i
      simp only [Pi.zero_apply] at hi
      by_cases ha : a i < 0 <;> simp [z,ha,diff,sub_eq_zero] at hi <;> omega
    ext ⟨i,j⟩
    constructor <;> intro hxy
    · have hj := (mem_product.mp (hS hxy)).2
      have hmem : j ∈ bits S i := mem_filter.mpr ⟨hj,hxy⟩
      rw [hbits i] at hmem
      exact (mem_filter.mp hmem).2
    · have hj := (mem_product.mp (hT hxy)).2
      have hmem : j ∈ bits T i := mem_filter.mpr ⟨hj,hxy⟩
      rw [←hbits i] at hmem
      exact (mem_filter.mp hmem).2
  obtain ⟨hw,hw_sum⟩ := radix_image U w hu
  let A := U.image w
  have hn : A.Nonempty := ((univ_nonempty : (univ : Finset (Fin (d+1))).Nonempty).product
    (Finset.nonempty_range_iff.mpr hk.ne')).image w
  let N := A.max' hn
  have hN : N ∈ A := max'_mem _ _
  have hpos (x) (hx : x ∈ A) : 0 < x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    by_contra! h
    have hzero : w p = 0 := Nat.eq_zero_of_le_zero h
    have := hu {p} (singleton_subset_iff.mpr hp) ∅ (empty_subset _) (by simpa using hzero)
    simp at this
  have hc : A.card = k * (d+1) := by
    rw [show A.card = U.card from card_image_of_injOn hw]
    simp [U, Nat.mul_comm]
  refine ⟨N, A, ⟨fun x hx ↦ mem_Icc.mpr ⟨hpos _ hx, le_max' _ _ hx⟩, hw_sum⟩, (hpos N hN).ne', ?_⟩
  obtain ⟨p,hp,he⟩ := mem_image.mp hN
  have hj : p.2 < k := mem_range.mp (mem_product.mp hp).2
  have hjpow : (2:ℚ)^p.2 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hj.le
  rw [← he, hc, Nat.mul_add, Nat.mul_one, pow_add]
  change (((a p.1).natAbs * 2^p.2 : ℕ) : ℚ) ≤ _
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact le_trans (mul_le_mul (hsz p.1) hjpow (by positivity) ((abs_nonneg _).trans (hsz p.1)))
    (le_of_eq (mul_assoc ..))

/-- It suffices to produce arbitrarily small normalized integer forms with trivial
kernel in the indicated integral cube. This theorem does not use the conjecture. -/
theorem radix_disproof
    (h : ∀ e : ℚ, 0 < e → ∃ (d k : ℕ) (a : Fin (d+1) → ℤ),
      0 < k ∧ (∀ z : Fin (d+1) → ℤ, (∀ i, |z i| < (2:ℤ)^k) → (∑ i, a i * z i) = 0 → z = 0) ∧
      (∀ i, |(a i : ℚ)| ≤ e * (2:ℚ)^(k*d))) :
    ¬ ∃ C > (0:ℝ), ∀ (N : ℕ) (A : Finset ℕ) (_ :
      A ⊆ Icc 1 N ∧ (fun (s : A.powerset) ↦ s.val.sum id).Injective),
      N ≠ 0 → C * 2^A.card < N := by
  rintro ⟨C,hC,H⟩
  obtain ⟨e,he0,he⟩ := exists_rat_btwn hC
  obtain ⟨d,k,a,hk,hker,hsz⟩ := h e (by exact_mod_cast he0)
  obtain ⟨N,A,hA,hN,hbound⟩ := radix_weights a hk hker hsz
  have hl := H N A hA hN
  have hr : (N:ℝ) ≤ (e:ℝ)*2^A.card := by exact_mod_cast hbound
  exact (not_lt_of_ge hr) ((mul_lt_mul_of_pos_right he (by positivity)).trans hl)

end Erdos1
