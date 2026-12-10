import Submission.DetCert
import Submission.Star
import Submission.Diameter
import Submission.Smooth

/-!
# Covering the vertices by prime-power stars

Let `D` be the largest reduced denominator of a signed ratio, and `s` the number of
available primes. Every vertex is linked to one of the two endpoints of a diameter pair
by a denominator with a prime-power part `q` such that `D ≤ q ^ (3*s)`. For fixed endpoint
and prime, taking the *smallest* such part on the star allows the determinant bound to count
all leaves at once.
-/

namespace Erdos126.Aux

private noncomputable def leaves (A : Finset ℕ) (s D a p : ℕ) : Finset ℕ :=
  A.filter fun b ↦ D ≤ (p ^ (r a b).den.factorization p) ^ (s * 3)

private theorem card_leaves {A : Finset ℕ} {s D a p L : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hpos : ∀ b ∈ A, 0 < b) (hD : 1 < D) (hL : 0 < L)
    (hLD : L ≤ D ^ s) (hden : ∀ i ∈ A, ∀ j ∈ A, (r i j).den ∣ L) :
    (leaves A s D a p).card ≤ s * 3 * s + 1 := by
  classical
  let B := leaves A s D a p
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with hB | hB
  · simp [hB]
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image (fun t ↦ (r a t).den.factorization p) hB
  let k := (r a b).den.factorization p
  have hsize : D ≤ (p ^ k) ^ (s * 3) := (Finset.mem_filter.mp hb).2
  have hk : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero, one_pow] at hsize
    omega
  let x := B.orderEmbOfFin rfl
  have hxB (i : Fin B.card) : x i ∈ B := B.orderEmbOfFin_mem rfl i
  have hxA (i : Fin B.card) : x i ∈ A := (Finset.mem_filter.mp (hxB i)).1
  have hxp (i : Fin B.card) : 0 < x i := hpos _ (hxA i)
  have hstar (i : Fin B.card) : p ^ k ∣ (r a (x i)).den :=
    (hp.pow_dvd_iff_le_factorization (r a (x i)).den_ne_zero).mpr (hmin _ (hxB i))
  have hcert := det_certificate x x.injective hxp hL (fun i j ↦ hden _ (hxA i) _ (hxA j))
  have hpow := star_power x x.injective hxp ha hp hk hstar hcert (Finset.card_pos.mpr hB)
  have hbound : (p ^ k) ^ (B.card - 1) ≤ (p ^ k) ^ (s * 3 * s) := calc
    _ ≤ L := hpow
    _ ≤ D ^ s := hLD
    _ ≤ ((p ^ k) ^ (s * 3)) ^ s := Nat.pow_le_pow_left hsize _
    _ = _ := (pow_mul ..).symm
  have := (Nat.pow_le_pow_iff_right (Nat.one_lt_pow hk.ne' hp.one_lt)).mp hbound
  omega

/-- A set of distinct positive vertices with reduced denominators supported on `s`
primes has at most `2*s*(3*s^2+1)` vertices (apart from the singleton case). -/
theorem card_pos_vertices {A S : Finset ℕ} (hcard : 1 < A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, (r a b).den.primeFactors ⊆ S) :
    A.card ≤ 2 * (S.card * (S.card * 3 * S.card + 1)) := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  have hnA : A.Nonempty := ⟨u, hu⟩
  let d (t : ℕ × ℕ) := (r t.1 t.2).den
  let U := (A ×ˢ A).image d
  obtain ⟨⟨x, y⟩, hpair, hmax⟩ := (A ×ˢ A).exists_max_image d (hnA.product hnA)
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hpair
  let D := (r x y).den
  have hD : 1 < D := (r_den_gt_one (hpos _ hu) (hpos _ hv) huv).trans_le
    (hmax (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩))
  have hxy : x ≠ y := by
    rintro rfl
    simp [D, r_self] at hD
  obtain ⟨L, hL, hLD, hcommon⟩ := common_multiple (S := S) (U := U) (Nat.zero_lt_of_lt hD) (by
    rintro d' hd'
    obtain ⟨⟨b,c⟩, hbc, rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    exact ⟨(r b c).den_pos, hmax _ hbc, hsupp _ hb _ hc⟩)
  have hden (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : (r a b).den ∣ L :=
    hcommon _ (Finset.mem_image_of_mem d (Finset.mem_product.mpr ⟨ha,hb⟩ : (a,b) ∈ A ×ˢ A))
  let s := S.card
  let near (a : ℕ) := S.biUnion (leaves A s D a)
  have hnear (a : ℕ) (ha : a ∈ A) : (near a).card ≤ s * (s * 3 * s + 1) := calc
    _ ≤ ∑ p ∈ S, (leaves A s D a p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, (s * 3 * s + 1) := Finset.sum_le_sum fun p hp ↦
      card_leaves (hS _ hp) (hpos _ ha) hpos hD hL hLD hden
    _ = _ := by simp [s]
  have hmem (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A)
      (hd : D ≤ (r a b).den ^ 3) : b ∈ near a := by
    have hab : 1 < (r a b).den := by
      by_contra! h
      have := Nat.pow_le_pow_left h 3
      simp only [one_pow] at this
      omega
    obtain ⟨p, hp, _, hlarge⟩ := large_prime_part hab (hsupp _ ha _ hb)
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
    rw [pow_mul]
    exact hd.trans (Nat.pow_le_pow_left hlarge 3)
  have hcover : A ⊆ near x ∪ near y := by
    intro b hb
    have ht := r_den_triangle (hpos _ hb) (hpos _ hx) (hpos _ hy) hxy
    rcases le_total (r x b).den (r y b).den with h | h
    · rw [max_eq_right h] at ht
      exact Finset.mem_union_right _ (hmem _ hy _ hb ht)
    · rw [max_eq_left h] at ht
      exact Finset.mem_union_left _ (hmem _ hx _ hb ht)
  calc
    A.card ≤ (near x ∪ near y).card := Finset.card_le_card hcover
    _ ≤ (near x).card + (near y).card := Finset.card_union_le ..
    _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add (hnear _ hx) (hnear _ hy)

/-- Uniform polynomial bound on the size of any set in terms of the prime support
of its restricted pair sums. Erasing zero loses at most one vertex. -/
theorem card_bound (A : Finset ℕ) :
    A.card ≤ 8 * ((∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card + 1) ^ 3 := by
  classical
  let P := ∏ t ∈ A.offDiag, (t.1 + t.2)
  let S := P.primeFactors
  let B := A.erase 0
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht ↦ by
    have := (Finset.mem_offDiag.mp ht).2.2
    omega
  have hB (a : ℕ) (ha : a ∈ B) : 0 < a ∧ a ∈ A := by
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp ha
    exact ⟨Nat.pos_of_ne_zero hn, hm⟩
  have hAB : A.card ≤ B.card + 1 := by
    by_cases h : 0 ∈ A
    · rw [show B.card = A.card - 1 from Finset.card_erase_of_mem h]; omega
    · simp [B, Finset.erase_eq_of_notMem h]
  change A.card ≤ 8 * (S.card + 1) ^ 3
  by_cases hc : 1 < B.card
  · have h := card_pos_vertices (S := S) hc (fun a ha ↦ (hB a ha).1)
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) (by
        intro a ha b hb
        rcases eq_or_ne a b with rfl | hne
        · simp [r_self]
        apply Nat.primeFactors_mono _ hP
        apply (r_den_dvd_add (hB _ ha).1 (hB _ hb).1).trans
        exact Finset.dvd_prod_of_mem (fun t : ℕ × ℕ ↦ t.1 + t.2)
          (Finset.mem_offDiag.mpr ⟨(hB _ ha).2, (hB _ hb).2, hne⟩ : (a, b) ∈ A.offDiag))
    nlinarith only [hAB, h, Nat.zero_le S.card, Nat.zero_le (S.card ^ 2), Nat.zero_le (S.card ^ 3)]
  · have hsmall : A.card ≤ 2 := by omega
    have hpow : 0 < (S.card + 1) ^ 3 := by positivity
    omega

end Erdos126.Aux
