import Submission.Mass
import Submission.Deep
import Submission.Anchor
import Submission.Cover
import Submission.Normalize

/-!
# Bounding the cardinality by a polynomial in the number of primes

After removing zero and dividing out the common gcd, choose two anchors with large
relative height. Each other element has a deep excess valuation relative to one of
the anchors. We bound each of the resulting fibers by comparing pair sums with
pair differences inside that fiber.
-/

namespace Erdos126

/-- A collection of elements all having large excess at the same anchor and prime
lies in a single deep residue class: take the smallest excess in the collection. -/
private theorem fiber_bound {B S : Finset ℕ} {a p H K : ℕ} (hH : 2 ≤ H) (ha : 0 < a)
    (hpS : p ∈ S) (hprime : ∀ q ∈ S, q.Prime) (hpos : ∀ x ∈ B, 0 < x)
    (hle : ∀ x ∈ B, x ≤ H) (hsupp : Supported B S)
    (hbig : ∀ x ∈ B, Real.log (2 * (H : ℝ)) ≤ (K : ℝ) * (excess a x p : ℝ) * Real.log p) :
    B.card ≤ 1 + K * S.card := by
  obtain he | hnon := B.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image B (fun x => excess a x p) hnon
  let d := excess a x₀ p
  have hK : Real.log (2 * (H : ℝ)) ≤ (K : ℝ) * (d : ℝ) * Real.log p := hbig _ hx₀
  have hd : 0 < d := by
    by_contra! hn
    have hd0 : d = 0 := by omega
    have hL : 0 < Real.log (2 * (H : ℝ)) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ H := by exact_mod_cast hH
      linarith
    simp only [hd0, Nat.cast_zero, mul_zero, zero_mul] at hK
    exact (not_lt_of_ge hK) hL
  refine deep_bound (hprime _ hpS) hpS hH ha hd hpos ?_ hsupp ?_ hK
  · intro x hx
    apply ((hprime _ hpS).pow_dvd_iff_le_factorization (show a + x ≠ 0 by omega)).mpr
    have hle' : d ≤ (a+x).factorization p - (2*a).factorization p := hmin _ hx
    omega
  · exact fun q hq => mass_upper (hprime _ hq) hH hpos hle

private theorem normalized_card_bound {A S : Finset ℕ}
    (hpos : ∀ x ∈ A, 0 < x) (hnop : ∀ p : ℕ, p.Prime → ∃ x ∈ A, ¬ p ∣ x)
    (hsupp : Supported A S) (hprime : ∀ p ∈ S, p.Prime) :
    A.card ≤ 2 + 2 * S.card * (1 + (8 * S.card * (S.card + 1)) * S.card) := by
  classical
  by_cases hsmall : A.card ≤ 1
  · omega
  have hnon : A.Nonempty := Finset.card_pos.mp (by omega)
  let H := A.max' hnon
  have hm : H ∈ A := A.max'_mem hnon
  have hle (x) (hx : x ∈ A) : x ≤ H := Finset.le_max' A x hx
  have hother : ∃ c ∈ A, c ≠ H := by
    by_contra! hall
    have hsub : A ⊆ {H} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
    exact hsmall (by simpa using Finset.card_le_card hsub)
  have hH : 2 ≤ H := by
    obtain ⟨c, hc, hcH⟩ := hother
    have := hpos _ hc
    have := hle _ hc
    omega
  obtain ⟨b, hb, hbH, hfar⟩ := exists_far hH hm hother hpos hnop hsupp
  let T : Finset ℕ := {H,b}
  have hT : T ⊆ A := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hm
    · exact hb
  have hTc : T.card = 2 := by simp [T, Ne.symm hbH]
  let K := 8 * S.card * (S.card + 1)
  let B (i : ℕ × ℕ) := A.filter (fun x => Real.log (2 * (H : ℝ)) ≤
      (K : ℝ) * (excess i.1 x i.2 : ℝ) * Real.log i.2)
  have hB (i) : B i ⊆ A := Finset.filter_subset _ _
  have hsize (i) (hi : i ∈ T ×ˢ S) : (B i).card ≤ 1 + K * S.card := by
    obtain ⟨ha, hp⟩ := Finset.mem_product.mp hi
    apply fiber_bound hH (hpos _ (hT ha)) hp hprime
    · exact fun x hx => hpos _ (hB _ hx)
    · exact fun x hx => hle _ (hB _ hx)
    · exact fun x hx y hy => hsupp x (hB _ hx) y (hB _ hy)
    · exact fun x hx => (Finset.mem_filter.mp hx).2
  have hcov : A ⊆ T ∪ ((T ×ˢ S).biUnion B) := by
    intro x hx
    apply Finset.mem_union.mpr
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    right
    have hneq : H ≠ x ∧ b ≠ x := by
      simpa [T, eq_comm] using hxT
    obtain ⟨a, ha, p, hp, he⟩ := prime_cover hH (hpos _ hb) (hpos _ hx)
      (hsupp H hm x hx hneq.1) (hsupp b hb x hx hneq.2) hprime hfar
    exact Finset.mem_biUnion.mpr ⟨(a,p), Finset.mem_product.mpr ⟨ha,hp⟩,
      Finset.mem_filter.mpr ⟨hx,he⟩⟩
  calc
    A.card ≤ (T ∪ ((T ×ˢ S).biUnion B)).card := Finset.card_le_card hcov
    _ ≤ T.card + ((T ×ˢ S).biUnion B).card := Finset.card_union_le ..
    _ ≤ T.card + ∑ i ∈ T ×ˢ S, (B i).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ T.card + ∑ _i ∈ T ×ˢ S, (1 + K * S.card) :=
      Nat.add_le_add_left (Finset.sum_le_sum hsize) _
    _ = _ := by simp [hTc, K]

/-- In particular, a set of `n` naturals with sums supported on `s` primes
has `n = O((s+1)^4)`. -/
theorem supported_card_bound {A S : Finset ℕ}
    (hsupp : Supported A S) (hprime : ∀ p ∈ S, p.Prime) :
    A.card ≤ 1 + (2 + 2 * S.card * (1 + (8 * S.card * (S.card + 1)) * S.card)) :=
  normalize_bound hsupp (by omega) fun _ hpos hnop hs => normalized_card_bound hpos hnop hs hprime

/-- Taking the prime factors of the product appearing in the question gives a support set. -/
theorem supported_by_product (A : Finset ℕ) :
    Supported A (∏ ⟨a, b⟩ ∈ A.offDiag, (a+b)).primeFactors := by
  let F (z : ℕ × ℕ) := z.1 + z.2
  have hprod : (∏ z ∈ A.offDiag, F z) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    have hne := (Finset.mem_offDiag.mp hz).2.2
    dsimp [F]
    omega
  intro x hx y hy hne
  apply Nat.primeFactors_mono (n := ∏ z ∈ A.offDiag, F z) _ hprod
  exact Finset.dvd_prod_of_mem F (a := (x,y)) (Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩)

end Erdos126
