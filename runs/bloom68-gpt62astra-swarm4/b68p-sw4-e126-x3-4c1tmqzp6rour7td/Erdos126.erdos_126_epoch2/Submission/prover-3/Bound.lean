import Submission.Arithmetic
import Submission.Clusters

/-! # Bounding a positive set by the primes dividing its restricted pair sums

Choose two points which realize the diameter `D` for the height of reduced ratios.
Every point has height at least `D/2` from one of these two anchors. The height bound in
terms of the factorization of the reduced pair sum then places it in a prime-power
cluster around the *negative* of the anchor. Within each cluster all points give
identical non-self-opposite residues through a long prefix of levels. The signed
collision inequality bounds the size of each of the resulting `2 * P.card` clusters.
-/

namespace E126Aux
open Finset

/-- If all pair sums of a set of positive integers factor over `P`, its size is polynomial
in the cardinality of `P`. The polynomial exponent here is not optimized. -/
theorem card_bound {A P : Finset ℕ} (hA : ∀ x∈A, 0 < x) (hP : ∀ p∈P, p.Prime)
    (hsupp : ∀ a∈A, ∀ b∈A, a ≠ b → (a+b).primeFactors ⊆ P) :
    A.card ≤ 256 + 16 * P.card ^ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAn
  · simp
  obtain ⟨⟨u,v⟩, huv, hdiam⟩ := (A ×ˢ A).exists_max_image (fun z => ht z.1 z.2) (hAn.product hAn)
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  let D := ht u v
  have hmax {x y : ℕ} (hx : x∈A) (hy : y∈A) : ht x y ≤ D :=
    hdiam (x,y) (mem_product.mpr ⟨hx,hy⟩)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hsmall : D ≤ 4 * Real.log 2
  · have h := card_le_of_small_ht (hA u hu) (fun x hx => ⟨hA x hx, (hmax hu hx).trans hsmall⟩)
    omega
  have hD : 4 * Real.log 2 < D := lt_of_not_ge hsmall
  have hD0 : 0 < D := by linarith
  have huvne : u ≠ v := by
    intro hh
    have he : D = 0 := by simp [D, hh, ht_self (hA v hv)]
    linarith
  have hPn : P.Nonempty := by
    by_contra! hh
    have h := ht_le_plus (hA u hu) (hA v hv) huvne hP (hsupp u hu v hv huvne)
    change D ≤ _ at h
    simp [hh] at h
    linarith
  have hr : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hPn
  have hlog {p : ℕ} (hp : p∈P) : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hP p hp).one_lt)
  let K (p : ℕ) : ℕ := ⌊(D+Real.log 2)/Real.log p⌋₊
  have hL (p) (hp : p∈P) : (K p : ℝ) * Real.log p ≤ D + Real.log 2 :=
    (le_div_iff₀ (hlog hp)).mp <| Nat.floor_le (div_nonneg (by linarith) (hlog hp).le)
  have hplus {x y : ℕ} (hx : x∈A) (hy : y∈A) {p : ℕ} (hp : p∈P) : plusDepth p x y ≤ K p := by
    apply Nat.le_floor
    exact (le_div_iff₀ (hlog hp)).mpr <| (plus_cap (hP p hp) (hA x hx) (hA y hy)).trans
      (add_le_add_left (hmax hx hy) _)
  let T := D / (4 * P.card)
  let B (i p : ℕ) := A.filter fun x => T ≤ (plusDepth p i x : ℝ) * Real.log p
  have Bsub (i p : ℕ) : B i p ⊆ A := filter_subset _ _
  -- Each substantial prime-power cluster can contain only quadratically many points.
  have hB {i : ℕ} (hi : i∈A) (p) (hp : p∈P) : (B i p).card ≤ 8 * P.card ^ 2 := by
    rcases (B i p).eq_empty_or_nonempty with hem | hn
    · simp [hem]
    obtain ⟨z,hz,hzmin⟩ := (B i p).exists_min_image (plusDepth p i) hn
    have hth : T ≤ (plusDepth p i z : ℝ) * Real.log p := (mem_filter.mp hz).2
    have hcb := cluster_bound (c := arCode) (opp := arOpp) (B := B i p) (P := P)
      (q := p) (d := plusDepth p i z) (K := K)
      (fun p _ k _ => arOpp_inv p k) (fun _ h => (hlog h).le) hL
      (fun x hx y hy hne => off_score (hA x (Bsub i p hx)) (hA y (Bsub i p hy)) hne hP
        (hsupp x (Bsub i p hx) y (Bsub i p hy) hne) (fun _ h => hplus (Bsub i p hx) (Bsub i p hy) h))
      hp (hplus hi (Bsub i p hz) hp) (fun k hk x hx y hy =>
        high_share (hP p hp) (hA i hi) (hA x (Bsub i p hx)) (hA y (Bsub i p hy))
          (lt_of_lt_of_le hk (hzmin _ hx)) (lt_of_lt_of_le hk (hzmin _ hy))) hn
    have hcalc := (mul_le_mul_of_nonneg_left hth (Nat.cast_nonneg (B i p).card)).trans hcb
    dsimp [T] at hcalc
    rw [← mul_div_assoc] at hcalc
    have hmul := (div_le_iff₀ (by positivity : 0 < (4:ℝ) * P.card)).mp hcalc
    have hres : ((B i p).card : ℝ) * D ≤ (8 * (P.card:ℝ)^2) * D := calc
      _ ≤ P.card * (D + Real.log 2) * (4 * P.card) := hmul
      _ ≤ P.card * (2 * D) * (4 * P.card) := by gcongr; linarith
      _ = _ := by ring
    exact_mod_cast (le_of_mul_le_mul_right hres hD0)
  -- At least one substantial cluster captures every point far from the anchor.
  have hfar {i x : ℕ} (hi : i∈A) (hx : x∈A) (hfar : D / 2 ≤ ht i x) : x ∈ P.biUnion (B i) := by
    have hne : i ≠ x := by
      rintro rfl
      rw [ht_self (hA i hi)] at hfar
      linarith
    have hsum := ht_le_plus (hA i hi) (hA x hx) hne hP (hsupp i hi x hx hne)
    apply mem_biUnion.mpr
    by_contra! hnone
    have hl : ∀ p∈P, (plusDepth p i x : ℝ) * Real.log p < T := fun p hp =>
      lt_of_not_ge (fun h => hnone p hp (mem_filter.mpr ⟨hx,h⟩))
    have hlt := sum_lt_sum_of_nonempty hPn hl
    have hval : (∑ _p ∈ P, T) = D / 4 := by
      simp only [sum_const, nsmul_eq_mul, T]
      field_simp
    rw [hval] at hlt
    linarith
  have hcover : A ⊆ P.biUnion (B u) ∪ P.biUnion (B v) := by
    intro x hx
    have htri := ht_triangle (hA u hu) (hA x hx) (hA v hv)
    rw [ht_symm x v] at htri
    change D ≤ _ at htri
    apply mem_union.mpr
    by_cases h : D/2 ≤ ht u x
    · exact Or.inl (hfar hu hx h)
    · exact Or.inr (hfar hv hx (by linarith))
  have hbnd {i : ℕ} (hi : i∈A) : (P.biUnion (B i)).card ≤ 8 * P.card ^ 3 := calc
    _ ≤ ∑ p ∈ P, (B i p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ P, 8 * P.card ^ 2 := sum_le_sum (hB hi)
    _ = _ := by simp; ring
  exact (card_le_card hcover).trans <| (card_union_le _ _).trans <|
    (Nat.add_le_add (hbnd hu) (hbnd hv)).trans (by omega)

end E126Aux
