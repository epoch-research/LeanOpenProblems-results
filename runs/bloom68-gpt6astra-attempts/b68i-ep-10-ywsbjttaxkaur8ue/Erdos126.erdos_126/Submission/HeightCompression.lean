import FormalConjecturesUtil

/-!
# Prime-supported arithmetic and height compression

Arithmetic ingredients for the Erdős 126 argument, independent of the local kernels:
prime-valuation logarithmic sums, normalization by the vertex gcd, and the
maximum-valuation-anchor bound for a star of prime-supported sums.

`PrimeSupported S n` means that every prime divisor of `n` lies in `S`.
`SumSupported A S` imposes this condition on the sums of distinct vertices of `A`.
All vertices are positive natural numbers.
-/

namespace Erdos126Arithmetic

/-- Every prime divisor of `n` belongs to `S`. -/
def PrimeSupported (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S

/-- The sums of distinct vertices of `A` have all their prime divisors in `S`. -/
def SumSupported (A : Finset ℕ+) (S : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    ∀ p : ℕ, p.Prime → p ∣ (a : ℕ) + (b : ℕ) → p ∈ S

lemma SumSupported.mono {A B : Finset ℕ+} {S : Finset ℕ}
    (h : SumSupported A S) (hBA : B ⊆ A) : SumSupported B S := by
  intro a ha b hb hab
  exact h a (hBA ha) b (hBA hb) hab

/-- The prime-valuation logarithmic sum is exactly the logarithm of a supported number. -/
theorem sum_padicValNat_mul_log_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) (hsupport : PrimeSupported S n) :
    (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log (p : ℝ)) = Real.log (n : ℝ) := by
  have hsubset : n.factorization.support ⊆ S := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)
    exact hsupport p hp'.1 hp'.2.1
  rw [Real.log_nat_eq_sum_factorization,
    Finsupp.sum_of_support_subset _ hsubset _ (by intros; simp)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_def n (hS p hp)]

/-- A partial prime-valuation logarithmic sum never exceeds the logarithm. -/
theorem sum_padicValNat_mul_log_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ S, (padicValNat p n : ℝ) * Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  classical
  let T := S ∪ n.primeFactors
  have hT : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hsupp : PrimeSupported T n := by
    intro p hp hpd
    exact Finset.mem_union_right S (Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩)
  rw [← sum_padicValNat_mul_log_eq T hT n hsupp]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intro p hp _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hT p hp).one_le))

/-- Gcd one supplies a separate zero-valuation witness at every prime. -/
theorem exists_zero_padicValNat_of_gcd_eq_one (B : Finset ℕ+)
    (hB : B.gcd (fun b => (b : ℕ)) = 1) (p : ℕ) (hp : p.Prime) :
    ∃ b ∈ B, padicValNat p (b : ℕ) = 0 := by
  by_contra! h
  have hpd : p ∣ B.gcd (fun b => (b : ℕ)) := by
    apply Finset.dvd_gcd
    intro b hb
    exact dvd_of_one_le_padicValNat (Nat.one_le_iff_ne_zero.mpr (h b hb))
  rw [hB] at hpd
  exact hp.not_dvd_one hpd

/-- Divide every vertex by the common gcd. The resulting positive set has the same
cardinality, the same allowed prime support for pair sums, and gcd one. -/
theorem exists_gcd_one_normalization (A : Finset ℕ+) (S : Finset ℕ)
    (hA : A.Nonempty) (hsupport : SumSupported A S) :
    ∃ B : Finset ℕ+, B.card = A.card ∧ SumSupported B S ∧
      B.gcd (fun b => (b : ℕ)) = 1 := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  let g : ℕ := A.gcd (fun a => (a : ℕ))
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    exact Finset.gcd_ne_zero_iff.mpr ⟨a₀, ha₀, a₀.ne_zero⟩
  have hgd : ∀ a ∈ A, g ∣ (a : ℕ) := fun a ha => Finset.gcd_dvd ha
  have hquot : ∀ a ∈ A, 0 < (a : ℕ) / g := by
    intro a ha
    exact Nat.div_pos (Nat.le_of_dvd a.pos (hgd a ha)) hg
  let f : ℕ+ → ℕ+ := fun a => ((a : ℕ) / g).toPNat'
  have hf : ∀ a ∈ A, (f a : ℕ) = (a : ℕ) / g := by
    intro a ha
    exact (Nat.toPNat'_coe _).trans (if_pos (hquot a ha))
  have hmul : ∀ a ∈ A, g * (f a : ℕ) = (a : ℕ) := by
    intro a ha
    rw [hf a ha]
    exact Nat.mul_div_cancel' (hgd a ha)
  have hinj : Set.InjOn f (A : Set ℕ+) := by
    intro a ha b hb hab
    apply PNat.coe_injective
    rw [← hmul a ha, ← hmul b hb, hab]
  refine ⟨A.image f, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro a ha b hb hab p hp hpd
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    apply hsupport u hu v hv (fun huv => hab (congrArg f huv)) p hp
    rw [← hmul u hu, ← hmul v hv, ← Nat.mul_add]
    exact dvd_mul_of_dvd_right hpd g
  · rw [Finset.gcd_image]
    change A.gcd (fun a => (f a : ℕ)) = 1
    calc
      A.gcd (fun a => (f a : ℕ)) = A.gcd (fun a => (a : ℕ) / g) :=
        Finset.gcd_congr rfl hf
      _ = 1 := Finset.gcd_div_eq_one ha₀ a₀.ne_zero

/-- Normalization with the prime-by-prime witnesses needed in the covering argument.
The nonempty hypothesis suffices; in particular this applies when `2 ≤ A.card`. -/
theorem exists_normalized_of_nonempty (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hA : A.Nonempty) (hsupport : SumSupported A S) :
    ∃ B : Finset ℕ+, B.card = A.card ∧ SumSupported B S ∧
      ∀ p ∈ S, ∃ b ∈ B, padicValNat p (b : ℕ) = 0 := by
  obtain ⟨B, hcard, hsupp, hgcd⟩ := exists_gcd_one_normalization A S hA hsupport
  exact ⟨B, hcard, hsupp, fun p hp =>
    exists_zero_padicValNat_of_gcd_eq_one B hgcd p (hS p hp)⟩

/-- The normalization API for cliques with at least two vertices. -/
theorem exists_normalized (A : Finset ℕ+) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hA : 2 ≤ A.card) (hsupport : SumSupported A S) :
    ∃ B : Finset ℕ+, B.card = A.card ∧ SumSupported B S ∧
      ∀ p ∈ S, ∃ b ∈ B, padicValNat p (b : ℕ) = 0 := by
  apply exists_normalized_of_nonempty A S hS _ hsupport
  exact Finset.card_pos.mp (by omega)

/-- A common divisor of two translated numbers divides the distance of the shifts. -/
lemma dvd_dist_of_dvd_add {d x a b : ℕ} (ha : d ∣ x + a) (hb : d ∣ x + b) :
    d ∣ Nat.dist a b := by
  rw [← Nat.dist_add_add_left x a b, Nat.dist]
  exact Nat.dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

/-- Prime-by-prime valuation domination by chosen anchors implies divisibility by
one difference for each *distinct* anchor. Repeated anchors are not counted twice.
The statement also holds if an anchor equals `i`, when the product is zero. -/
theorem sum_dvd_prod_dist_of_valuation_le (S : Finset ℕ) (x i : ℕ+)
    (j : S → ℕ+) (hsupport : PrimeSupported S ((x : ℕ) + (i : ℕ)))
    (hval : ∀ p : S, padicValNat (p : ℕ) ((x : ℕ) + (i : ℕ)) ≤
      padicValNat (p : ℕ) ((x : ℕ) + (j p : ℕ))) :
    (x : ℕ) + (i : ℕ) ∣
      ∏ b ∈ Finset.univ.image j, Nat.dist (i : ℕ) (b : ℕ) := by
  classical
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  have hpS : p ∈ S := hsupport p hp (Nat.dvd_of_pow_dvd (by omega) hpk)
  let q : S := ⟨p, hpS⟩
  let : Fact p.Prime := ⟨hp⟩
  have hki : k ≤ padicValNat p ((x : ℕ) + (i : ℕ)) :=
    (padicValNat_dvd_iff_le (by have := x.pos; omega)).mp hpk
  have hkj : p ^ k ∣ (x : ℕ) + (j q : ℕ) :=
    (padicValNat_dvd_iff_le (by have := x.pos; omega)).mpr (hki.trans (hval q))
  exact (dvd_dist_of_dvd_add hpk hkj).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩))

/-- Choose, independently at each coordinate in `S`, a vertex maximizing the
valuation of its sum with `x`. Ties are allowed. -/
theorem exists_max_valuation_anchors (E : Finset ℕ+) (S : Finset ℕ) (x : ℕ+)
    (hE : E.Nonempty) :
    ∃ j : S → ℕ+, (∀ p, j p ∈ E) ∧
      ∀ p : S, ∀ i ∈ E, padicValNat (p : ℕ) ((x : ℕ) + (i : ℕ)) ≤
        padicValNat (p : ℕ) ((x : ℕ) + (j p : ℕ)) := by
  classical
  have h : ∀ p : S, ∃ j ∈ E, ∀ i ∈ E,
      padicValNat (p : ℕ) ((x : ℕ) + (i : ℕ)) ≤
        padicValNat (p : ℕ) ((x : ℕ) + (j : ℕ)) := by
    intro p
    exact E.exists_max_image (fun i => padicValNat (p : ℕ) ((x : ℕ) + (i : ℕ))) hE
  choose j hj hmax using h
  exact ⟨j, hj, hmax⟩

/-- A supported star admits at most `S.card` distinct maximum-valuation anchors.
Every star sum divides the product of its distances from these anchors. For an
unchosen vertex all these distances, and hence the product, are positive. -/
theorem exists_star_anchors (E : Finset ℕ+) (S : Finset ℕ) (x : ℕ+)
    (hE : E.Nonempty)
    (hsupport : ∀ b ∈ E, PrimeSupported S ((x : ℕ) + (b : ℕ))) :
    ∃ J : Finset ℕ+, J ⊆ E ∧ J.card ≤ S.card ∧
      ∀ i ∈ E, (x : ℕ) + (i : ℕ) ∣ ∏ j ∈ J, Nat.dist (i : ℕ) (j : ℕ) := by
  classical
  obtain ⟨j, hj, hmax⟩ := exists_max_valuation_anchors E S x hE
  refine ⟨Finset.univ.image j, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hb
    exact hj p
  · simpa only [Finset.card_univ, Fintype.card_coe] using
      (Finset.card_image_le (s := Finset.univ) (f := j))
  · intro i hi
    exact sum_dvd_prod_dist_of_valuation_le S x i j (hsupport i hi)
      (fun p => hmax p i hi)

/-- The maximum-anchor bound with any positive upper bound `D` for the distances
between shifts. The strict cardinality assumption leaves an unchosen vertex. -/
theorem exists_sum_le_pow_of_dist_le (E : Finset ℕ+) (S : Finset ℕ) (x : ℕ+)
    (hcard : S.card < E.card)
    (hsupport : ∀ b ∈ E, PrimeSupported S ((x : ℕ) + (b : ℕ)))
    (D : ℕ) (hD : 0 < D)
    (hdiam : ∀ a ∈ E, ∀ b ∈ E, Nat.dist (a : ℕ) (b : ℕ) ≤ D) :
    ∃ i ∈ E, (x : ℕ) + (i : ℕ) ≤ D ^ S.card := by
  classical
  have hE : E.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  obtain ⟨J, hJE, hJcard, hdiv⟩ := exists_star_anchors E S x hE hsupport
  obtain ⟨i, hi, hiJ⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hJcard hcard)
  have hprod : 0 < ∏ j ∈ J, Nat.dist (i : ℕ) (j : ℕ) := by
    apply Finset.prod_pos
    intro j hj
    apply Nat.dist_pos_of_ne
    intro hij
    exact hiJ (PNat.coe_injective hij ▸ hj)
  refine ⟨i, hi, ?_⟩
  calc
    (x : ℕ) + (i : ℕ) ≤ ∏ j ∈ J, Nat.dist (i : ℕ) (j : ℕ) :=
      Nat.le_of_dvd hprod (hdiv i hi)
    _ ≤ D ^ J.card := Finset.prod_le_pow_card J _ D (fun j hj => hdiam i hi j (hJE hj))
    _ ≤ D ^ S.card := Nat.pow_le_pow_right hD hJcard

/-- The diameter form of maximum-valuation height compression. No primality
hypothesis on the members of `S` is required: only support of the star sums. -/
theorem exists_sum_le_diameter_pow (E : Finset ℕ+) (S : Finset ℕ) (x : ℕ+)
    (hE : E.Nonempty) (hcard : S.card < E.card)
    (hsupport : ∀ b ∈ E, PrimeSupported S ((x : ℕ) + (b : ℕ))) :
    ∃ i ∈ E, (x : ℕ) + (i : ℕ) ≤
      ((E.max' hE : ℕ) - (E.min' hE : ℕ)) ^ S.card := by
  have hSpos : 0 < S.card := by
    obtain ⟨b, hb⟩ := hE
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd
      (by have := x.pos; have := b.pos; omega : (x : ℕ) + (b : ℕ) ≠ 1)
    exact Finset.card_pos.mpr ⟨p, hsupport b hb p hp hpd⟩
  have hElarge : 1 < E.card := by omega
  have hlt : (E.min' hE : ℕ) < (E.max' hE : ℕ) :=
    (PNat.coe_lt_coe _ _).mpr (E.min'_lt_max'_of_card hElarge)
  apply exists_sum_le_pow_of_dist_le E S x hcard hsupport _ (Nat.sub_pos_of_lt hlt)
  intro a ha b hb
  have haL : (E.min' hE : ℕ) ≤ (a : ℕ) := (PNat.coe_le_coe _ _).mpr (E.min'_le a ha)
  have hbL : (E.min' hE : ℕ) ≤ (b : ℕ) := (PNat.coe_le_coe _ _).mpr (E.min'_le b hb)
  have haU : (a : ℕ) ≤ (E.max' hE : ℕ) := (PNat.coe_le_coe _ _).mpr (E.le_max' a ha)
  have hbU : (b : ℕ) ≤ (E.max' hE : ℕ) := (PNat.coe_le_coe _ _).mpr (E.le_max' b hb)
  unfold Nat.dist
  omega

/-- In a supported clique, at most `S.card` vertices have `S.card`-th power at
most a specified vertex `N > 1`, provided `2 ≤ S.card`. The vertex `N` need not
be the maximum of the clique. -/
theorem card_filter_pow_le (A : Finset ℕ+) (S : Finset ℕ)
    (hsupport : SumSupported A S) (hs : 2 ≤ S.card)
    (N : ℕ+) (hN : N ∈ A) (hN1 : 1 < (N : ℕ)) :
    (A.filter (fun a : ℕ+ => (a : ℕ) ^ S.card ≤ (N : ℕ))).card ≤ S.card := by
  classical
  let E := A.filter (fun a : ℕ+ => (a : ℕ) ^ S.card ≤ (N : ℕ))
  have hNE : N ∉ E := by
    intro h
    have hpow := (Finset.mem_filter.mp h).2
    have hlt : (N : ℕ) < (N : ℕ) ^ S.card := by
      calc
        (N : ℕ) = (N : ℕ) ^ 1 := (pow_one _).symm
        _ < (N : ℕ) ^ S.card := Nat.pow_lt_pow_right hN1 (by omega)
    omega
  change E.card ≤ S.card
  by_contra h
  have hcard : S.card < E.card := by omega
  have hE : E.Nonempty := Finset.card_pos.mp (by omega)
  have hsupp : ∀ b ∈ E, PrimeSupported S ((N : ℕ) + (b : ℕ)) := by
    intro b hb
    apply hsupport N hN b (Finset.mem_filter.mp hb).1
    intro hNb
    exact hNE (hNb ▸ hb)
  obtain ⟨M, hM, hmax⟩ := E.exists_max_image (fun a => (a : ℕ)) hE
  have hdiam : ∀ a ∈ E, ∀ b ∈ E, Nat.dist (a : ℕ) (b : ℕ) ≤ (M : ℕ) := by
    intro a ha b hb
    have haM := hmax a ha
    have hbM := hmax b hb
    unfold Nat.dist
    omega
  obtain ⟨i, _, hi⟩ := exists_sum_le_pow_of_dist_le E S N hcard hsupp (M : ℕ) M.pos hdiam
  have hMN : (M : ℕ) ^ S.card ≤ (N : ℕ) := (Finset.mem_filter.mp hM).2
  have hipos := i.pos
  omega

/-- Exact conversion between the logarithmic height cutoff and its natural-power form. -/
theorem mul_log_le_log_iff_pow_le (a N : ℕ+) (s : ℕ) :
    (s : ℝ) * Real.log (a : ℝ) ≤ Real.log (N : ℝ) ↔ (a : ℕ) ^ s ≤ (N : ℕ) := by
  rw [← Real.log_pow]
  have ha : 0 < (a : ℝ) ^ s := pow_pos (by exact_mod_cast a.pos) s
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.pos
  rw [Real.log_le_log_iff ha hN]
  norm_cast

/-- The logarithmic height filter used in the global Erdős 126 argument. -/
theorem card_filter_log_le (A : Finset ℕ+) (S : Finset ℕ)
    (hsupport : SumSupported A S) (hs : 2 ≤ S.card)
    (N : ℕ+) (hN : N ∈ A) (hN1 : 1 < (N : ℕ)) :
    (A.filter (fun a : ℕ+ => (S.card : ℝ) * Real.log (a : ℝ) ≤ Real.log (N : ℝ))).card ≤
      S.card := by
  classical
  have hfilter :
      A.filter (fun a : ℕ+ => (S.card : ℝ) * Real.log (a : ℝ) ≤ Real.log (N : ℝ)) =
        A.filter (fun a : ℕ+ => (a : ℕ) ^ S.card ≤ (N : ℕ)) :=
    Finset.filter_congr (fun a _ => mul_log_le_log_iff_pow_le a N S.card)
  rw [hfilter]
  exact card_filter_pow_le A S hsupport hs N hN hN1

end Erdos126Arithmetic
