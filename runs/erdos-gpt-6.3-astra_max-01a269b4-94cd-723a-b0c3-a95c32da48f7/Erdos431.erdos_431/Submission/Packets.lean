import Submission.Centered

/-!
# A sieve for differences avoiding a packet of primes

Truncate inclusion-exclusion after an even number of terms and damp each
collision test by `t`. In the basis of centered products, all coefficients
of the resulting majorant have a common upper bound, controlled by two
Euler products. Thus only a bound for the *sum* of the quadratic forms up
to the given order is needed.
-/

namespace Erdos431
open Finset
noncomputable section

def smallSets (P : Finset ℕ) (k : ℕ) := P.powerset.filter (fun D ↦ #D ≤ k)

@[simp] theorem mem_smallSets {P D : Finset ℕ} {k : ℕ} :
    D ∈ smallSets P k ↔ D ⊆ P ∧ #D ≤ k := by simp [smallSets]

def truncProd (P : Finset ℕ) (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ D ∈ smallSets P k, ∏ p ∈ D, -f p

private theorem truncProd_step {P : Finset ℕ} {a : ℕ} (ha : a ∉ P)
    (k : ℕ) (f : ℕ → ℝ) :
    truncProd (insert a P) (k + 1) f = truncProd P (k + 1) f - f a * truncProd P k f := by
  have hup : smallSets (insert a P) (k+1) =
      smallSets P (k+1) ∪ (smallSets P k).image (insert a) := by
    ext s
    simp only [smallSets, mem_filter, powerset_insert, mem_union, mem_image]
    constructor
    · rintro ⟨hs | ⟨t, ht, rfl⟩, hk⟩
      · exact .inl ⟨hs, hk⟩
      have hat : a ∉ t := fun h ↦ ha (mem_powerset.mp ht h)
      rw [card_insert_of_notMem hat] at hk
      exact .inr ⟨t, ⟨ht, by omega⟩, rfl⟩
    · rintro (⟨hs, hk⟩ | ⟨t, ⟨ht, hk⟩, rfl⟩)
      · exact ⟨.inl hs, hk⟩
      exact ⟨.inr ⟨_, ht, rfl⟩, (card_insert_le _ _).trans (by omega)⟩
  have hdis : Disjoint (smallSets P (k+1)) ((smallSets P k).image (insert a)) := by
    apply disjoint_left.mpr
    intro t ht hm
    obtain ⟨s, _, rfl⟩ := mem_image.mp hm
    exact ha ((mem_smallSets.mp ht).1 (mem_insert_self _ _))
  have hnot {s : Finset ℕ} (h : s ∈ smallSets P k) : a ∉ s :=
    fun hs ↦ ha ((mem_smallSets.mp h).1 hs)
  unfold truncProd
  rw [hup, sum_union hdis, sum_image, sub_eq_add_neg, ← neg_mul, mul_sum]
  · refine congrArg (_ + ·) (sum_congr rfl fun s hs ↦ ?_)
    rw [prod_insert (hnot hs)]
  · intro s hs t ht he
    simpa only [erase_insert (hnot hs), erase_insert (hnot ht)] using
      congrArg (fun x : Finset ℕ ↦ x.erase a) he

/-- Both Bonferroni inequalities for a damped product. -/
theorem bonferroni (P : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) (k : ℕ) :
    (Even k → ∏ p ∈ P, (1 - f p) ≤ truncProd P k f) ∧
    (¬Even k → truncProd P k f ≤ ∏ p ∈ P, (1 - f p)) := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    have h : smallSets ∅ k = {∅} := by ext; simp; rintro rfl; simp
    simp [truncProd, h]
  | @insert a P ha ih =>
    have hfp (p : ℕ) (hp : p ∈ P) := hf p (mem_insert_of_mem hp)
    have ha0 := (hf a (mem_insert_self _ _)).1
    cases k with
    | zero =>
      have h : smallSets (insert a P) 0 = {∅} := by ext; simp; rintro rfl; simp
      refine ⟨fun _ ↦ ?_, fun h ↦ (h ⟨0, rfl⟩).elim⟩
      rw [truncProd, h, sum_singleton, prod_empty]
      exact prod_le_one (fun p hp ↦ sub_nonneg.mpr (hf p hp).2)
        (fun p hp ↦ sub_le_self _ (hf p hp).1)
    | succ k =>
      rw [truncProd_step ha, prod_insert ha, sub_mul, one_mul, Nat.even_add_one]
      constructor
      · intro hk
        exact sub_le_sub ((ih hfp (k+1)).1 (Nat.even_add_one.mpr hk))
          (mul_le_mul_of_nonneg_left ((ih hfp k).2 hk) ha0)
      · intro hk
        exact sub_le_sub ((ih hfp (k+1)).2 (mt Nat.even_add_one.mp hk))
          (mul_le_mul_of_nonneg_left ((ih hfp k).1 (not_not.mp hk)) ha0)

variable {U P D : Finset ℕ} {k : ℕ} {t : ℝ}

/-- The coefficient of a centered product after truncation. -/
def packetCoeff (U P : Finset ℕ) (k : ℕ) (t : ℝ) (D : Finset ℕ) : ℝ :=
  (-t)^#D * truncProd (P \ D) (k - #D) (fun p ↦ t * invOcc U p)

private theorem packet_expand (U P : Finset ℕ) (k : ℕ) (t : ℝ) (u v : ℕ) :
    truncProd P k (fun p ↦ t * hit u v p) =
    ∑ D ∈ smallSets P k, (∏ p ∈ D, centered U u v p) * packetCoeff U P k t D := by
  let w (p : ℕ) := t * invOcc U p
  let g (J D : Finset ℕ) :=
    (∏ p ∈ D, -t * centered U u v p) * ∏ p ∈ J \ D, -w p
  have h (p : ℕ) : -(t * hit u v p) = -t * centered U u v p + -w p := by
    unfold w centered; ring
  calc
    _ = ∑ J ∈ smallSets P k, ∑ D ∈ J.powerset, g J D := by
      unfold truncProd g
      simp only [h, prod_add]
    _ = ∑ D ∈ smallSets P k, ∑ J ∈ (smallSets P k).filter (D ⊆ ·), g J D := by
      refine sum_comm' fun J D ↦ ?_
      simp only [mem_smallSets, mem_powerset, mem_filter]
      exact ⟨fun h ↦ ⟨h, (h.2.trans h.1.1), (card_le_card h.2).trans h.1.2⟩,
        fun h ↦ h.1⟩
    _ = _ := by
      refine sum_congr rfl fun D hD ↦ ?_
      obtain ⟨hd, hk⟩ := mem_smallSets.mp hD
      unfold packetCoeff truncProd
      rw [mul_sum, mul_sum]
      refine sum_bij' (fun J _ ↦ J \ D) (fun K _ ↦ D ∪ K) ?_ ?_ ?_ ?_ ?_
      · intro J hJ
        obtain ⟨hJ, h⟩ := mem_filter.mp hJ
        obtain ⟨hs, hc⟩ := mem_smallSets.mp hJ
        exact mem_smallSets.mpr ⟨sdiff_subset_sdiff hs (Subset.refl D), by
          rw [card_sdiff_of_subset h]; omega⟩
      · intro K hK
        obtain ⟨hs, hc⟩ := mem_smallSets.mp hK
        have hdis := disjoint_sdiff (s := D) (t := P) |>.mono_right hs
        exact mem_filter.mpr ⟨mem_smallSets.mpr ⟨union_subset hd (hs.trans sdiff_subset), by
          rw [card_union_of_disjoint hdis]; omega⟩, subset_union_left⟩
      · exact fun J hJ ↦ union_sdiff_of_subset (mem_filter.mp hJ).2
      · exact fun K hK ↦ union_sdiff_cancel_left
          (disjoint_sdiff.mono_right (mem_smallSets.mp hK).1)
      · intro J _
        dsimp [g, w]
        rw [prod_mul_distrib, prod_const]
        ring

/-- A bound uniform in the subset, including near the truncation order. -/
def packetCost (U P : Finset ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  (∏ p ∈ P, (1 - t * invOcc U p)) + t^k * ∏ p ∈ P, (1 + invOcc U p)

private theorem packetCoeff_le (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : ∀ p ∈ P, t ≤ 1 - t * invOcc U p) (hd : D ⊆ P) (_hk : #D ≤ k) :
    packetCoeff U P k t D ≤ packetCost U P k t := by
  let E := P \ D
  let a (J : Finset ℕ) : ℝ := (-t)^#D * ∏ p ∈ J, -(t * invOcc U p)
  have he : Disjoint D E := disjoint_sdiff
  have hep : E ⊆ P := sdiff_subset
  have hfull : ∑ J ∈ E.powerset, a J ≤ ∏ p ∈ P, (1 - t * invOcc U p) := by
    unfold a
    rw [← mul_sum, ← prod_one_add]
    conv_rhs => rw [← union_sdiff_of_subset hd, prod_union he]
    simp only [← sub_eq_add_neg]
    refine mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun p hp ↦ ht.trans (hs _ (hep hp)))
    calc
      _ ≤ t^#D := by simpa only [abs_pow, abs_neg, abs_of_nonneg ht] using le_abs_self ((-t)^#D)
      _ = ∏ _p ∈ D, t := (prod_const t).symm
      _ ≤ _ := prod_le_prod (fun _ _ ↦ ht) fun p hp ↦ hs _ (hd hp)
  have hab (J : Finset ℕ) (h : k - #D < #J) :
      -a J ≤ t^k * ∏ p ∈ J, invOcc U p := by
    unfold a
    rw [prod_neg, prod_mul_distrib, prod_const]
    have hp : 0 ≤ ∏ p ∈ J, invOcc U p := prod_nonneg fun _ _ ↦ by unfold invOcc; positivity
    calc
      _ ≤ |(-t)^#D * ((-1)^#J * (t^#J * ∏ p ∈ J, invOcc U p))| := neg_le_abs _
      _ = t^(#D + #J) * ∏ p ∈ J, invOcc U p := by
        rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg ht, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (pow_nonneg ht _), pow_add,
          mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht' (by omega)) hp
  have htail : ∑ J ∈ E.powerset \ smallSets E (k - #D), -a J ≤
      t^k * ∏ p ∈ P, (1 + invOcc U p) := by
    rw [prod_one_add, mul_sum]
    calc
      _ ≤ ∑ J ∈ E.powerset \ smallSets E (k - #D), t^k * ∏ p ∈ J, invOcc U p := by
        refine sum_le_sum fun J hJ ↦ hab J ?_
        exact lt_of_not_ge fun hj ↦ (mem_sdiff.mp hJ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hJ).1, hj⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (powerset_mono.mpr hep))
        fun _ _ _ ↦ mul_nonneg (pow_nonneg ht _)
          (prod_nonneg fun _ _ ↦ by unfold invOcc; positivity)
  have hsub : smallSets E (k - #D) ⊆ E.powerset := filter_subset _ _
  have ha : packetCoeff U P k t D = ∑ J ∈ smallSets E (k - #D), a J := by
    unfold a packetCoeff truncProd E; rw [mul_sum]
  rw [ha, packetCost]
  rw [sum_neg_distrib, sum_sdiff_eq_sub hsub] at htail
  linarith only [htail, hfull]

/-- A version retaining weights. Here `k` is even and the set of moduli for
which a given pair agrees is penalized by a factor `1 - t` per agreement. -/
theorem packet_upper (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : ∀ p ∈ P, t ≤ 1 - t * invOcc U p) (hk : Even k)
    (f : ℕ → ℝ) (hf : ∀ u ∈ U, 0 ≤ f u) :
    ∑ u ∈ U, ∑ v ∈ U, f u * f v * ∏ p ∈ P, (1 - t * hit u v p) ≤
      (∑ D ∈ smallSets P k, corr U f D) * packetCost U P k t := by
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ U, f u * f v * truncProd P k (fun p ↦ t * hit u v p) := by
      refine sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left ((bonferroni _ _ ?_ k).1 hk) (mul_nonneg (hf u hu) (hf v hv))
      intro p _
      unfold hit
      split <;> simp [ht, ht']
    _ = ∑ D ∈ smallSets P k, corr U f D * packetCoeff U P k t D := by
      simp only [packet_expand U P k t, mul_sum, corr, sum_mul, mul_assoc]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      conv_rhs => rw [sum_comm]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun D hD ↦ mul_le_mul_of_nonneg_left ?_ (corr_nonneg _ _ _)
      exact packetCoeff_le ht ht' hs (mem_smallSets.mp hD).1 (mem_smallSets.mp hD).2

/-- The number of ordered pairs whose entries differ modulo every modulus
of `P` can be bounded by testing centered products only up to order `k`. -/
theorem packet_avoiding (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : ∀ p ∈ P, t ≤ 1 - t * invOcc U p) (hk : Even k) :
    (#{uv ∈ U ×ˢ U | ∀ p ∈ P, (uv.1 : ZMod p) ≠ uv.2} : ℝ) ≤
      (∑ D ∈ smallSets P k, corr U (fun _ ↦ 1) D) * packetCost U P k t := by
  refine le_trans ?_ (packet_upper ht ht' hs hk (fun _ ↦ 1) fun _ _ ↦ zero_le_one)
  rw [← sum_boole, sum_product]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  split_ifs with h
  · have hh (p : ℕ) (hp : p ∈ P) : 1 - t * hit u v p = 1 := by
      unfold hit
      rw [if_neg (h p hp), mul_zero, sub_zero]
    rw [prod_eq_one hh, one_mul, one_mul]
  · refine mul_nonneg (by norm_num) (prod_nonneg fun p _ ↦ ?_)
    unfold hit
    split <;> simp [ht']

end
end Erdos431
