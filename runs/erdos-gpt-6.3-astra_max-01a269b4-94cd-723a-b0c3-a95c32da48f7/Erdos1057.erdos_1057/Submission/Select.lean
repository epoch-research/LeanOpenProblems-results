import Submission.Weights

/-!
# Selecting a tuple avoiding divisors

We count tuples in the full Cartesian product, then discard those giving a
forbidden divisor and those with a repeated entry.
-/

namespace Erdos1057
open Finset
open Fintype (piFinset mem_piFinset card_piFinset piFinset_nonempty)

private def divTuples {s : ℕ} (U : Fin s → Finset ℕ) (d : ℕ → ℕ) (f : ℕ) :
    Finset (Fin s → ℕ) :=
  {q ∈ piFinset U | f ∣ ∏ i, d (q i)}

/-- Split the divisor between the first factor and the remaining product.
A tuple can occur in several parts, so we only claim an upper bound. -/
private lemma card_divTuples_succ {s f : ℕ} (U : Fin (s+1) → Finset ℕ) (d : ℕ → ℕ)
    (hf : 0 < f) :
    #(divTuples U d f) ≤ ∑ t ∈ f.divisorsAntidiagonal,
      #{x ∈ U 0 | t.1 ∣ d x} * #(divTuples (Fin.tail U) d t.2) := by
  let e := (Fin.consEquiv fun _ : Fin (s+1) => ℕ).symm.toEmbedding
  let part := fun t : ℕ × ℕ =>
    {x ∈ U 0 | t.1 ∣ d x} ×ˢ divTuples (Fin.tail U) d t.2
  have hcover : (divTuples U d f).map e ⊆ f.divisorsAntidiagonal.biUnion part := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hz
    obtain ⟨hq, hdiv⟩ := mem_filter.mp hq
    obtain ⟨hq₀, hqt⟩ := Fin.mem_piFinset_iff_zero_tail.mp hq
    rw [Fin.prod_univ_succ] at hdiv
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdiv
    exact mem_biUnion.mpr ⟨(a, b), Nat.mem_divisorsAntidiagonal.mpr ⟨hab, hf.ne'⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hq₀, ha⟩, mem_filter.mpr ⟨hqt, hb⟩⟩⟩
  simpa only [card_map, part, card_product] using
    (card_le_card hcover).trans card_biUnion_le

/-- The same estimate handles both ranges of divisors: each coordinate costs
one factor of `B`, and the parameters `C` add under convolution. -/
private lemma card_divTuples {s C B f : ℕ} (U : Fin s → Finset ℕ) (d : ℕ → ℕ)
    (hf : 0 < f)
    (h : ∀ i, ∀ g : ℕ, g ∣ f →
      (#{x ∈ U i | g ∣ d x} : ℝ) ≤ (U i).card * (B : ℝ) * divWeight C g) :
    (#(divTuples U d f) : ℝ) ≤ (piFinset U).card * (B : ℝ)^s * divWeight (C*s) f := by
  induction s generalizing f with
  | zero =>
    by_cases h1 : f = 1
    · simp [divTuples, h1]
    · simpa [divTuples, Nat.dvd_one, h1] using divWeight_nonneg 0 f
  | succ s ih =>
    have hc : #(piFinset U) = #(U 0) * #(piFinset (Fin.tail U)) := by
      rw [card_piFinset, Fin.prod_univ_succ, card_piFinset]
      rfl
    calc
      _ ≤ ∑ t ∈ f.divisorsAntidiagonal, (#{x ∈ U 0 | t.1 ∣ d x} : ℝ) *
          #(divTuples (Fin.tail U) d t.2) := by
        exact_mod_cast card_divTuples_succ U d hf
      _ ≤ (piFinset U).card * (B : ℝ)^(s+1) *
          ∑ t ∈ f.divisorsAntidiagonal, divWeight C t.1 * divWeight (C*s) t.2 := by
        rw [mul_sum, hc, Nat.cast_mul, pow_succ]
        refine sum_le_sum fun t ht => ?_
        have he := (Nat.mem_divisorsAntidiagonal.mp ht).1
        have ha : t.1 ∣ f := ⟨t.2, he.symm⟩
        have hb : t.2 ∣ f := ⟨t.1, he.symm.trans (mul_comm ..)⟩
        have ht' := ih (Fin.tail U) (Nat.pos_of_dvd_of_pos hb hf)
          (fun i g hg => h i.succ g (hg.trans hb))
        exact (mul_le_mul (h 0 _ ha) ht' (by positivity)
          (mul_nonneg (by positivity) (divWeight_nonneg ..))).trans_eq (by ring)
      _ ≤ _ := by
        rw [show C * (s+1) = C + C*s by ring]
        exact mul_le_mul_of_nonneg_left (divWeight_conv ..) (by positivity)

private lemma card_biUnion_weight {α β : Type*} [DecidableEq β] {S : Finset α}
    {T : α → Finset β} {K : ℝ} {w : α → ℝ}
    (h : ∀ a ∈ S, (#(T a) : ℝ) ≤ K * w a) :
    (#(S.biUnion T) : ℝ) ≤ K * ∑ a ∈ S, w a := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast card_biUnion_le

/-- On tuples with a collision at `i ≠ j`, replacing entry `i` with an arbitrary
member of `U i` is reversible: the original value is still at `j`. -/
private lemma card_colliding_pair {s : ℕ} (U : Fin s → Finset ℕ) (i j : Fin s) :
    #{q ∈ piFinset U | i ≠ j ∧ q i = q j} * #(U i) ≤ #(piFinset U) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun t => Function.update t.1 i t.2) ?_ ?_
  · intro t ht
    obtain ⟨hq, hx⟩ := mem_product.mp ht
    refine mem_piFinset.mpr fun k => ?_
    by_cases hk : k = i
    · simpa [hk] using hx
    · simpa only [Function.update_of_ne hk] using mem_piFinset.mp (mem_filter.mp hq).1 k
  · refine Set.LeftInvOn.injOn (f₁' := fun q => (Function.update q i (q j), q i)) ?_
    intro t ht
    obtain ⟨hne, heq⟩ := (mem_filter.mp (mem_product.mp ht).1).2
    simp only [Function.update_of_ne hne.symm, Function.update_idem, ← heq,
      Function.update_eq_self, Function.update_self]

private lemma card_noninj {s : ℕ} (U : Fin s → Finset ℕ)
    (hsize : ∀ i, 4*s^2+1 ≤ (U i).card) :
    4 * #{q ∈ piFinset U | ¬ Function.Injective q} ≤ #(piFinset U) := by
  let H := fun p : Fin s × Fin s =>
    {q ∈ piFinset U | p.1 ≠ p.2 ∧ q p.1 = q p.2}
  have hcover : {q ∈ piFinset U | ¬ Function.Injective q} ⊆ univ.biUnion H := by
    intro q hq
    obtain ⟨hq, hbad⟩ := mem_filter.mp hq
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hbad
    exact mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨hq, hne, he⟩⟩
  have hpair (p : Fin s × Fin s) : #(H p) ≤ #(piFinset U) / (4*s^2+1) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    exact (Nat.mul_le_mul_left _ (hsize p.1)).trans (card_colliding_pair U p.1 p.2)
  have h := (card_le_card hcover).trans
    (card_biUnion_le_card_mul univ H _ fun p _ => hpair p)
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at h
  refine (Nat.mul_le_mul_left 4 h).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.mul_div_le ..)

/-- Choose distinct entries from the prescribed sets while avoiding every
forbidden divisor in both ranges. -/
theorem select_tuple {s C B W : ℕ} (U : Fin s → Finset ℕ) (d : ℕ → ℕ)
    (hsize : ∀ i, 4*s^2+1 ≤ (U i).card)
    (hsmall : ∀ i, ∀ f : ℕ, 0 < f → f ≤ W →
      (#{q ∈ U i | f ∣ d q} : ℝ) ≤ (U i).card * divWeight C f)
    (hlarge : ∀ i, ∀ f : ℕ, 0 < f →
      (#{q ∈ U i | f ∣ d q} : ℝ) ≤ (U i).card * B * divWeight 1 f)
    (F G : Finset ℕ) (hF : ∀ f ∈ F, 0 < f ∧ f ≤ W) (hG : ∀ g ∈ G, 0 < g)
    (hsum : (∑ f ∈ F, divWeight (C*s) f) + (B : ℝ)^s * (∑ g ∈ G, divWeight s g) ≤ 1/2) :
    ∃ q : Fin s → ℕ, (∀ i, q i ∈ U i) ∧ Function.Injective q ∧
      ∀ f ∈ F ∪ G, ¬ f ∣ (∏ i, d (q i)) := by
  have h₁ : (#(F.biUnion (divTuples U d)) : ℝ) ≤
      (piFinset U).card * ∑ f ∈ F, divWeight (C*s) f := by
    apply card_biUnion_weight
    intro f hf
    obtain ⟨hp, hl⟩ := hF f hf
    have h := card_divTuples (C := C) (B := 1) U d hp fun i g hg => by
      rw [Nat.cast_one, mul_one]
      exact hsmall i g (Nat.pos_of_dvd_of_pos hg hp) ((Nat.le_of_dvd hp hg).trans hl)
    simpa only [Nat.cast_one, one_pow, mul_one] using h
  have h₂ : (#(G.biUnion (divTuples U d)) : ℝ) ≤
      (piFinset U).card * (B : ℝ)^s * ∑ g ∈ G, divWeight s g := by
    apply card_biUnion_weight
    intro g hg
    have hp := hG g hg
    simpa only [one_mul] using card_divTuples (C := 1) (B := B) U d hp
      (fun i k hk => hlarge i k (Nat.pos_of_dvd_of_pos hk hp))
  have hd : 2 * #((F ∪ G).biUnion (divTuples U d)) ≤ #(piFinset U) := by
    rw [union_biUnion]
    refine (Nat.mul_le_mul_left 2 (card_union_le ..)).trans ?_
    have h := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg #(piFinset U))
    rw [mul_add, ← mul_assoc, mul_one_div] at h
    have h' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ((add_le_add h₁ h₂).trans h)
    rw [mul_comm] at h'
    exact_mod_cast h'
  have hc := card_noninj U hsize
  have hp : 0 < #(piFinset U) := card_pos.mpr <| piFinset_nonempty.mpr fun i =>
    card_pos.mp (lt_of_lt_of_le (by positivity) (hsize i))
  have hlt : #((F ∪ G).biUnion (divTuples U d) ∪
      {q ∈ piFinset U | ¬ Function.Injective q}) < #(piFinset U) :=
    lt_of_le_of_lt (card_union_le ..) (by omega)
  obtain ⟨q, hq, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨q, mem_piFinset.mp hq, ?_, ?_⟩
  · by_contra hn
    exact hgood (mem_union_right _ (mem_filter.mpr ⟨hq, hn⟩))
  · intro f hf hdiv
    exact hgood (mem_union_left _ (mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨hq, hdiv⟩⟩))

end Erdos1057
