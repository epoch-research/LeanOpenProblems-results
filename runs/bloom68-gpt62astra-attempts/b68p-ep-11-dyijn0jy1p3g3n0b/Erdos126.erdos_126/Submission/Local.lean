import Submission.Valuations

/-!
# A local budget for the prime valuations

At each positive level, count matching and flipped codes on all ordered pairs.
Removing the diagonal can increase the excess of flipped matches by at most `B.card`.
-/

namespace Erdos126

/-- Partition the pairs with matching codes according to the common code. -/
private theorem card_matches {α β : Type*} [DecidableEq β] (B : Finset α) (S : Finset β)
    (f g : α → β) (hf : ∀ a ∈ B, f a ∈ S) :
    ((B ×ˢ B).filter fun z ↦ f z.1 = g z.2).card =
      ∑ c ∈ S, (B.filter fun a ↦ f a = c).card * (B.filter fun b ↦ g b = c).card := by
  have hmap : Set.MapsTo (fun z : α × α ↦ f z.1) ((B ×ˢ B).filter fun z ↦ f z.1 = g z.2) S :=
    fun z hz ↦ hf z.1 (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.card_product]
  apply congrArg Finset.card
  ext z
  simp only [Finset.mem_filter, Finset.mem_product]
  grind

/-- An injective relabeling of one code cannot increase the total number of matches. -/
private theorem card_twisted_le {α β : Type*} [DecidableEq β] (B : Finset α)
    (f : α → β) (g : β → β) (hg : Function.Injective g) :
    ((B ×ˢ B).filter fun z ↦ f z.1 = g (f z.2)).card ≤
      ((B ×ˢ B).filter fun z ↦ f z.1 = f z.2).card := by
  let f' (a : α) := g (f a)
  let S := B.image f ∪ B.image f'
  have hf (a) (ha : a ∈ B) : f a ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem f ha)
  have hf' (a) (ha : a ∈ B) : f' a ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem f' ha)
  have hsum : 2 * ((B ×ˢ B).filter fun z ↦ f z.1 = f' z.2).card ≤
      ((B ×ˢ B).filter fun z ↦ f z.1 = f z.2).card +
        ((B ×ˢ B).filter fun z ↦ f' z.1 = f' z.2).card := by
    rw [card_matches B S f f' hf, card_matches B S f f hf, card_matches B S f' f' hf',
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    simpa only [sq, mul_assoc] using
      two_mul_le_add_sq (B.filter fun a ↦ f a = c).card (B.filter fun a ↦ f' a = c).card
  have heq : ((B ×ˢ B).filter fun z ↦ f' z.1 = f' z.2) =
      ((B ×ˢ B).filter fun z ↦ f z.1 = f z.2) := Finset.filter_congr fun _ _ ↦ hg.eq_iff
  rw [heq] at hsum
  change ((B ×ˢ B).filter fun z ↦ f z.1 = f' z.2).card ≤ _
  omega

private theorem level_budget (B : Finset ℕ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hB : ∀ a ∈ B, 0 < a) :
    (B.offDiag.filter fun z ↦ k ≤ E p z.1 z.2).card ≤
      (B.offDiag.filter fun z ↦ k ≤ D p z.1 z.2).card + B.card := by
  classical
  let c := code p k
  have hinv : Function.LeftInverse (@flip p k) (@flip p k) := by intro x; simp [flip]
  calc
    _ ≤ ((B ×ˢ B).filter fun z ↦ c z.1 = flip (c z.2)).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hz, hE⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
        (le_E_iff hp hk (hB _ ha) (hB _ hb)).mp hE⟩
    _ ≤ ((B ×ˢ B).filter fun z ↦ c z.1 = c z.2).card := card_twisted_le B c _ hinv.injective
    _ ≤ ((B.offDiag.filter fun z ↦ k ≤ D p z.1 z.2) ∪ B.diag).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hz, heq⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz
      by_cases h : z.1 = z.2
      · exact Finset.mem_union_right _ (Finset.mem_diag.mpr ⟨ha, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, h⟩,
          (le_D_iff hp hk (hB _ ha) (hB _ hb) h).mpr heq⟩)
    _ ≤ _ := by simpa only [Finset.diag_card] using Finset.card_union_le _ B.diag

/-- Counting the first `m` positive levels of each value gives its truncation at `m`. -/
private theorem sum_levels {α : Type*} (s : Finset α) (m : ℕ) (v : α → ℕ) :
    (∑ i ∈ Finset.range m, (s.filter fun z ↦ i + 1 ≤ v z).card) =
      ∑ z ∈ s, min m (v z) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.card_filter]
  have h : (Finset.range m).filter (fun i ↦ i + 1 ≤ v z) = Finset.range (min m (v z)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, Nat.succ_le_iff]
  rw [h, Finset.card_range]

theorem local_budget (B : Finset ℕ) {p K : ℕ} (hp : p.Prime) (hK : 0 < K)
    (hB : ∀ a ∈ B, 0 < a) (hh : ∀ z ∈ B.offDiag, ht z.1 z.2 ≤ K) :
    (∑ z ∈ B.offDiag, ((E p z.1 z.2 : ℝ) - (D p z.1 z.2 : ℝ)) * Real.log p) ≤
      (B.card : ℝ) * Real.log K := by
  let e (z : ℕ × ℕ) := E p z.1 z.2
  let d (z : ℕ × ℕ) := D p z.1 z.2
  let m := B.offDiag.sup e
  have hnat : (∑ z ∈ B.offDiag, e z) ≤ (∑ z ∈ B.offDiag, d z) + m * B.card := calc
    _ = ∑ z ∈ B.offDiag, min m (e z) := Finset.sum_congr rfl fun z hz ↦
      (min_eq_right (Finset.le_sup (f := e) hz)).symm
    _ = _ := (sum_levels B.offDiag m e).symm
    _ ≤ ∑ i ∈ Finset.range m, ((B.offDiag.filter fun z ↦ i + 1 ≤ d z).card + B.card) :=
      Finset.sum_le_sum fun i _ ↦ level_budget B hp (Nat.succ_pos i) hB
    _ = (∑ z ∈ B.offDiag, min m (d z)) + m * B.card := by
      rw [Finset.sum_add_distrib, sum_levels B.offDiag m d]
      simp
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun z _ ↦ min_le_right m (d z)) le_rfl
  have hpow : p ^ m ≤ K := by
    obtain hempty | hs := B.offDiag.eq_empty_or_nonempty
    · simpa [m, hempty] using Nat.succ_le_of_lt hK
    · obtain ⟨z, hz, hm⟩ := Finset.exists_mem_eq_sup B.offDiag hs e
      have ha : 0 < z.1 := hB _ (Finset.mem_offDiag.mp hz).1
      have hht : 0 < ht z.1 z.2 := Nat.div_pos
        ((Nat.gcd_le_left z.2 ha).trans (Nat.le_add_right _ _)) (Nat.gcd_pos_of_pos_left _ ha)
      simpa only [m, hm] using (Nat.ordProj_le p hht.ne').trans (hh z hz)
  have hmlog : (m : ℝ) * Real.log p ≤ Real.log K := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hpow)
  have hreal : (∑ z ∈ B.offDiag, (e z : ℝ)) ≤ (∑ z ∈ B.offDiag, (d z : ℝ)) +
      (m : ℝ) * (B.card : ℝ) := by exact_mod_cast hnat
  change (∑ z ∈ B.offDiag, ((e z : ℝ) - (d z : ℝ)) * Real.log p) ≤ _
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  calc
    _ ≤ ((m : ℝ) * B.card) * Real.log p := mul_le_mul_of_nonneg_right (by linarith only [hreal])
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    _ = (B.card : ℝ) * ((m : ℝ) * Real.log p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmlog (Nat.cast_nonneg _)

end Erdos126
