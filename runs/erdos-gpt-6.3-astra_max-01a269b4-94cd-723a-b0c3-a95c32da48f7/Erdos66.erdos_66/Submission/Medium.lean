import Submission.TrimBase
import Submission.Thin

/-! # Weighted branching for candidates before the extra hashes -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {q : Params} {a b i t : ℕ} {T : Finset ℤ}

/-- The right low coordinate supplies any left input below the common window.
The other inputs are already in the common prefix. -/
private lemma prefix_digit {x y : ℤ} (hl : B.low b x = B.low b y)
    (hp : B.Same (B.pred (B.common a b) i) x y) (τ : Table) (n : ℤ) :
    B.digit τ a i (n-x) = (n : ZMod (B.D i)) - B.shiftAt τ a i (n-y) - x := by
  have hs : B.Same (B.inputs a i) x y := by
    intro j hj
    rcases lt_or_ge j (B.lo b) with hj' | hj'
    · exact (B.low_eq b x y).mp hl j (mem_range.mpr hj')
    · have ha := B.inputs_sub a i hj
      exact hp j (mem_filter.mpr ⟨mem_Ico.mpr ⟨hj', (mem_Ico.mp ha).2⟩, (mem_filter.mp hj).2⟩)
  rw [digit, (hs.sub_right n).shiftAt τ, Int.cast_sub, sub_right_comm]

/-- A nonfresh shift is either disabled or taken from a previously seen node. -/
private lemma known_shift (σ : Table) {y : ℤ} (hi : i ∉ B.fresh b T y) :
    B.shiftAt σ b i y ∈ insert 0 (T.image (B.shiftAt σ b i)) := by
  by_cases hl : i ∈ B.live b
  · by_contra hn
    apply hi
    refine mem_filter.mpr ⟨hl, fun z hz he ↦ hn (mem_insert_of_mem ?_)⟩
    exact mem_image.mpr ⟨z, hz, by simp only [shiftAt, he]⟩
  · simp [shiftAt, hl]

private def mediumWeight (B : Book) (I : Finset ℕ) (t i : ℕ) : ℕ :=
  if i ∈ I then (B.des i).S.card else (t+1) * (2 * B.cap i)

/-- With the left translation fixed, a fresh digit only has the left test.
Otherwise each possible right shift gives one translated target for `reps`. -/
private lemma medium_choices (h : B.Window q a b) (hi : i ∈ B.common a b)
    (ht : T.card ≤ t) (σ : Table) (I : Finset ℕ) (v : ZMod (B.D i)) :
    ∃ S : Finset (ZMod (B.D i)), S.card ≤ B.mediumWeight I t i ∧
      ∀ y : ℤ, B.compatible b T σ y → B.common a b ∩ B.fresh b T y = I →
        v - y ∈ (B.des i).S → v - y ∈ S := by
  rw [mediumWeight]
  split_ifs with hI
  · exact ⟨(B.des i).S, le_rfl, fun _ _ _ hy ↦ hy⟩
  let U := insert 0 (T.image (B.shiftAt σ b i))
  refine ⟨U.biUnion (fun u ↦ reps (B.des i).S (v-u)), ?_, ?_⟩
  · have hU : U.card ≤ t+1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ht))
    refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hU)
    intro u _
    have hg := h.good i (h.common_sub hi)
    have h₂ : 1 + q.η ≤ 2 := by linarith only [q.hf']
    exact_mod_cast (hg.hi (v-u)).trans (mul_le_mul h₂ (h.cap2 i (h.common_sub hi))
      (zero_le_one.trans hg.one) (by norm_num))
  intro y hc hf hy
  have hnf : i ∉ B.fresh b T y := by
    rw [← hf] at hI
    exact fun hfy ↦ hI (mem_inter.mpr ⟨hi, hfy⟩)
  refine mem_biUnion.mpr ⟨_, known_shift σ hnf, ?_⟩
  rw [mem_reps, sub_sub_sub_cancel_left]
  exact ⟨hy, hc i (mem_sdiff.mpr ⟨Ico_subset_Ico_right h.upper hi, hnf⟩)⟩

/-- Translate the allowed left digits back to raw right residues. Choose a
candidate as the prefix representative so its low coordinate is also fixed. -/
private lemma medium_branch (h : B.Window q a b) (ht : T.card ≤ t)
    (τ σ : Table) (n r : ℤ) (l : ℕ) (I : Finset ℕ) :
    B.Branch (B.common a b) (fun y ↦ y ∈ B.candidates τ a b n r l ∧
      B.compatible b T σ y ∧ B.common a b ∩ B.fresh b T y = I) (B.mediumWeight I t) := by
  classical
  intro i hi z
  by_cases he : ∃ x ∈ B.candidates τ a b n r l, B.Same (B.pred (B.common a b) i) x z
  · obtain ⟨x, hx, hxz⟩ := he
    let v := (n : ZMod (B.D i)) - B.shiftAt τ a i (n-x)
    obtain ⟨S, hcard, hS⟩ := medium_choices h hi ht σ I v
    refine ⟨S.map (Equiv.subLeft v).symm.toEmbedding, by rwa [card_map], ?_⟩
    rintro y ⟨hy, hc, hf⟩ hyz
    rw [mem_map_equiv, Equiv.symm_symm, Equiv.subLeft_apply]
    apply hS y hc hf
    have hl := (mem_filter.mp hy).2.1.trans (mem_filter.mp hx).2.1.symm
    unfold v
    rw [← prefix_digit hl (hyz.trans hxz.symm) τ n]
    exact (mem_filter.mp hy).2.2.2 i (Ico_subset_Ico_left h.lower hi)
  · exact ⟨∅, by simp, fun y hy hyz ↦ (he ⟨y, hy.1, hyz⟩).elim⟩

private lemma density_anti (B : Book) {I J : Finset ℕ} (h : I ⊆ J) :
    B.density J ≤ B.density I := by
  unfold density
  refine prod_le_prod_of_subset_of_le_one h (fun _ _ ↦ by positivity) ?_
  intro i _ _
  apply (div_le_one (Nat.cast_pos.mpr (B.prime i).pos)).mpr
  exact Nat.cast_le.mpr (by simpa only [ZMod.card] using card_le_univ (B.des i).S)

/-- Multiplying a fresh branching factor by its density gives exactly `g`.
Thus after weighting, every factor is at most `(t+1) * (2 * cap i)`. -/
private lemma medium_product (h : B.Window q a b) {I : Finset ℕ} (hI : I ⊆ B.common a b)
    {m : ℕ} (hm : m ≤ ∏ i ∈ B.common a b, B.mediumWeight I t i) :
    (m : ℝ) * B.density I ≤ (t+1:ℝ)^q.L * q.G := by
  have hδ : 0 ≤ B.density I := by
    unfold density
    exact prod_nonneg fun _ _ ↦ by positivity
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hδ).trans ?_
  have hd : B.density I = ∏ i ∈ B.common a b,
      if i ∈ I then ((B.des i).S.card : ℝ) / B.D i else 1 := by
    rw [density, prod_ite_mem, inter_eq_right.mpr hI]
  rw [hd, Nat.cast_prod, ← prod_mul_distrib]
  calc
    _ ≤ ∏ i ∈ B.common a b, (((t+1) * (2 * B.cap i) : ℕ) : ℝ) := by
      refine prod_le_prod (fun i _ ↦ by split <;> positivity) ?_
      intro i hi
      by_cases hf : i ∈ I
      · simp only [mediumWeight, if_pos hf, ← mul_div_assoc, ← sq]
        refine (h.cap2 i (h.common_sub hi)).trans (Nat.cast_le.mpr ?_)
        exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))
      · simp [mediumWeight, hf]
    _ ≤ _ := by
      rw [← Nat.cast_prod, prod_mul_distrib, prod_const]
      exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos t) (h.len h.common_sub))
        (h.bran_le h.common_sub)

/-- Group compatible candidates by their set of fresh common digits. -/
theorem medium_step : MediumStep := by
  classical
  intro B q a b h _ τ n r l t T _ ht σ
  let s := (B.candidates τ a b n r l \ T).filter (B.compatible b T σ)
  let F (y : ℤ) := B.common a b ∩ B.fresh b T y
  have hm : ∀ y ∈ s, F y ∈ (B.common a b).powerset :=
    fun _ _ ↦ mem_powerset.mpr inter_subset_left
  refine le_trans (b := ∑ y ∈ s, B.density (F y))
    (sum_le_sum fun _ _ ↦ B.density_anti inter_subset_right) ?_
  rw [← sum_fiberwise_of_maps_to' hm]
  refine (sum_le_card_nsmul _ _ ((t+1:ℝ)^q.L * q.G) ?_).trans ?_
  · intro I hI
    let u := s.filter fun y ↦ F y = I
    have hs (y : ℤ) (hy : y ∈ u) :
        y ∈ B.candidates τ a b n r l ∧ B.compatible b T σ y ∧ F y = I := by
      obtain ⟨hy, hfy⟩ := mem_filter.mp hy
      obtain ⟨hy, hc⟩ := mem_filter.mp hy
      exact ⟨(mem_sdiff.mp hy).1, hc, hfy⟩
    rw [sum_const, nsmul_eq_mul]
    apply medium_product h (mem_powerset.mp hI)
    exact branch_card (medium_branch h ht.le τ σ n r l I) u hs fun x hx y hy ↦
      candidate_inj h (hs x hx).1 (hs y hy).1
  · rw [nsmul_eq_mul, card_powerset, mediumCost, mul_assoc]
    have hpow : (2:ℕ) ^ #(B.common a b) ≤ 2 ^ q.L :=
      Nat.pow_le_pow_right (by decide) (h.len h.common_sub)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)

end
end Erdos66.Book
