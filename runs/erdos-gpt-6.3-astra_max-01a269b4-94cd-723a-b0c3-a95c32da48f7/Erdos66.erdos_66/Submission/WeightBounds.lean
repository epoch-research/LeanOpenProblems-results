import Submission.Aggregate
import Submission.PairCounts
import Submission.Sites

/-! Multiplicities, degrees and loops of the graphs of neighboring blocks. -/
namespace Erdos66.Book
open Finset Real Filter

variable {B : Book} {q : Params} {a b : ℕ} {I : Finset ℕ} {τ u : Table}
  {p f : Option Bool} {n : ℤ} {i j : Key}

private lemma line_witness (h : B.line τ u q p f a b n i j ≠ 0) :
    ∃ x ∈ B.edges τ q p f a b n, B.key τ u a x = i ∧ B.key τ u b (n-x) = j := by
  classical
  unfold line at h
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (Nat.mul_ne_zero_iff.mp h).2)
  exact ⟨x, mem_filter.mp hx⟩

private lemma line_levels (h : B.line τ u q p f a b n i j ≠ 0) :
    a = i.level ∧ b = j.level := by
  obtain ⟨x, _, hi, hj⟩ := line_witness h
  exact ⟨congrArg Key.level hi, congrArg Key.level hj⟩

private lemma strip_witness (h : strip (B.graph τ u q p f I b n) i j ≠ 0) :
    ∃ a ∈ I, ∃ x ∈ B.edges τ q p f a b n, B.key τ u a x = i ∧ B.key τ u b (n-x) = j := by
  have hg : B.graph τ u q p f I b n i j ≠ 0 := fun hz ↦ h (by simp [strip, hz])
  unfold graph at hg
  obtain ⟨a, ha, hl⟩ := exists_ne_zero_of_sum_ne_zero hg
  exact ⟨a, ha, line_witness hl⟩

/-- The sum of the lines costs no factor of `#I` when only level `k` can contribute. -/
private lemma sum_one_level {g : ℕ → ℕ} {k W : ℕ} (hl : ∀ a, g a ≠ 0 → a = k)
    (hb : k ∈ I → g k ≤ W) : ∑ a ∈ I, g a ≤ W := by
  by_cases h : ∑ a ∈ I, g a = 0
  · exact h.le.trans (Nat.zero_le _)
  obtain ⟨a, ha, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  have hk : k ∈ I := (hl a hn) ▸ ha
  rw [sum_eq_single_of_mem k hk]
  · exact hb hk
  · exact fun a _ ha ↦ not_ne_iff.mp (fun hn ↦ ha (hl a hn))

/-- A fixed first key specifies the only possible left block. It suffices
therefore to bound the number of first summands in any one key fiber. -/
private lemma weight_of_counts {W : ℕ}
    (hc : ∀ a ∈ I, ∀ (s : Finset ℤ) i j, (∀ x ∈ s, B.test τ f a b n x ∧
      B.key τ u a x = i ∧ B.key τ u b (n-x) = j) → s.card ≤ W) :
    Weight (B.graph τ u q p f I b n) (4 * W) := by
  classical
  intro i j
  unfold graph
  refine sum_one_level (k := i.level) (fun _ h ↦ (line_levels h).1) ?_
  intro hi
  unfold line
  refine Nat.mul_le_mul ?_ (hc _ hi _ i j ?_)
  · unfold ords; split <;> decide
  intro x hx
  obtain ⟨he, hk⟩ := mem_filter.mp hx
  exact ⟨(mem_filter.mp he).2, hk⟩

private lemma aligned_weight (v : B.Valid q b) (hI : I ⊆ neighborhood q b)
    (hd : ∀ a ∈ I, (b:ℝ) - a ≤ q.c * b) :
    Weight (B.graph τ u q p f I b n) (4 * 2 ^ q.L) := by
  refine weight_of_counts ?_
  intro a ha s i j hs
  have hw := v a (mem_neighborhood.mp (hI ha))
  exact (pair_counts hw).mult (hw.toGeo.align (hd a ha)) τ u n s i j fun x hx ↦
    ⟨(hs x hx).1.1, (hs x hx).2⟩

private lemma ordinary_weight (v : B.Valid q b) (hI : I ⊆ neighborhood q b)
    (hd : ∀ a ∈ I, (b:ℝ) - a ≤ q.c * b) :
    Weight (B.graph τ u q p (some false) I b n) 4 := by
  refine weight_of_counts (W := 1) ?_
  intro a ha s i j hs
  have hw := v a (mem_neighborhood.mp (hI ha))
  refine (pair_counts hw).uniq (hw.toGeo.align (hd a ha)) τ u n s i j ?_
  intro x hx
  obtain ⟨ht, hi, hj⟩ := hs x hx
  exact ⟨ht.1, hi, hj, ht.2⟩

private lemma pair_of_filter {P : ℤ → Prop} [DecidablePred P] {x : ℤ}
    (hx : x ∈ (B.edges τ q p f a b n).filter P) : B.pair τ a b n x ∧ P x := by
  classical
  obtain ⟨he, hp⟩ := mem_filter.mp hx
  exact ⟨(mem_filter.mp he).2.1, hp⟩

/-- The exponential gap from the unshared digits to the degree bound absorbs
both the number of blocks and the fixed branching bound `G`. -/
private lemma degree_room (q : Params) : ∀ᶠ b : ℕ in atTop,
    ((b:ℝ) + 1) * (exp (q.β * b / 20) * q.G) ≤ exp (q.β * b / 8) := by
  have hβ : 0 < q.β / 20 := div_pos q.hb (by norm_num)
  have hG : 0 < (q.G:ℝ) := Nat.cast_pos.mpr q.hG
  have ht := (isLittleO_pow_exp_pos_mul_atTop 1 hβ).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [ht.bound (show 0 < 1 / (2 * (q.G:ℝ)) by positivity),
    eventually_ge_atTop 1] with b h hb
  simp only [Function.comp_apply, pow_one, Real.norm_natCast,
    Real.norm_of_nonneg (exp_pos _).le] at h
  have hm : ((b:ℝ) + 1) * q.G ≤ exp (q.β / 20 * b) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
    linarith only [h, mul_le_mul_of_nonneg_right ((Nat.one_le_cast (α := ℝ)).mpr hb) hG.le]
  rw [← mul_assoc, mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith only [mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

/-- Each neighbor is the image of a first summand in one of the sets `S a`.
This works for either choice of fixed endpoint. -/
private lemma degree_le (v : B.Valid q b) (hI : I ⊆ neighborhood q b)
    (hr : ((b:ℝ) + 1) * (exp (q.β * b / 20) * q.G) ≤ exp (q.β * b / 8))
    {T : Finset Key} (S : ℕ → Finset ℤ) (F : ℕ → ℤ → Key)
    (hc : ∀ a ∈ I, #(S a) ≤ B.moduli (B.band a b \ B.common a b) * q.G)
    (hm : ∀ i ∈ T, ∃ a ∈ I, ∃ x ∈ S a, F a x = i) :
    (#T:ℝ) ≤ exp (q.β * b / 8) := by
  classical
  have hsub : T ⊆ I.biUnion (fun a ↦ (S a).image (F a)) := by
    intro i hi
    obtain ⟨a, ha, hx⟩ := hm i hi
    exact mem_biUnion.mpr ⟨a, ha, mem_image.mpr hx⟩
  have hcard : (#I:ℝ) ≤ (b:ℝ) + 1 := by
    have h : I ⊆ range (b + 1) := hI.trans (filter_subset ..)
    simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card h)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (exp (q.β * b / 20) * q.G) ?_).trans ?_
  · intro a ha
    have hab := mem_neighborhood.mp (hI ha)
    refine (Nat.cast_le.mpr (card_image_le.trans (hc a ha))).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right ((v a hab).unshared (v b (q.refl b)) hab) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans hr

private lemma graph_ok (v : B.Valid q b) (s : B.Sites q b)
    (hr : ((b:ℝ) + 1) * (exp (q.β * b / 20) * q.G) ≤ exp (q.β * b / 8))
    (hI : I ⊆ neighborhood q b) {W : ℕ} (hw : Weight (B.graph τ u q p f I b n) W) :
    GraphOK b q.β W (B.verts q b) (B.verts q b) B.prob (strip (B.graph τ u q p f I b n)) := by
  classical
  have hc (a : ℕ) (ha : a ∈ I) := pair_counts (v a (mem_neighborhood.mp (hI ha)))
  refine ⟨s.card, s.card, s.bound, s.bound, ?_, ?_, ?_⟩
  · intro i _ j _
    unfold strip
    split
    · exact Nat.zero_le _
    · exact hw i j
  · intro i _
    refine degree_le v hI hr
      (fun a ↦ (B.edges τ q p f a b n).filter fun x ↦ B.key τ u a x = i)
      (fun _ x ↦ B.key τ u b (n-x)) ?_ ?_
    · intro a ha
      exact (hc a ha).left τ u n _ i fun _ hx ↦ pair_of_filter hx
    · intro j hj
      obtain ⟨a, ha, x, hx, hi, hk⟩ := strip_witness (mem_filter.mp hj).2
      exact ⟨a, ha, x, mem_filter.mpr ⟨hx, hi⟩, hk⟩
  · intro j _
    refine degree_le v hI hr
      (fun a ↦ (B.edges τ q p f a b n).filter fun x ↦ B.key τ u b (n-x) = j)
      (B.key τ u) ?_ ?_
    · intro a ha
      exact (hc a ha).right τ u n _ j fun _ hx ↦ pair_of_filter hx
    · intro i hi
      obtain ⟨a, ha, x, hx, hk, hj⟩ := strip_witness (mem_filter.mp hi).2
      exact ⟨a, ha, x, mem_filter.mpr ⟨hx, hj⟩, hk⟩

/-- A loop can occur only at `a = b`, where the ordering factor is one.
The key fibers then partition a subset of the diagonal pairs. -/
private lemma loop_bound (v : B.Valid q b) :
    ∑ i ∈ B.verts q b, B.graph τ u q p f I b n i i ≤ q.G := by
  classical
  let K := B.key τ u b
  let D := (B.edges τ q p f b b n).filter fun x ↦ K x = K (n-x)
  have hD : D.card ≤ q.G := (pair_counts (v b (q.refl b))).diag rfl τ u n D
    fun _ hx ↦ pair_of_filter hx
  calc
    _ ≤ ∑ i ∈ B.verts q b, #(D.filter fun x ↦ K x = i) := by
      refine sum_le_sum fun i _ ↦ ?_
      unfold graph
      refine sum_one_level (k := b) ?_ ?_
      · intro a hn
        obtain ⟨ha, hb⟩ := line_levels hn
        exact ha.trans hb.symm
      intro _
      rw [line, ords, if_pos rfl, one_mul]
      refine card_le_card ?_
      intro x hx
      obtain ⟨he, hi, hj⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨he, hi.trans hj.symm⟩, hi⟩
    _ ≤ D.card := (sum_card_fiberwise_eq_card_filter D (B.verts q b) K).le.trans (card_filter_le ..)
    _ ≤ _ := hD

/-- Uniform graph estimates for every valid book at sufficiently large levels. -/
theorem weight_bounds (q : Params) : ∀ᶠ b : ℕ in Filter.atTop, ∀ B : Book,
    B.Valid q b → B.WeightsOK q b := by
  filter_upwards [sites q, degree_room q,
    (Tendsto.const_mul_atTop q.hc tendsto_natCast_atTop_atTop).eventually_ge_atTop (q.R:ℝ)]
    with b hs hr hR
  intro B v
  have near_gap (I : Finset ℕ) (hI : Near q b I) (a : ℕ) (ha : a ∈ I) :
      (b:ℝ) - a ≤ q.c * b := by
    rw [← Nat.cast_sub (mem_neighborhood.mp (hI.1 ha)).1]
    exact (Nat.cast_le.mpr (hI.2 a ha)).trans hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ u p f I n hI W hw
    exact graph_ok v (hs B v) hr hI hw
  · intro τ u p f I n _
    exact loop_bound v
  · intro τ u p I n hI
    exact ordinary_weight v hI.1 (near_gap I hI)
  · intro τ u p I n hI
    exact aligned_weight v hI.1 (near_gap I hI)
  · intro τ u I n hI
    exact aligned_weight v hI.1 fun a ha ↦ (hI.2 a ha).2
  · intro τ u W I ht n hn hI
    refine weight_of_counts ?_
    intro a ha s i j h
    exact ht a (mem_neighborhood.mp (hI.1 ha)) n hn s i j fun x hx ↦
      ⟨(h x hx).1.1, (h x hx).2⟩

end Erdos66.Book
