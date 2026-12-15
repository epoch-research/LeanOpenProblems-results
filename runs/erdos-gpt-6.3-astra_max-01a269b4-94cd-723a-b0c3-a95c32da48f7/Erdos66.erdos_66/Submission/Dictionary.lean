import Submission.Code

/-! # Counting diagrams with bounded column dictionaries -/
namespace Erdos66.Book
open Real Finset Filter
noncomputable section

theorem indexOf_lt {s : Finset ℤ} {x : ℤ} (hx : x ∈ s) : indexOf s x < s.card := by
  refine card_lt_card ⟨filter_subset _ _, fun h ↦ ?_⟩
  exact lt_irrefl x (mem_filter.mp (h hx)).2

private def smallSets {α : Type*} (U : Finset α) (k : ℕ) : Finset (Finset α) :=
  U.powerset.filter fun W ↦ W.card ≤ k

private lemma mem_smallSets {α : Type*} {U W : Finset α} {k : ℕ} :
    W ∈ smallSets U k ↔ W ⊆ U ∧ W.card ≤ k := by
  rw [smallSets, mem_filter, mem_powerset]

/-- A word of length `k` over `U` with optional blank letters suffices:
remove one element and encode the remainder, or append a blank for the empty set. -/
private lemma card_smallSets {α : Type*} (U : Finset α) (k : ℕ) :
    (smallSets U k).card ≤ (U.card + 1)^k := by
  classical
  induction k with
  | zero =>
    suffices h : smallSets U 0 ⊆ {∅} by simpa using card_le_card h
    intro W hW
    simpa using (mem_smallSets.mp hW).2
  | succ k ih =>
    let add : Finset α × Option α → Finset α :=
      fun p ↦ p.2.elim p.1 fun x ↦ insert x p.1
    have h : smallSets U (k+1) ⊆ ((smallSets U k ×ˢ U.insertNone).image add) := by
      intro W hW
      obtain ⟨hs, hc⟩ := mem_smallSets.mp hW
      rcases W.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact mem_image.mpr ⟨(∅, none), mem_product.mpr
          ⟨mem_smallSets.mpr ⟨hs, by simp⟩, none_mem_insertNone⟩, rfl⟩
      · refine mem_image.mpr ⟨(W.erase x, some x), mem_product.mpr
          ⟨mem_smallSets.mpr ⟨(erase_subset x W).trans hs, ?_⟩,
            some_mem_insertNone.mpr (hs hx)⟩, insert_erase hx⟩
        rw [card_erase_of_mem hx]
        omega
    refine ((card_le_card h).trans card_image_le).trans ?_
    rw [card_product, card_insertNone, pow_succ]
    exact Nat.mul_le_mul_right _ ih

private abbrev TagPair := (ℕ × ℕ) × (ℕ × ℕ)

open scoped Classical in
/-- Only the columns in `I` are chosen. All other stamps are fixed. -/
private def rowSpace (G : ℕ) (I : Finset ℕ) (V : Finset ℤ)
    (W : ∀ i ∈ I, Finset TagPair) : Diagram :=
  range G ×ˢ
    ((I.pi fun i ↦ (if hi : i ∈ I then W i hi else ∅) ×ˢ V).image fun f i ↦
      if hi : i ∈ I then ((f i hi).1.1, (f i hi).1.2, (f i hi).2) else ((0,0),(0,0),0))

private lemma card_rowSpace {G K L : ℕ} {I : Finset ℕ} {V : Finset ℤ}
    {W : ∀ i ∈ I, Finset TagPair} (hc : I.card ≤ L) (hv : V.card ≤ K)
    (hw : ∀ i (hi : i ∈ I), (W i hi).card ≤ G) :
    (rowSpace G I V W).card ≤ G * (G*K+1)^L := by
  classical
  rw [rowSpace, card_product, card_range]
  refine Nat.mul_le_mul_left G (card_image_le.trans ?_)
  rw [card_pi]
  refine (prod_le_pow_card _ _ (G*K+1) ?_).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hc)
  intro i hi
  rw [card_product, dif_pos hi]
  exact (Nat.mul_le_mul (hw i hi) hv).trans (Nat.le_succ _)

open scoped Classical in
/-- Union bound over dictionaries on `I`; for each dictionary it suffices to
count subsets of the corresponding row space. -/
private lemma dictionary_bound {q : Params} {b K : ℕ} {I : Finset ℕ} {J : ℕ → ℕ}
    {U : ℕ → Finset TagPair} {V : Finset ℤ} {D : ℤ → Diagram}
    (h : Dictionaries q b K I J U V D) (S : Finset ℤ) :
    (S.image D).card ≤ (∏ i ∈ I, ((U i).card+1)^J i) * 2^(q.G * (q.G*K+1)^q.L) := by
  let F := I.pi fun i ↦ smallSets (U i) (J i)
  have hsub : S.image D ⊆ F.biUnion fun W ↦ (rowSpace q.G I V W).powerset := by
    intro d hd
    obtain ⟨n, -, rfl⟩ := mem_image.mp hd
    obtain ⟨W, hW, hr⟩ := h.entries n
    refine mem_biUnion.mpr ⟨fun i _ ↦ W i,
      mem_pi.mpr (fun i hi ↦ mem_smallSets.mpr (hW i hi)), mem_powerset.mpr ?_⟩
    intro r hrow
    obtain ⟨hj, hin, hout⟩ := hr r hrow
    refine mem_product.mpr ⟨mem_range.mpr hj, mem_image.mpr
      ⟨fun i _ ↦ (((r.2 i).1, (r.2 i).2.1), (r.2 i).2.2), mem_pi.mpr ?_, ?_⟩⟩
    · intro i hi
      rw [dif_pos hi]
      exact mem_product.mpr (hin i hi)
    · funext i
      by_cases hi : i ∈ I
      · rw [dif_pos hi]
      · rw [dif_neg hi, hout i hi]
  have hcard : F.card ≤ ∏ i ∈ I, ((U i).card+1)^J i := by
    unfold F
    rw [card_pi]
    exact prod_le_prod' fun i _ ↦ card_smallSets (U i) (J i)
  refine (card_le_card hsub).trans <|
    (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hcard)
  intro W hW
  rw [card_powerset]
  refine Nat.pow_le_pow_right (by norm_num) (card_rowSpace h.cols h.values ?_)
  intro i hi
  exact (mem_smallSets.mp (mem_pi.mp hW i hi)).2.trans (h.lengths i hi)

open scoped Classical in
/-- The column budgets account for the dictionaries, and the residual cost
of choosing a subset of the possible rows is eventually at most `exp (q.slack*b)`. -/
theorem dictionary_count (q : Params) (K : ℕ) : ∀ᶠ b : ℕ in atTop,
    ∀ {I : Finset ℕ} {J : ℕ → ℕ} {U : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ))}
      {V : Finset ℤ} {D : ℤ → Diagram}, Dictionaries q b K I J U V D →
      ∀ S : Finset ℤ, ((S.image D).card : ℝ) ≤ exp (5*q.slack*(q.L+1 : ℝ)*b) := by
  have ht : Tendsto (fun b : ℕ ↦ exp (q.slack*b)) atTop atTop :=
    tendsto_exp_atTop.comp (Tendsto.const_mul_atTop q.hs tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (2^(q.G * (q.G*K+1)^q.L) : ℝ)] with b hb
  intro I J U V D h S
  refine (Nat.cast_le.mpr (dictionary_bound h S)).trans ?_
  push_cast
  have hp : (∏ i ∈ I, ((U i).card+1 : ℝ)^J i) ≤ exp (I.card * (3*q.slack*b)) := by
    rw [exp_nat_mul, ← prod_const]
    exact prod_le_prod (fun _ _ ↦ by positivity) h.cap
  refine (mul_le_mul hp hb (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hs := mul_nonneg q.hs.le (Nat.cast_nonneg (α := ℝ) b)
  have hc : (I.card : ℝ) ≤ q.L := Nat.cast_le.mpr h.cols
  linarith only [mul_le_mul_of_nonneg_right hc hs, mul_nonneg (Nat.cast_nonneg q.L) hs, hs]

end
end Erdos66.Book
