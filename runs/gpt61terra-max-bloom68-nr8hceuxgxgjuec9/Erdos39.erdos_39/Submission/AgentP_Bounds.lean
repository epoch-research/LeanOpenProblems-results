import Submission.AgentP_Affine

/-!
# Quantitative baseline for the filtered prime-log tower

These are elementary stage-size and all-prefix count bounds. They establish
only one surviving element per nonempty stage. They do not bound the number
of mixed collisions, so they do not establish a positive power of `N` for
quadratically spaced precisions.
-/

namespace AgentP

/-- A finite mixed-radix expansion with each digit below its radix lies
below the product of its radices. -/
theorem guardPack_lt_radix_product (n : ℕ) (q d : ℕ → ℕ)
    (hq : ∀ i < n, 0 < q i) (hd : ∀ i < n, d i < 2*q i) :
    AgentM.guardPack n q d < ∏ i ∈ Finset.range n, 2*q i := by
  induction n generalizing q d with
  | zero => simp [AgentM.guardPack]
  | succ n ih =>
    rw [AgentM.guardPack, Finset.prod_range_succ']
    have hq0 := hq 0 (by omega)
    have hd0 := hd 0 (by omega)
    have ht := ih (fun i => q (i+1)) (fun i => d (i+1))
      (by intro i hi; exact hq (i+1) (by omega))
      (by intro i hi; exact hd (i+1) (by omega))
    have hstep := Nat.mul_le_mul_left (2*q 0) (Nat.succ_le_of_lt ht)
    nlinarith

/-- A nonempty marked word is positive and fits into the advertised radix
product, uniformly in all digit choices. -/
theorem markedCode_pos_and_lt (B d : ℕ → ℕ) (k : ℕ)
    (hk : 0 < k) (hB : ∀ i, 0 < B i) (hd : ∀ i, d i < B i) :
    0 < markedCode B d k ∧ markedCode B d k < ∏ i ∈ Finset.range k, 4*B i := by
  constructor
  · cases k with
    | zero => omega
    | succ k =>
      have hb := hB 0
      simp only [markedCode, AgentM.guardPack, markedWord, markedDigit]
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      omega
  · have hh := guardPack_lt_radix_product k (fun i => 2*B i) (markedWord B d k)
      (by intro i hi; have := hB i; omega)
      (by intro i hi; have ht := markedWord_lt B d k i (hB i) (hd i); omega)
    simpa only [markedCode, ← Nat.mul_assoc, show 2*2=4 by norm_num] using hh

/-- The marked radix product for prime-power source blocks. -/
theorem prime_marked_radix (p : ℕ) (width : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Finset.range k, 4 * p ^ width i) =
      4 ^ k * p ^ precision width k := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hh := prime_block_weight p width k
  unfold sourceWeight at hh
  rw [hh]

/-- Every actual affine-log candidate in a positive stage fits in its
stage's marked radix, irrespective of the stagewise affine transforms. -/
theorem actualPrimeStage_bounds
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (H : ℕ → Finset ℕ)
    (k z : ℕ) (hk : 0 < k) (hz : z ∈ actualPrimeStages p width hp hp2 U V H k) :
    0 < z ∧ z < 4^k * p ^ precision width k := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hB : ∀ i, 0 < p ^ width i := by intro i; exact pow_pos hp.pos _
  have hd : ∀ i, stageAffineDigits p width hp hp2 U V k x i < p ^ width i := by
    intro i
    exact Nat.mod_lt _ (hB i)
  have hh := markedCode_pos_and_lt (fun i => p ^ width i)
    (stageAffineDigits p width hp hp2 U V k x) k hk hB hd
  rw [prime_marked_radix] at hh
  exact hh

/-- Count positive members below an arbitrary natural cutoff. -/
noncomputable def prefixTally (A : Set ℕ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun x => x ∈ A)).card

/-- Every cutoff past a stage radix contains at least one retained value from
each nonempty stage up to that point. This is an all-cutoff statement, but
by itself supplies only one point per stage. -/
theorem actualPrimeSet_all_prefix_stagecount
    (p : ℕ) (width : ℕ → ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (U : ∀ k, (ZMod (p ^ precision width k))ˣ)
    (V : ∀ k, ZMod (p ^ precision width k)) (H : ℕ → Finset ℕ)
    (start K N : ℕ) (hstart : 0 < start) (hK : start ≤ K)
    (htail : ∀ i, (H (i+start)).Nonempty)
    (hN : 4^K * p ^ precision width K ≤ N) :
    let raw := actualPrimeStages p width hp hp2 U V H
    let A := ⋃ i, (conflictFreeStage raw i : Set ℕ)
    K-start+1 ≤ prefixTally A N := by
  classical
  dsimp only
  let raw := actualPrimeStages p width hp hp2 U V H
  let A : Set ℕ := ⋃ i, (conflictFreeStage raw i : Set ℕ)
  let C : ℕ → Finset ℕ := fun i => conflictFreeStage raw (i+start)
  have hraw : ∀ i, (raw (i+start)).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := htail i
    refine ⟨markedCode (fun j => p ^ width j)
      (stageAffineDigits p width hp hp2 U V (i+start) x) (i+start), ?_⟩
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hnon : ∀ i, (C i).Nonempty := by
    intro i
    exact conflictFreeStage_nonempty raw (i+start) (hraw i)
  let f : ℕ → ℕ := fun i => (C i).max' (hnon i)
  have hfchosen : ∀ i, f i ∈ conflictFreeStage raw (i+start) := by
    intro i
    exact Finset.max'_mem (C i) (hnon i)
  have hfraw : ∀ i, f i ∈ raw (i+start) := by
    intro i
    exact conflictFreeStage_subset raw (i+start) (hfchosen i)
  have hdis := stage_categories_disjoint raw
    (actualPrimeStages_categories p width hp hp2 U V H)
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hne' : i+start ≠ j+start := by omega
    have hh : f i ∈ raw (j+start) := by rw [heq]; exact hfraw j
    exact (Finset.disjoint_left.mp (hdis _ _ hne')) (hfraw i) hh
  let T : Finset ℕ := (Finset.Icc 1 N).filter (fun x => x ∈ A)
  have hmap : Set.MapsTo f (↑(Finset.range (K-start+1)) : Set ℕ) (↑T : Set ℕ) := by
    intro i hi
    have hi' : i < K-start+1 := Finset.mem_range.mp hi
    have hle : i+start ≤ K := by omega
    have hpos : 0 < i+start := by omega
    have hb := actualPrimeStage_bounds p width hp hp2 U V H (i+start) (f i) hpos (hfraw i)
    have hprec : precision width (i+start) ≤ precision width K := by
      unfold precision
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)
    have hradix : 4^(i+start) * p ^ precision width (i+start) ≤
        4^K * p ^ precision width K :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hle)
        (Nat.pow_le_pow_right hp.pos hprec)
    have hmemA : f i ∈ A := Set.mem_iUnion.mpr ⟨i+start, hfchosen i⟩
    change f i ∈ (Finset.Icc 1 N).filter (fun x => x ∈ A)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmemA⟩
  have hc := Finset.card_le_card_of_injOn f hmap hinj.injOn
  simpa only [Finset.card_range, prefixTally, T, A, raw] using hc

#print axioms guardPack_lt_radix_product
#print axioms markedCode_pos_and_lt
#print axioms actualPrimeStage_bounds
#print axioms actualPrimeSet_all_prefix_stagecount

end AgentP
