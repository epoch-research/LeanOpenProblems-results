import Mathlib

/-!
# Counting positions in tag words

Two deterministic transfers from balance on sets of labels to balance on positions:
`highDiversity_bitCount` uses occurrence layers, and `sampledSingleton_bitCount` uses
singleton supports of residue samples. All thresholds are inequalities of natural
numbers (e.g. `S.card ≤ 4 * bitCard b S z` means at least one quarter, without rounding).
-/

namespace Erdos138.Tag

open Finset

variable {V : Type*}

/-- The labels seen in the first `k` positions. -/
def wordSupport [DecidableEq V] (k : ℕ) (w : ℕ → V) : Finset V :=
  (range k).image w

/-- Multiplicity of a label among the first `k` positions. -/
def occ [DecidableEq V] (k : ℕ) (w : ℕ → V) (v : V) : ℕ :=
  ((range k).filter (fun i => w i = v)).card

/-- Number of positions whose labels are in `U`. -/
def labelMass [DecidableEq V] (k : ℕ) (w : ℕ → V) (U : Finset V) : ℕ :=
  ((range k).filter (fun i => w i ∈ U)).card

/-- Number of distinct labels of the specified bit in a finset. -/
def bitCard (b : V → Bool) (S : Finset V) (z : Bool) : ℕ :=
  (S.filter (fun v => b v = z)).card

/-- Number of positions of the specified bit (not the number of distinct labels). -/
def bitCount (k : ℕ) (w : ℕ → V) (b : V → Bool) (z : Bool) : ℕ :=
  ((range k).filter (fun i => b (w i) = z)).card

/-- Each bit accounts for at least a quarter of a set of distinct labels. -/
def QuarterBalanced (b : V → Bool) (S : Finset V) : Prop :=
  ∀ z : Bool, S.card ≤ 4 * bitCard b S z

section Layers

variable [DecidableEq V]

/-- Maximum multiplicity, with value zero if the word is empty. -/
def maxOcc (k : ℕ) (w : ℕ → V) : ℕ :=
  (wordSupport k w).sup (occ k w)

/-- Layer zero is the support, layer one contains labels seen at least twice, etc. -/
def layer (k : ℕ) (w : ℕ → V) (j : ℕ) : Finset V :=
  (wordSupport k w).filter (fun v => j < occ k w v)

/-- Labels occurring in the original word with multiplicity at most `s`. -/
def shortLabels (k s : ℕ) (w : ℕ → V) : Finset V :=
  (wordSupport k w).filter (fun v => occ k w v ≤ s)

theorem labelMass_shortLabels (k s : ℕ) (w : ℕ → V) :
    labelMass k w (shortLabels k s w) = ((range k).filter (fun i => occ k w (w i) ≤ s)).card := by
  apply congrArg Finset.card
  apply filter_congr
  exact fun i hi => by simp [shortLabels, wordSupport, mem_image_of_mem w hi]

theorem occ_pos_iff {k : ℕ} {w : ℕ → V} {v : V} :
    0 < occ k w v ↔ v ∈ wordSupport k w := by
  simp [occ, wordSupport, card_pos, Finset.Nonempty]

theorem occ_le_maxOcc (k : ℕ) (w : ℕ → V) (v : V) : occ k w v ≤ maxOcc k w := by
  by_cases h : v ∈ wordSupport k w
  · exact le_sup h
  · have := mt occ_pos_iff.mp h
    omega

theorem sum_occ_eq_labelMass (k : ℕ) (w : ℕ → V) (U : Finset V) :
    ∑ v ∈ U, occ k w v = labelMass k w U :=
  sum_card_fiberwise_eq_card_filter (range k) U w

omit [DecidableEq V] in
/-- A layer cake on any finite set: `v` is counted in exactly `f v` layers. -/
theorem sum_card_levels (S : Finset V) (f : V → ℕ) (m : ℕ) (hm : ∀ v ∈ S, f v ≤ m) :
    ∑ j ∈ range m, (S.filter (fun v => j < f v)).card = ∑ v ∈ S, f v := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have he : (range m).filter (fun j => j < f v) = range (f v) := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun hj => lt_of_lt_of_le hj (hm v hv)
  rw [← Finset.card_filter, he, card_range]

theorem sum_layer_card (k : ℕ) (w : ℕ → V) :
    ∑ j ∈ range (maxOcc k w), (layer k w j).card = k := by
  calc
    _ = ∑ v ∈ wordSupport k w, occ k w v :=
      sum_card_levels _ _ _ (fun v _ => occ_le_maxOcc k w v)
    _ = k := by simpa [occ, wordSupport] using (card_eq_sum_card_image w (range k)).symm

theorem sum_layer_bitCard (k : ℕ) (w : ℕ → V) (b : V → Bool) (z : Bool) :
    ∑ j ∈ range (maxOcc k w), bitCard b (layer k w j) z = bitCount k w b z := by
  let S := (wordSupport k w).filter (fun v => b v = z)
  calc
    _ = ∑ j ∈ range (maxOcc k w), (S.filter (fun v => j < occ k w v)).card := by
      simp only [bitCard, layer, S, filter_filter, and_comm]
    _ = ∑ v ∈ S, occ k w v := sum_card_levels _ _ _ (fun v _ => occ_le_maxOcc k w v)
    _ = labelMass k w S := sum_occ_eq_labelMass ..
    _ = bitCount k w b z := by
      unfold labelMass bitCount
      congr 1
      apply filter_congr
      intro i hi
      simp [S, wordSupport, mem_image_of_mem w hi]

/-- Among the first `m` layers, layers below the size cutoff cost at most `m * r`
positions. The balance denominator `d` on the remaining layers is arbitrary. -/
theorem layerPrefix_mass_le {k m r d : ℕ} {w : ℕ → V} {b : V → Bool} {z : Bool}
    (hbal : ∀ j < m, r ≤ (layer k w j).card → (layer k w j).card ≤ d * bitCard b (layer k w j) z) :
    ∑ j ∈ range m, (layer k w j).card ≤ d * (∑ j ∈ range m, bitCard b (layer k w j) z) + m * r := by
  have h := sum_le_sum (s := range m) (f := fun j => (layer k w j).card)
    (g := fun j => d * bitCard b (layer k w j) z + r) (by
      intro j hj
      by_cases hr : r ≤ (layer k w j).card
      · have := hbal j (mem_range.mp hj) hr
        omega
      · omega)
  simpa [sum_add_distrib, ← mul_sum] using h

/-- The layer estimate for the whole word. -/
theorem layer_mass_le {k r d : ℕ} {w : ℕ → V} {b : V → Bool} {z : Bool}
    (hbal : ∀ j < maxOcc k w, r ≤ (layer k w j).card →
      (layer k w j).card ≤ d * bitCard b (layer k w j) z) :
    k ≤ d * bitCount k w b z + maxOcc k w * r := by
  simpa only [sum_layer_card, sum_layer_bitCard] using layerPrefix_mass_le hbal

/-- Quarter-balance on large layers transfers to eighth-balance on positions. -/
theorem highDiversity_bitCount {k r : ℕ} {w : ℕ → V} {b : V → Bool}
    (hbal : ∀ j < maxOcc k w, r ≤ (layer k w j).card → QuarterBalanced b (layer k w j))
    (hcut : maxOcc k w * r ≤ k / 2) (z : Bool) :
    k ≤ 8 * bitCount k w b z := by
  have := layer_mass_le (fun j hj hr => hbal j hj hr z)
  omega

/-- The first `s` layers suffice to account for *all* positions with labels in `U`
if those labels have multiplicity at most `s`. Other labels can have any multiplicity. -/
theorem labelMass_le_of_layers {k s r d : ℕ} {w : ℕ → V} {b : V → Bool} {U : Finset V} {z : Bool}
    (hU : U ⊆ wordSupport k w) (hocc : ∀ v ∈ U, occ k w v ≤ s)
    (hbal : ∀ j < s, r ≤ (layer k w j).card → (layer k w j).card ≤ d * bitCard b (layer k w j) z) :
    labelMass k w U ≤ d * bitCount k w b z + s * r := by
  let m := min s (maxOcc k w)
  have hm : ∀ v ∈ U, occ k w v ≤ m := fun v hv => le_min (hocc v hv) (occ_le_maxOcc k w v)
  have hmass : labelMass k w U ≤ ∑ j ∈ range m, (layer k w j).card := by
    rw [← sum_occ_eq_labelMass, ← sum_card_levels U (occ k w) m hm]
    exact sum_le_sum (fun j _ => card_le_card (filter_subset_filter (fun v => j < occ k w v) hU))
  have hl := layerPrefix_mass_le (m := m) (fun j hj => hbal j (lt_of_lt_of_le hj (min_le_left ..)))
  have hb : ∑ j ∈ range m, bitCard b (layer k w j) z ≤ bitCount k w b z := by
    rw [← sum_layer_bitCard]
    exact sum_le_sum_of_subset (range_mono (min_le_right ..))
  exact (hmass.trans hl).trans
    (Nat.add_le_add (Nat.mul_le_mul_left d hb) (Nat.mul_le_mul_right r (min_le_left ..)))

/-- A short-mass version of `highDiversity_bitCount` that does not use sampling and
does not impose an upper bound on the maximum label multiplicity. -/
theorem shortLayer_bitCount {k s r : ℕ} {w : ℕ → V} {b : V → Bool}
    (hbal : ∀ j < s, r ≤ (layer k w j).card → QuarterBalanced b (layer k w j))
    (hmass : k ≤ 4 * labelMass k w (shortLabels k s w)) (hcut : s * r ≤ k / 8) (z : Bool) :
    k ≤ 32 * bitCount k w b z := by
  have := labelMass_le_of_layers (U := shortLabels k s w) (filter_subset ..)
    (fun v hv => (mem_filter.mp hv).2) (fun j hj hr => hbal j hj hr z)
  omega

end Layers

/-! ### Partition of the positions into residue samples -/

/-- The word read along the residue progression `q`, `q+s`, `q+2*s`, ... . -/
def sampleWord (w : ℕ → V) (s q : ℕ) (i : ℕ) : V := w (q + s * i)

/-- For positive `s`, the number of terms of that progression below `k`. -/
def sampleLen (k s q : ℕ) : ℕ := if q < k then (k - 1 - q) / s + 1 else 0

theorem sampleLen_of_lt {k s q : ℕ} (hq : q < k) :
    sampleLen k s q = (k - 1 - q) / s + 1 := if_pos hq

theorem lt_sampleLen_iff {k s q i : ℕ} (hs : 0 < s) :
    i < sampleLen k s q ↔ q + s * i < k := by
  unfold sampleLen
  split_ifs with hq
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hs, Nat.mul_comm i s]
    omega
  · omega

theorem residue_eq_sample_image {k s q : ℕ} (hs : 0 < s) (hq : q < s) :
    (range k).filter (fun t => t % s = q) =
      (range (sampleLen k s q)).image (fun i => q + s * i) := by
  ext t
  simp only [mem_filter, mem_range, mem_image, lt_sampleLen_iff hs]
  constructor
  · rintro ⟨ht, rfl⟩
    exact ⟨t / s, by simpa only [Nat.mod_add_div] using ht, Nat.mod_add_div t s⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]⟩

/-- Exact summation over the partition; valid even if some residue samples are empty. -/
theorem sum_samples {M : Type*} [AddCommMonoid M] (k s : ℕ) (hs : 0 < s) (f : ℕ → M) :
    ∑ q ∈ range s, ∑ i ∈ range (sampleLen k s q), f (q + s * i) = ∑ t ∈ range k, f t := by
  calc
    _ = ∑ q ∈ range s, ∑ t ∈ (range k).filter (fun t => t % s = q), f t := by
      refine sum_congr rfl fun q hq => ?_
      rw [residue_eq_sample_image hs (mem_range.mp hq), sum_image]
      intro i _ j _ hij
      exact Nat.mul_left_cancel hs (Nat.add_left_cancel hij)
    _ = _ := sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i hs)) f

theorem sum_sampleLen (k s : ℕ) (hs : 0 < s) : ∑ q ∈ range s, sampleLen k s q = k := by
  simpa using sum_samples k s hs (fun _ => 1 : ℕ → ℕ)

theorem sum_card_sample_filter (k s : ℕ) (hs : 0 < s) (p : ℕ → Prop) [DecidablePred p] :
    ∑ q ∈ range s, ((range (sampleLen k s q)).filter (fun i => p (q + s * i))).card =
      ((range k).filter p).card := by
  calc
    _ = ∑ q ∈ range s, ∑ i ∈ range (sampleLen k s q), if p (q + s * i) then 1 else 0 :=
      sum_congr rfl (fun q _ => card_filter (fun i => p (q + s * i)) _)
    _ = ∑ i ∈ range k, if p i then 1 else 0 := sum_samples k s hs (fun i => if p i then 1 else 0)
    _ = _ := (card_filter p _).symm

theorem sum_sample_bitCount (k s : ℕ) (hs : 0 < s) (w : ℕ → V) (b : V → Bool) (z : Bool) :
    ∑ q ∈ range s, bitCount (sampleLen k s q) (sampleWord w s q) b z = bitCount k w b z :=
  sum_card_sample_filter k s hs (fun i => b (w i) = z)

theorem sum_sample_labelMass [DecidableEq V] (k s : ℕ) (hs : 0 < s) (w : ℕ → V) (U : Finset V) :
    ∑ q ∈ range s, labelMass (sampleLen k s q) (sampleWord w s q) U = labelMass k w U :=
  sum_card_sample_filter k s hs (fun i => w i ∈ U)

section Singletons

variable [DecidableEq V]

/-- Labels occurring exactly once in the given prefix. -/
def singletons (k : ℕ) (w : ℕ → V) : Finset V :=
  (wordSupport k w).filter (fun v => occ k w v = 1)

/-- Singleton support within one sampled word. -/
def sampleSingles (k s q : ℕ) (w : ℕ → V) : Finset V :=
  singletons (sampleLen k s q) (sampleWord w s q)

theorem occ_le_one_iff {k : ℕ} {w : ℕ → V} {v : V} :
    occ k w v ≤ 1 ↔ ∀ ⦃i j : ℕ⦄, i < k → j < k → w i = v → w j = v → i = j := by
  rw [occ, card_le_one]
  constructor
  · intro h i j hi hj hwi hwj
    exact h i (mem_filter.mpr ⟨mem_range.mpr hi, hwi⟩) j (mem_filter.mpr ⟨mem_range.mpr hj, hwj⟩)
  · intro h i hi j hj
    obtain ⟨hi, hwi⟩ := mem_filter.mp hi
    obtain ⟨hj, hwj⟩ := mem_filter.mp hj
    exact h (mem_range.mp hi) (mem_range.mp hj) hwi hwj

theorem labelMass_singletons (k : ℕ) (w : ℕ → V) :
    labelMass k w (singletons k w) = (singletons k w).card := by
  rw [← sum_occ_eq_labelMass]
  simpa using sum_const_nat (m := 1) (fun v (hv : v ∈ singletons k w) => (mem_filter.mp hv).2)

/-- Every counted position is a singleton if its label has multiplicity at most one. -/
theorem labelMass_le_singletons {k : ℕ} {w : ℕ → V} {U : Finset V}
    (hu : ∀ v ∈ U, occ k w v ≤ 1) : labelMass k w U ≤ (singletons k w).card := by
  rw [← labelMass_singletons]
  apply card_le_card
  intro i hi
  obtain ⟨hi, hU⟩ := mem_filter.mp hi
  have hsup : w i ∈ wordSupport k w := mem_image_of_mem w hi
  have hpos := occ_pos_iff.mpr hsup
  have hone := hu (w i) hU
  exact mem_filter.mpr ⟨hi, mem_filter.mpr ⟨hsup, by omega⟩⟩

/-- A set of seen labels cannot have more labels of a bit than there are positions of it. -/
theorem bitCard_le_bitCount {k : ℕ} {w : ℕ → V} (b : V → Bool) {S : Finset V}
    (hS : S ⊆ wordSupport k w) (z : Bool) : bitCard b S z ≤ bitCount k w b z := by
  unfold bitCard bitCount
  trans (((range k).filter (fun i => b (w i) = z)).image w).card
  · apply card_le_card
    intro v hv
    obtain ⟨hv, hbit⟩ := mem_filter.mp hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS hv)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hbit⟩, rfl⟩
  · exact card_image_le

/-- A general sampled layer estimate. A sample with `t * #singles < length` is
charged to its length; in all other samples the singleton mass is charged to bit `z`. -/
theorem sampleSingles_mass_le {k s t d : ℕ} {w : ℕ → V} {b : V → Bool} {z : Bool}
    (hs : 0 < s) (hbal : ∀ q < s, sampleLen k s q ≤ t * (sampleSingles k s q w).card →
      (sampleSingles k s q w).card ≤ d * bitCard b (sampleSingles k s q w) z) :
    t * (∑ q ∈ range s, (sampleSingles k s q w).card) ≤ k + t * d * bitCount k w b z := by
  have h := sum_le_sum (s := range s) (f := fun q => t * (sampleSingles k s q w).card)
    (g := fun q => sampleLen k s q + t * d * bitCount (sampleLen k s q) (sampleWord w s q) b z) (by
      intro q hq
      by_cases H : sampleLen k s q ≤ t * (sampleSingles k s q w).card
      · have hbit : bitCard b (sampleSingles k s q w) z ≤
            bitCount (sampleLen k s q) (sampleWord w s q) b z :=
          bitCard_le_bitCount b (filter_subset ..) z
        have hlocal := (hbal q (mem_range.mp hq) H).trans (Nat.mul_le_mul_left d hbit)
        exact (Nat.mul_le_mul_left t hlocal).trans (by rw [← Nat.mul_assoc]; exact Nat.le_add_left ..)
      · omega)
  simpa only [sum_add_distrib, ← mul_sum, sum_sampleLen k s hs, sum_sample_bitCount k s hs] using h

/-- If the designated labels occur at most once per residue sample and have total
mass at least `k/4`, balance on singleton-rich samples gives `k/32` of each bit. -/
theorem sampledSingleton_bitCount {k s : ℕ} {w : ℕ → V} {b : V → Bool} {U : Finset V}
    (hs : 0 < s)
    (huniq : ∀ q < s, ∀ v ∈ U, occ (sampleLen k s q) (sampleWord w s q) v ≤ 1)
    (hmass : k ≤ 4 * labelMass k w U)
    (hbal : ∀ q < s, sampleLen k s q ≤ 8 * (sampleSingles k s q w).card →
      QuarterBalanced b (sampleSingles k s q w)) (z : Bool) :
    k ≤ 32 * bitCount k w b z := by
  have hU : labelMass k w U ≤ ∑ q ∈ range s, (sampleSingles k s q w).card := by
    rw [← sum_sample_labelMass k s hs]
    exact sum_le_sum (fun q hq => labelMass_le_singletons (huniq q (mem_range.mp hq)))
  have := sampleSingles_mass_le hs (fun q hq h => hbal q hq h z)
  omega

/-- Specialization to all labels of global multiplicity at most `s`. -/
theorem sampledShort_bitCount {k s : ℕ} {w : ℕ → V} {b : V → Bool}
    (hs : 0 < s)
    (huniq : ∀ q < s, ∀ v, occ k w v ≤ s → occ (sampleLen k s q) (sampleWord w s q) v ≤ 1)
    (hmass : k ≤ 4 * labelMass k w (shortLabels k s w))
    (hbal : ∀ q < s, sampleLen k s q ≤ 8 * (sampleSingles k s q w).card →
      QuarterBalanced b (sampleSingles k s q w)) (z : Bool) :
    k ≤ 32 * bitCount k w b z :=
  sampledSingleton_bitCount hs (fun q hq v hv => huniq q hq v (mem_filter.mp hv).2) hmass hbal z

theorem singletons_eq_wordSupport_of_injOn {k : ℕ} {w : ℕ → V}
    (hinj : Set.InjOn w (↑(range k) : Set ℕ)) : singletons k w = wordSupport k w := by
  apply filter_true_of_mem
  intro v hv
  have hpos := occ_pos_iff.mpr hv
  have hone : occ k w v ≤ 1 := occ_le_one_iff.mpr fun _ _ hi hj hwi hwj =>
    hinj (mem_range.mpr hi) (mem_range.mpr hj) (hwi.trans hwj.symm)
  omega

/-- If every sample has pairwise distinct labels and quarter-balanced support, one
can sum that balance directly, without the loss for singleton-poor samples. -/
theorem sampledDistinct_bitCount {k s : ℕ} {w : ℕ → V} {b : V → Bool}
    (hs : 0 < s)
    (hinj : ∀ q < s, Set.InjOn (sampleWord w s q) (↑(range (sampleLen k s q)) : Set ℕ))
    (hbal : ∀ q < s, QuarterBalanced b (wordSupport (sampleLen k s q) (sampleWord w s q)))
    (z : Bool) : k ≤ 4 * bitCount k w b z := by
  have h := sum_le_sum (s := range s) (f := sampleLen k s)
    (g := fun q => 4 * bitCount (sampleLen k s q) (sampleWord w s q) b z) (by
      intro q hq
      have hcard := card_image_of_injOn (hinj q (mem_range.mp hq))
      have hlocal := hbal q (mem_range.mp hq) z
      rw [wordSupport, hcard, card_range] at hlocal
      exact hlocal.trans (Nat.mul_le_mul_left 4 (bitCard_le_bitCount b Subset.rfl z)))
  simpa only [← mul_sum, sum_sampleLen k s hs, sum_sample_bitCount k s hs] using h

end Singletons

end Erdos138.Tag
