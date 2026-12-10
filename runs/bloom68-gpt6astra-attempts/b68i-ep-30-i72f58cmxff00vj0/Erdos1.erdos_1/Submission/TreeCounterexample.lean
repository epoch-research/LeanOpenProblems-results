import Submission.TreeLabels
import Submission.TreeModular

/-!
# Sum-distinct sets with vanishing normalized maximum

The modular detector separates profiles. The integral label identity then
separates cardinalities within each profile, hence separates all configurations.
Passing from coordinates to their positive natural labels gives finite sets
whose normalized upper bounds tend to zero.
-/

namespace TreeDSS

/-- The final integer labels distinguish every binary configuration. -/
theorem labelSum_injective (k : ℕ) : Function.Injective (labelSum k) := by
  intro x y h
  have hx := congrArg (fun a : ℤ => (a : ZMod (p k))) (labelSum_identity k x)
  have hy := congrArg (fun a : ℤ => (a : ZMod (p k))) (labelSum_identity k y)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, zero_mul, zero_add, sub_zero] at hx hy
  rw [h] at hx
  have hprof := auxSum_mod_profile x y (hx.symm.trans hy)
  have ha := auxSum_profile hprof
  have hs := spineSum_profile hprof
  have hdp : (D k : ℤ) * (p k : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ne_of_gt (D_pos k))
      (by exact_mod_cast ne_of_gt (p_pos k))
  have hc : (count k x : ℤ) = (count k y : ℤ) := by
    apply mul_left_cancel₀ hdp
    have hx' := labelSum_identity k x
    have hy' := labelSum_identity k y
    rw [h] at hx'
    linear_combination -hx' + hy' - ha + (p k : ℤ) * hs
  exact profile_count_injective hprof (by exact_mod_cast hc)

/-- Subsets of the coordinate set have distinct integer sums. -/
theorem nodeSum_injective (k : ℕ) :
    Function.Injective (fun s : Finset (Node k) => ∑ i ∈ s, label k i) := by
  classical
  intro s t h
  obtain ⟨x, hx⟩ := exists_config_of_finset k s
  obtain ⟨y, hy⟩ := exists_config_of_finset k t
  have hxsum : labelSum k x = ∑ i ∈ s, label k i := by
    simp [labelSum, hx]
  have hysum : labelSum k y = ∑ i ∈ t, label k i := by
    simp [labelSum, hy]
  have hxy : x = y := labelSum_injective k (hxsum.trans (h.trans hysum.symm))
  ext i
  have he : (if i ∈ s then 1 else 0 : ℕ) = if i ∈ t then 1 else 0 := by
    rw [← hx i, ← hy i, hxy]
  split_ifs at he <;> simp_all

/-- In particular, the coordinate labels themselves are distinct. -/
theorem label_injective (k : ℕ) : Function.Injective (label k) := by
  intro i j h
  apply Finset.singleton_injective
  apply nodeSum_injective k
  simpa using h

def natLabel (k : ℕ) (i : Node k) : ℕ := (label k i).toNat

@[simp] theorem natLabel_cast (k : ℕ) (i : Node k) : (natLabel k i : ℤ) = label k i :=
  Int.toNat_of_nonneg (le_of_lt (label_pos k i))

theorem natLabel_injective (k : ℕ) : Function.Injective (natLabel k) := by
  intro i j h
  apply label_injective k
  simpa only [natLabel_cast] using congrArg (fun a : ℕ => (a : ℤ)) h

/-- The natural-number counterexample family. -/
def sumset (k : ℕ) : Finset ℕ := Finset.univ.image (natLabel k)

def bound (k : ℕ) : ℕ := p k + N k / D k

@[simp] theorem sumset_card (k : ℕ) : (sumset k).card = size k := by
  rw [sumset, Finset.card_image_of_injective _ (natLabel_injective k)]
  exact node_card k

theorem bound_pos (k : ℕ) : 0 < bound k :=
  lt_of_lt_of_le (p_pos k) (Nat.le_add_right _ _)

theorem sumset_subset (k : ℕ) : sumset k ⊆ Finset.Icc 1 (bound k) := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  apply Finset.mem_Icc.mpr
  constructor
  · have hi := label_pos k i
    have he := natLabel_cast k i
    omega
  · have hi := label_bound k i
    have he := natLabel_cast k i
    change natLabel k i ≤ p k + N k / D k
    omega

/-- Subsets of the image family have distinct sums in `ℕ`. -/
theorem sumset_sum_injective (k : ℕ) {s t : Finset ℕ}
    (hs : s ⊆ sumset k) (ht : t ⊆ sumset k) (he : s.sum id = t.sum id) : s = t := by
  classical
  have preimage_exists : ∀ u : Finset ℕ, u ⊆ sumset k →
      ∃ v : Finset (Node k), v.image (natLabel k) = u := by
    intro u hu
    refine ⟨u.preimage (natLabel k) (natLabel_injective k).injOn, ?_⟩
    rw [Finset.image_preimage]
    apply Finset.filter_eq_self.mpr
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hu ha)
    exact ⟨i, hi⟩
  obtain ⟨s', hs'⟩ := preimage_exists s hs
  obtain ⟨t', ht'⟩ := preimage_exists t ht
  have hn : (∑ i ∈ s', natLabel k i) = ∑ i ∈ t', natLabel k i := by
    simpa only [← hs', ← ht', Finset.sum_image (natLabel_injective k).injOn,
      id_eq] using he
  have hz : (∑ i ∈ s', label k i) = ∑ i ∈ t', label k i := by
    simpa only [Nat.cast_sum, natLabel_cast] using
      congrArg (fun a : ℕ => (a : ℤ)) hn
  have he' : s' = t' := nodeSum_injective k hz
  rw [← hs', ← ht', he']

theorem sumset_powerset_injective (k : ℕ) :
    Function.Injective (fun (s : (sumset k).powerset) => s.val.sum id) := by
  intro s t h
  apply Subtype.ext
  exact sumset_sum_injective k (Finset.mem_powerset.mp s.property)
    (Finset.mem_powerset.mp t.property) h

/-- The bound divided by the number of subsets can be made arbitrarily small. -/
theorem exists_small_bound (c : ℝ) (hc : 0 < c) :
    ∃ k, (bound k : ℝ) < c * 2 ^ (sumset k).card := by
  obtain ⟨k, hk⟩ := exists_ratio_small c hc
  refine ⟨k, ?_⟩
  have hn : (0 : ℝ) < N k := by exact_mod_cast N_pos k
  have hb : (bound k : ℝ) = (p k : ℝ) + (N k : ℝ) / (D k : ℝ) := by
    simp only [bound, Nat.cast_add, Nat.cast_div_charZero (D_dvd_N k)]
  have hpow : (2 : ℝ) ^ (sumset k).card = (N k : ℝ) := by
    rw [sumset_card, N_eq_pow_size]
    norm_cast
  rw [hpow, hb]
  exact (div_lt_iff₀ hn).mp hk

end TreeDSS
