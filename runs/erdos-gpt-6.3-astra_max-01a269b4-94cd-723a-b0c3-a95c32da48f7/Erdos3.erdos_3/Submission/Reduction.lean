import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of Erdős 3 to finite extremal densities

We use powers of four as scales. In the reverse direction this allows us to
translate one extremizer at *each* scale, with sufficiently large gaps to
preclude progressions meeting multiple scales.
-/

namespace Erdos3

open Set.IsAPOfLengthFree

/-- A nonconstant progression in the natural numbers, expressed using its terms. -/
def Run (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

theorem run_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    Run A k ↔ ∃ S ⊆ A, S.IsAPOfLength k := by
  constructor
  · rintro ⟨a, d, hd, h⟩
    let f := fun i : ℕ ↦ a + i * d
    have hinj : Function.Injective f := by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    refine ⟨↑((Finset.range k).image f), ?_, a, d, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact h i (Finset.mem_range.mp hi)
    · simp [Finset.card_image_of_injective _ hinj]
    · ext x
      simp [f, eq_comm]
  · rintro ⟨S, hSA, a, d, hc, rfl⟩
    have hd : 0 < d := by
      by_contra! hd
      obtain rfl := Nat.eq_zero_of_le_zero hd
      have h0 : ∃ i : ℕ, i < k := ⟨0, by omega⟩
      have : k = 1 := by simpa [h0, eq_comm] using hc.symm
      omega
    refine ⟨a, d, hd, fun i hi ↦ hSA ?_⟩
    exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩

theorem free_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ Run A k := by
  rw [run_iff hk]
  have hk' : (1 : ℕ∞) < k := by exact_mod_cast hk
  exact ⟨fun h ⟨S, hS, hAP⟩ ↦ hk'.not_ge (h S hS hAP),
    fun h S hS hAP ↦ (h ⟨S, hS, hAP⟩).elim⟩

private theorem sizes_bdd (k N : ℕ) :
    BddAbove {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
        (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨(Finset.Icc 1 N).card, ?_⟩
  rintro _ ⟨S, hS, _, rfl⟩
  exact Finset.card_le_card hS

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ maxCard k N :=
  le_csSup (sizes_bdd k N) ⟨S, hS, hf, rfl⟩

theorem exists_maxCard {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = maxCard k N := by
  have hf : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    rw [free_iff hk]
    rintro ⟨a, d, _, h⟩
    exact Finset.notMem_empty _ (h 0 (by omega))
  have hex : Set.Nonempty {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} := ⟨0, ∅, Finset.empty_subset _, hf, rfl⟩
  have h := Nat.sSup_mem hex (sizes_bdd k N)
  obtain ⟨S, hS, hfS, hc⟩ := h
  exact ⟨S, hS, hfS, hc⟩

/-- The largest progression-free density at scale `4^n`. -/
noncomputable def extremal (k n : ℕ) : ℝ := (maxCard k (4^n) : ℝ) / 4^n

theorem extremal_nonneg (k n : ℕ) : 0 ≤ extremal k n := by
  unfold extremal
  positivity

private theorem reciprocal_bound {A : Set ℕ} {k n : ℕ} (hf : A.IsAPOfLengthFree k)
    {s : Finset ℕ} (hs : ∀ i ∈ s, i ∈ A ∧ i ≠ 0 ∧ Nat.log 4 i = n) :
    ∑ i ∈ s, (1 : ℝ) / i ≤ 4 * extremal k (n+1) := by
  have hI : s ⊆ Finset.Icc 1 (4^(n+1)) := by
    intro i h
    obtain ⟨_, hi, rfl⟩ := hs i h
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi,
      (Nat.lt_pow_succ_log_self (by decide : 1 < 4) i).le⟩
  have hsA : (s : Set ℕ) ⊆ A := fun i h ↦ (hs i h).1
  have hb := card_le_maxCard hI (k := k) (fun t ht ↦ hf t (ht.trans hsA))
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) / 4^n := by
      apply Finset.sum_le_sum
      intro i h
      obtain ⟨_, hi, rfl⟩ := hs i h
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_log_le_self 4 hi)
    _ = (s.card : ℝ) / 4^n := by simp [div_eq_mul_inv]
    _ ≤ (maxCard k (4^(n+1)) : ℝ) / 4^n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
    _ = _ := by unfold extremal; rw [pow_succ (4 : ℝ)]; field_simp

/-- Summability of the extremal densities rules out a counterexample of length `k`. -/
theorem summable_of_free {A : Set ℕ} {k : ℕ} (hf : A.IsAPOfLengthFree k)
    (hd : Summable (extremal k)) : Summable fun a : A ↦ 1 / (a : ℝ) := by
  classical
  let f (i : ℕ) : ℝ := 1 / i
  have hd' : Summable fun n ↦ 4 * extremal k (n+1) :=
    ((summable_nat_add_iff 1).mpr hd).mul_left 4
  apply (summable_subtype_iff_indicator (s := A) (f := f)).mpr
  apply summable_of_sum_le (c := ∑' n, 4 * extremal k (n+1))
  · intro i
    exact Set.indicator_nonneg (fun i _ ↦ by unfold f; positivity) _
  intro s
  let t := s.filter fun i ↦ i ∈ A ∧ i ≠ 0
  have he : ∑ i ∈ s, A.indicator f i = ∑ i ∈ t, f i := by
    calc
      _ = ∑ i ∈ t, A.indicator f i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hn
        by_cases h : i ∈ A
        · have hi0 : i = 0 := by by_contra h0; exact hn (Finset.mem_filter.mpr ⟨hi, h, h0⟩)
          rw [Set.indicator_of_mem h]; simp [f, hi0]
        · exact Set.indicator_of_notMem h f
      _ = _ := Finset.sum_congr rfl (fun _ h ↦ Set.indicator_of_mem (Finset.mem_filter.mp h).2.1 _)
  have hm : ∀ i ∈ t, Nat.log 4 i ∈ t.image (Nat.log 4) := fun _ hi ↦ Finset.mem_image_of_mem _ hi
  rw [he, ← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans (Finset.sum_le_sum (g := fun n ↦ 4 * extremal k (n+1)) ?_)
    (hd'.sum_le_tsum _ (fun n _ ↦ mul_nonneg (by norm_num) (extremal_nonneg _ _)))
  intro n _
  apply reciprocal_bound hf
  intro i hi
  obtain ⟨ht, hn⟩ := Finset.mem_filter.mp hi
  exact ⟨(Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2, hn⟩

theorem of_summable_extremal (h : ∀ k : ℕ, 3 ≤ k → Summable (extremal k)) :
    ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  intro A ha
  rw [Filter.frequently_atTop]
  intro b
  let k := max 3 b
  have hk : 3 ≤ k := le_max_left _ _
  refine ⟨k, le_max_right _ _, ?_⟩
  rw [← run_iff (by omega : 1 < k)]
  by_contra hf
  exact ha (summable_of_free ((free_iff (by omega : 1 < k)).mpr hf) (h k hk))

private def shiftBlocks (B : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ :=
  (B n).image fun b ↦ 2 * 4^n + b

variable {B : ℕ → Finset ℕ}

private theorem block_bounds (hB : ∀ n, B n ⊆ Finset.Icc 1 (4^n))
    {n a : ℕ} (ha : a ∈ shiftBlocks B n) :
    2 * 4^n < a ∧ a ≤ 3 * 4^n := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB _ ht)
  omega

private theorem block_order (hB : ∀ n, B n ⊆ Finset.Icc 1 (4^n))
    {n m a b : ℕ} (ha : a ∈ shiftBlocks B n) (hb : b ∈ shiftBlocks B m)
    (hab : a ≤ b) : n ≤ m := by
  by_contra! h
  have hd := Nat.pow_le_pow_right (by decide : 4 > 0) (show m+1 ≤ n from h)
  rw [pow_succ] at hd
  have := block_bounds hB ha
  have := block_bounds hB hb
  omega

private theorem block_same (hB : ∀ n, B n ⊆ Finset.Icc 1 (4^n))
    {n m l a b c : ℕ} (ha : a ∈ shiftBlocks B n) (hb : b ∈ shiftBlocks B m)
    (hc : c ∈ shiftBlocks B l) (hab : a ≤ b) (hbc : b ≤ c) (hap : a + c = 2 * b) :
    n = m ∧ m = l := by
  have hnm := block_order hB ha hb hab
  have hml := block_order hB hb hc hbc
  have := block_bounds hB ha
  have := block_bounds hB hb
  have := block_bounds hB hc
  have h : m = l := by
    by_contra hn
    have hd := Nat.pow_le_pow_right (by decide : 4 > 0) (show m+1 ≤ l by omega)
    rw [pow_succ] at hd
    omega
  subst l
  refine ⟨?_, rfl⟩
  by_contra hn
  have hd := Nat.pow_le_pow_right (by decide : 4 > 0) (show n+1 ≤ m by omega)
  rw [pow_succ] at hd
  omega

private theorem union_free (hB : ∀ n, B n ⊆ Finset.Icc 1 (4^n))
    {k : ℕ} (hk : 3 ≤ k) (hr : ∀ n, ¬ Run (B n : Set ℕ) k) :
    ¬ Run {a | ∃ n, a ∈ shiftBlocks B n} k := by
  rintro ⟨a, d, hd, h⟩
  let f (i : ℕ) := a + i * d
  change ∀ i < k, ∃ n, f i ∈ shiftBlocks B n at h
  obtain ⟨n, hn⟩ := h 0 (by omega)
  have step (i : ℕ) {u v w : ℕ}
      (hu : f i ∈ shiftBlocks B u) (hv : f (i+1) ∈ shiftBlocks B v)
      (hw : f (i+2) ∈ shiftBlocks B w) : u = v ∧ v = w := by
    apply block_same hB hu hv hw <;> unfold f <;> simp only [Nat.add_mul, Nat.one_mul] <;> omega
  have hall (i : ℕ) (hi : i < k) : f i ∈ shiftBlocks B n := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      have hl := ih (by omega)
      obtain ⟨m, hm⟩ := h (i+1) hi
      have he : n = m := by
        cases i with
        | zero =>
          obtain ⟨_, h2⟩ := h 2 (by omega)
          exact (step 0 hn hm h2).1
        | succ i =>
          obtain ⟨_, h0⟩ := h i (by omega)
          exact (step i h0 hl hm).2
      exact he.symm ▸ hm
  refine hr n ⟨a - 2 * 4^n, d, hd, ?_⟩
  have ha := (block_bounds hB hn).1
  simp [f] at ha
  intro i hi
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp (hall i hi)
  dsimp [f] at he
  have : a - 2 * 4^n + i * d = t := by omega
  exact this.symm ▸ ht

private theorem summable_of_blocks (hB : ∀ n, B n ⊆ Finset.Icc 1 (4^n))
    (hs : Summable fun a : {a | ∃ n, a ∈ shiftBlocks B n} ↦ 1 / (a : ℝ)) :
    Summable fun n ↦ ((B n).card : ℝ) / 4^n := by
  classical
  let A := {a | ∃ n, a ∈ shiftBlocks B n}
  let f (a : ℕ) : ℝ := 1 / a
  have ht := (summable_subtype_iff_indicator (s := A) (f := f)).mp hs
  apply summable_of_sum_le (c := 3 * ∑' a, A.indicator f a) (by intro; dsimp; positivity)
  intro s
  have hdisj : (s : Set ℕ).PairwiseDisjoint (shiftBlocks B) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    exact hij ((block_order hB hai haj le_rfl).antisymm (block_order hB haj hai le_rfl))
  have hnonneg (a : ℕ) : 0 ≤ A.indicator f a :=
    Set.indicator_nonneg (fun _ _ ↦ by unfold f; positivity) _
  calc
    _ ≤ ∑ n ∈ s, ∑ a ∈ shiftBlocks B n, 3 * A.indicator f a := by
      apply Finset.sum_le_sum
      intro n _
      have hinj : Function.Injective (fun t : ℕ ↦ 2 * 4^n + t) := fun _ _ h ↦ Nat.add_left_cancel h
      have hc : (shiftBlocks B n).card = (B n).card := Finset.card_image_of_injective _ hinj
      calc
        _ = ∑ _i ∈ shiftBlocks B n, 1 / (4:ℝ)^n := by simp [hc, div_eq_mul_inv]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro a ha
          have h0 : a ∈ A := ⟨n, ha⟩
          rw [Set.indicator_of_mem h0]
          unfold f
          obtain ⟨hl, hu⟩ := block_bounds hB ha
          have ha' : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hle : (a : ℝ) ≤ 3 * 4^n := by exact_mod_cast hu
          field_simp
          simpa [mul_comm] using hle
    _ ≤ _ := by
      rw [← Finset.sum_biUnion hdisj, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun a _ ↦ hnonneg a)) (by norm_num)

theorem summable_extremal_of (h : ∀ A : Set ℕ,
    (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
    ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) :
    ∀ k : ℕ, 3 ≤ k → Summable (extremal k) := by
  intro k hk
  have hk' : 1 < k := by omega
  choose B hB hf hc using fun n : ℕ ↦ exists_maxCard hk' (4^n)
  have hn := union_free hB hk (fun n ↦ (free_iff hk').mp (hf n))
  let A := {a | ∃ n, a ∈ shiftBlocks B n}
  have hs : Summable fun a : A ↦ 1 / (a : ℝ) := by
    by_contra hns
    obtain ⟨l, hkl, hl⟩ := Filter.frequently_atTop.mp (h A hns) k
    obtain ⟨a, d, hd, hrun⟩ := (run_iff (by omega : 1 < l)).mpr hl
    exact hn ⟨a, d, hd, fun i hi ↦ hrun i (hi.trans_le hkl)⟩
  exact (summable_of_blocks hB hs).congr (fun n ↦ by rw [hc]; rfl)

theorem extremal_criterion :
    (∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k) ↔
    ∀ k : ℕ, 3 ≤ k → Summable (extremal k) :=
  ⟨summable_extremal_of, of_summable_extremal⟩

/-- A record for the density times the square of the logarithmic scale. -/
def RecordAt (k n : ℕ) : Prop :=
  4^n < (n+1)^2 * maxCard k (4^n) ∧
  ∀ m ≤ n, (m+1)^2 * maxCard k (4^m) * 4^n ≤ (n+1)^2 * maxCard k (4^n) * 4^m

theorem large_records {k : ℕ} (hd : ¬ Summable (extremal k)) (b : ℕ) :
    ∃ n : ℕ, b < n ∧ RecordAt k n := by
  let s := fun i : ℕ ↦ ((i+1 : ℕ) : ℝ)^2 * extremal k i
  have hu : ¬ BddAbove (Set.range s) := by
    rintro ⟨c, hc⟩
    have ht : Summable (fun n : ℕ ↦ 1 / ((n+1 : ℕ) : ℝ)^2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    refine hd (.of_nonneg_of_le (extremal_nonneg k) ?_ (ht.mul_left c))
    intro n
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
    exact hc (Set.mem_range_self n)
  have ne (j : ℕ) : (Finset.range (j+1)).Nonempty := ⟨j, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image _ s (ne b)
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp hu (max 1 (s m))
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ s (ne j)
  have hsn := hj.trans_le (hmax _ (Finset.mem_range.mpr (show j < j+1 by omega)))
  rw [max_lt_iff] at hsn
  refine ⟨n, ?_, ?_, ?_⟩
  · exact lt_of_not_ge fun hn' ↦ hsn.2.not_ge (hm n (Finset.mem_range.mpr (by omega)))
  · have h := hsn.1
    dsimp [s, extremal] at h
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity), one_mul] at h
    exact_mod_cast h
  · intro i hi
    have h := hmax i (Finset.mem_range.mpr (lt_of_le_of_lt hi (Finset.mem_range.mp hn)))
    dsimp [s, extremal] at h
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h
    exact_mod_cast h

theorem of_bounded_records (h : ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, ∀ n > b, ¬ RecordAt k n) :
    ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
      ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, S.IsAPOfLength k := by
  apply of_summable_extremal
  intro k hk
  obtain ⟨b, hb⟩ := h k hk
  by_contra hd
  obtain ⟨n, hn, hrec⟩ := large_records hd b
  exact hb n hn hrec

end Erdos3
