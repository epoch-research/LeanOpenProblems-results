import Submission.Chart
import Submission.FarNorm
import Submission.Slab7

/-! # Far endpoint partitions

The small endpoint is in a stage earlier than the last two. Slice by
its stage and dyadic height, then by the stage of the reflected large
endpoint. The lemmas apply also after fixing a key or excluding
unsupported endpoints by shrinking the finite domain `S`.
-/

open Finset Real
open scoped BigOperators
namespace Erdos66.Roll.FarSlices

variable (c : Chart)

/-- The only two possible large endpoint stages. -/
def recent (k : ℕ) : Finset ℕ := {k-1,k}

theorem card_recent (k : ℕ) : (recent k).card ≤ 2 := by
  simpa only [recent, card_singleton, Nat.reduceAdd] using card_insert_le (k-1) ({k} : Finset ℕ)

/-- The slab height is taken relative to the stage base (not relative to `1`). -/
def height (a : ℕ) := (a / c.place (c.stage a)).log2

def admissible (n i : ℕ) := range (min n.log2 (c.slot i).r.log2 + 1)

def start (i h : ℕ) := 2^h * c.place i

def block (S : Finset ℕ) (i : ℕ) := S.filter (fun a => c.stage a = i)

def dyadic (S : Finset ℕ) (i h : ℕ) := (block c S i).filter fun a => height c a = h

def piece (S : Finset ℕ) (n i h j : ℕ) := (dyadic c S i h).filter (fun a => c.stage (n-a) = j)

def segment (S : Finset ℕ) (n i j : ℕ) := (block c S i).filter (fun a => c.stage (n-a) = j)

/-- Absolute endpoints of a slab even when its upper bound exceeds the next place.
Membership constraints on `a` may be much stricter. -/
theorem mem_piece {S : Finset ℕ} {a n i h j : ℕ} (ha : a ∈ piece c S n i h j) :
    a ∈ S ∧ c.stage a = i ∧ height c a = h ∧ c.stage (n-a) = j := by
  simpa only [piece, dyadic, block, mem_filter, and_assoc] using ha

theorem slab_bounds {a i h : ℕ} (ha : 0 < a) (hi : c.stage a = i) (hh : height c a = h) :
    start c i h ≤ a ∧ a < 2 * start c i h ∧ a < c.place (i+1) := by
  subst h; subst i
  set d := c.place (c.stage a)
  have hd : 0 < d := c.place_pos _
  have hd' : 0 < a / d := Nat.div_pos (c.place_stage_le ha) hd
  have h1 := (Nat.le_div_iff_mul_le hd).mp (Nat.log2_self_le hd'.ne')
  have h2 : a / d < 2 ^ ((a / d).log2 + 1) := by
    simpa [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a / d)
  have hl := (Nat.div_lt_iff_lt_mul hd).mp h2
  exact ⟨h1, by simpa [height, start, d, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hl,
    c.lt_place_succ_stage _⟩

theorem span_admissible {n i h : ℕ} (hh : h ∈ admissible c n i) :
    start c i h ≤ c.place (i+1) := by
  have hi : h ≤ (c.slot i).r.log2 := (Nat.le_of_lt_succ (mem_range.mp hh)).trans (min_le_right ..)
  have hp := (Nat.le_log2 (c.slot i).pos.ne').mp hi
  unfold start
  rw [c.place_succ, mul_comm]
  gcongr

/-- Only stages `< k−1` on the left and in `recent k` on the right occur. -/
theorem indices {a n k : ℕ} (hk : 0 < k) (hn : c.stage n = k) (hn' : 0 < n)
    (ha : a ∈ Ico 1 (c.place (k-1))) :
    c.stage a ∈ range (k-1) ∧ height c a ∈ admissible c n (c.stage a) ∧
      c.stage (n-a) ∈ recent k := by
  obtain ⟨ha, ham⟩ := mem_Ico.mp ha
  have hpk := (c.stage_eq_iff hn').mp hn
  have hkp : k-1+1 = k := by omega
  have hm : 2*c.place (k-1) ≤ n := by
    calc
      _ ≤ c.place (k-1) * (c.slot (k-1)).r := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (c.slot (k-1)).hr
      _ = c.place (k-1+1) := (c.place_succ _).symm
      _ = c.place k := by rw [hkp]
      _ ≤ _ := hpk.1
  have han : a < n := by omega
  have hsmall : c.stage a < k-1 :=
    c.strictMono_place.lt_iff_lt.mp ((c.place_stage_le ha).trans_lt ham)
  have hpow := Nat.log2_self_le (Nat.div_pos (c.place_stage_le ha) (c.place_pos _)).ne'
  have hr0 : a / c.place (c.stage a) < (c.slot (c.stage a)).r :=
    (Nat.div_lt_iff_lt_mul (c.place_pos (c.stage a))).mpr
      (by rw [mul_comm]; simpa using c.lt_place_succ_stage a)
  have hd : height c a ≤ min n.log2 (c.slot (c.stage a)).r.log2 := by
    apply le_min
    · exact (Nat.le_log2 hn'.ne').mpr (hpow.trans ((Nat.div_le_self ..).trans han.le))
    · exact (Nat.le_log2 (c.slot (c.stage a)).pos.ne').mpr (hpow.trans hr0.le)
  refine ⟨mem_range.mpr hsmall, mem_range.mpr (Nat.lt_succ_of_le hd), ?_⟩
  have hb : 0 < n-a := by omega
  have hbn : c.stage (n-a) ≤ k := by
    have hl := ((c.place_stage_le hb).trans (Nat.sub_le n a)).trans_lt hpk.2
    exact Nat.le_of_lt_succ (c.strictMono_place.lt_iff_lt.mp hl)
  have hbm : k-1 ≤ c.stage (n-a) := by
    by_contra! hg
    have he := (c.lt_place_succ_stage (n-a)).trans_le
      (c.strictMono_place.monotone (Nat.succ_le_of_lt hg))
    omega
  simp only [recent, mem_insert, mem_singleton]
  omega

/-- Exact mean and star partition into partial stage-pair slabs. -/
theorem sum_pieces {n k : ℕ} (hk : 0 < k) (hn : c.stage n = k) (hn' : 0 < n)
    {S : Finset ℕ} (hS : S ⊆ Ico 1 (c.place (k-1))) (f : ℕ → ℝ) :
    ∑ a ∈ S, f a = ∑ i ∈ range (k-1), ∑ h ∈ admissible c n i, ∑ j ∈ recent k,
      ∑ a ∈ piece c S n i h j, f a := by
  have hi (a) (ha : a ∈ S) := indices c hk hn hn' (hS ha)
  have ei := sum_fiberwise_of_maps_to (t := range (k-1)) (g := c.stage)
    (fun a ha => (hi a ha).1) f
  rw [← ei]
  apply sum_congr rfl; intro i _
  change (∑ a ∈ block c S i, f a) = _
  have he : ∀ a ∈ block c S i, height c a ∈ admissible c n i := by
    intro a ha
    obtain ⟨haS, heq⟩ : a ∈ S ∧ c.stage a = i := mem_filter.mp ha
    rw [← heq]
    exact (hi a haS).2.1
  rw [← sum_fiberwise_of_maps_to he f]
  apply sum_congr rfl; intro h _
  change (∑ a ∈ dyadic c S i h, f a) = _
  have hj : ∀ a ∈ dyadic c S i h, c.stage (n-a) ∈ recent k :=
    fun a ha => (hi a (mem_filter.mp (mem_filter.mp ha).1).1).2.2
  exact (sum_fiberwise_of_maps_to hj f).symm

/-- An old-key section can skip the dyadic split. -/
theorem sum_segments {n k : ℕ} (hk : 0 < k) (hn : c.stage n = k) (hn' : 0 < n)
    {S : Finset ℕ} (hS : S ⊆ Ico 1 (c.place (k-1))) (f : ℕ → ℝ) :
    ∑ a ∈ S, f a = ∑ i ∈ range (k-1), ∑ j ∈ recent k, ∑ a ∈ segment c S n i j, f a := by
  have hi (a) (ha : a ∈ S) := indices c hk hn hn' (hS ha)
  rw [← sum_fiberwise_of_maps_to (fun a ha => (hi a ha).1) f]
  exact sum_congr rfl fun i _ => (sum_fiberwise_of_maps_to (g := fun a => c.stage (n-a))
    (fun a ha => (hi a (mem_filter.mp ha).1).2.2) f).symm

private theorem recent_sum_le {k : ℕ} (f : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ j ∈ recent k, f j ≤ A) : ∑ j ∈ recent k, f j ≤ 2*A := by
  calc
    _ ≤ (recent k).card • A := sum_le_card_nsmul _ _ _ h
    _ = ((recent k).card : ℝ)*A := nsmul_eq_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_recent k) hA

/-- Aggregation of the old-key star. This only needs subpower stage count;
it is harmless to drop a possible square-root reserve saving. -/
theorem aggregateOld {n k : ℕ} (hk : 0 < k) (hn : c.stage n = k) (hn' : 0 < n)
    {S : Finset ℕ} (hS : S ⊆ Ico 1 (c.place (k-1))) {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i ∈ range (k-1), ∀ j ∈ recent k, ∑ a ∈ segment c S n i j, f a ≤ A) :
    ∑ a ∈ S, f a ≤ 2*(k:ℝ)*A := by
  rw [sum_segments c hk hn hn' hS]
  calc
    _ ≤ ∑ _i ∈ range (k-1), 2*A := sum_le_sum fun i hi => recent_sum_le _ hA (h i hi)
    _ = 2*(↑(k-1:ℕ) : ℝ)*A := by simp; ring
    _ ≤ _ := by gcongr; exact_mod_cast Nat.sub_le k 1

/-- Conditional star at a fixed large key. Critically, the number of
*heights* does not contribute to the final prefactor. -/
theorem aggregateNew {n k : ℕ} (hk : 0 < k) (hn : c.stage n = k) (hn' : 0 < n)
    {S : Finset ℕ} (hS : S ⊆ Ico 1 (c.place (k-1))) {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i ∈ range (k-1), ∀ h ∈ admissible c n i, ∀ j ∈ recent k,
      ∑ a ∈ piece c S n i h j, f a ≤ A*Slab7.bracket (c.place i) (c.place (i+1)) h) :
    ∑ a ∈ S, f a ≤ 16*(k:ℝ)*A := by
  rw [sum_pieces c hk hn hn' hS]
  calc
    _ ≤ ∑ _i ∈ range (k-1), 8*(2*A) := by
      refine sum_le_sum fun i hi => Slab7.sum_le_eight_mul (P := (c.place i : ℝ))
        (R := (c.place (i+1) : ℝ)) (by exact_mod_cast c.place_pos i) ?_
        (by positivity) ?_
      · intro h hh
        exact_mod_cast span_admissible c hh
      · intro t ht
        calc
          _ ≤ 2*(A*Slab7.bracket (c.place i) (c.place (i+1)) t) :=
            recent_sum_le _ (mul_nonneg hA (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (h i hi t ht)
          _ = _ := by ring
    _ = 16*(↑(k-1:ℕ) : ℝ)*A := by simp; ring
    _ ≤ _ := by gcongr; exact_mod_cast Nat.sub_le k 1

/-- Aggregate the uniform reserve saving over all partial stage pairs. -/
theorem aggregateMean {n k : ℕ} (hk : 0 < k) (hn : c.stage n = k) (hn' : 0 < n)
    {S : Finset ℕ} (hS : S ⊆ Ico 1 (c.place (k-1))) {f : ℕ → ℝ} {A R : ℝ} (hA : 0 ≤ A)
    (hm : (c.place (k-1):ℝ) ≤ n*Real.exp (-R))
    (hH : ∀ j ∈ recent k, (c.place (c.hi j):ℝ) ≤ n*Real.exp (-R))
    (h : ∀ i ∈ range (k-1), ∀ h ∈ admissible c n i, ∀ j ∈ recent k, ∑ a ∈ piece c S n i h j, f a ≤
      A*√((max (start c i h) (c.place (c.hi j)) : ℕ) / (n:ℝ))) :
    ∑ a ∈ S, f a ≤ (2*(k:ℝ)*(n.log2+1)*A)*Real.exp (-R/2) := by
  rw [sum_pieces c hk hn hn' hS]
  let B := A*Real.exp (-R/2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht (i) (hi : i ∈ range (k-1)) (t) (ht : t ∈ admissible c n i) (j) (hj : j ∈ recent k) :
      ∑ a ∈ piece c S n i t j, f a ≤ B := by
    refine (h i hi t ht j hj).trans (mul_le_mul_of_nonneg_left ?_ hA)
    apply FarNorm.sqrt_ratio_le (by exact_mod_cast hn')
    have hm' : start c i t ≤ c.place (k-1) :=
      (span_admissible c ht).trans (c.strictMono_place.monotone (mem_range.mp hi))
    rw [Nat.cast_max]
    exact max_le ((Nat.cast_le.mpr hm').trans hm) (hH j hj)
  have had (i : ℕ) : (admissible c n i).card ≤ n.log2+1 := by simp [admissible]
  calc
    _ ≤ ∑ _i ∈ range (k-1), (n.log2+1:ℝ)*(2*B) := by
      apply sum_le_sum; intro i hi
      calc
        _ ≤ ∑ _t ∈ admissible c n i, 2*B := sum_le_sum fun t ht' => recent_sum_le _ hB (ht i hi t ht')
        _ = ((admissible c n i).card:ℝ)*(2*B) := by simp
        _ ≤ _ := by gcongr; exact_mod_cast had i
    _ = ((k-1:ℕ):ℝ)*((n.log2+1:ℝ)*(2*B)) := by simp
    _ ≤ (k:ℝ)*((n.log2+1:ℝ)*(2*B)) := by gcongr; exact_mod_cast Nat.sub_le k 1
    _ = _ := by dsimp [B]; ring

end Erdos66.Roll.FarSlices
