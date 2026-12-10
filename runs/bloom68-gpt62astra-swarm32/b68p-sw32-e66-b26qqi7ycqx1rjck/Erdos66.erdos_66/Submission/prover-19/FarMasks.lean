import Submission.FarChart
import Submission.FarLocal7
import Submission.FarProducts
import Submission.FiberDigits

/-! # Mixed-radix masks for the far-endpoint bounds
A free endpoint at an active slot uses the entire support, and a fixed key one fixed label.
At a passive slot the corresponding sets are the whole radix and a singleton respectively.
The estimates below only charge the exceptional cost on the union of the active lists. -/

open Finset Real
open scoped BigOperators
namespace Erdos66.Roll.FarCounts
open FarLocal FarProducts FarDigits
noncomputable section
abbrev rad (c : Chart) (l : ℕ) : ℕ := (c.slot l).r
abbrev root (c : Chart) (l : ℕ) : ℝ := D (rad c) l
abbrev sat (c : Chart) (i : ℕ) : ℝ := mass (root c) (c.active i)
abbrev cost (c : Chart) (K : ℝ) (i j : ℕ) := K ^ ((c.active i ∪ c.active j).card+1)

variable (c : Chart)
lemma active_sub (i : ℕ) : c.active i ⊆ range (c.hi i) :=
  fun _ h => mem_range.mpr (mem_Ico.mp h).2
lemma active_sub_range (i : ℕ) : c.active i ⊆ range i :=
  (active_sub c i).trans (range_subset_range.mpr (c.hhi i))
lemma mass_nn (T : Finset ℕ) : 0 ≤ mass (root c) T := prod_nonneg fun _ _ => sqrt_nonneg _
lemma root_one (l : ℕ) : 1 ≤ root c l := one_le_D (rad c) (fun i => (c.slot i).pos) l
lemma sq_root (l : ℕ) : root c l * root c l = (rad c l:ℝ) := mul_self_sqrt (Nat.cast_nonneg _)
lemma sqrt_place (i : ℕ) : ∏ l ∈ range i, root c l = √(c.place i : ℝ) :=
  prod_D_range (rad c) i

/-- Local digit set for a free endpoint with a positive chance of being chosen. -/
def free (i l : ℕ) : Finset ℕ := if l∈c.active i then live (c.slot l) else range (rad c l)
/-- Physical passive digit for the fixed key. -/
def passive (u : Key) (l : ℕ) := if l<c.lo u.i then c.digit u.bot l
  else c.digit (c.place (c.hi u.i)*u.top) l
/-- Local digit set after the key is prescribed. -/
def fixed (u : Key) (l : ℕ) := if l∈c.active u.i then tag (c.slot l) (u.labels l)
  else {passive c u l}

lemma free_mem {a i} (ha : c.validAt i a) (l : ℕ) : c.digit a l ∈ free c i l := by
  by_cases hl : l ∈ c.active i
  · exact (by rw [free,if_pos hl]; exact mem_filter.mpr ⟨mem_range.mpr (c.digit_lt a l), ha l hl⟩)
  · simpa [free,hl] using c.digit_lt a l

lemma fixed_mem {u a} (ha : c.inFiber u a) (l : ℕ) : c.digit a l ∈ fixed c u l := by
  have hf := c.fiberAllows_of_mem ha l
  by_cases hl : l∈c.active u.i
  · obtain ⟨hlo,hhi⟩ := mem_Ico.mp hl
    simpa [fixed,hl,tag,c.digit_lt,Chart.fiberAllows,hlo.not_gt,hhi] using hf
  · by_cases hlo : l < c.lo u.i
    · simpa [fixed,hl,passive,hlo,Chart.fiberAllows] using hf
    · have hhi : ¬l < c.hi u.i := fun hhi => hl (mem_Ico.mpr ⟨le_of_not_gt hlo,hhi⟩)
      simpa [fixed,hl,passive,hlo,hhi,Chart.fiberAllows] using hf

/-- Translate any digit constraint on the right of a full finite slab to a bound on a
reflected interval. Contains no hypothesis on upper digits beyond position `m`. -/
lemma slab (m n t : ℕ) (S : Finset ℕ) (L R : ℕ → Finset ℕ) (U : ℕ → ℝ) (B : ℝ)
    (hu : ∀ l < m, ∀ z : ℤ, (hits (rad c l) (L l) (R l) z : ℝ) ≤ U l)
    (hb : ∀z, (partialCount (rad c m) (R m) z t : ℝ) ≤ B)
    (hst : ∀a∈S, a < t*c.place m) (han : ∀a∈S, a≤n)
    (hL : ∀a∈S,∀ l < m,c.digit a l∈L l) (hR : ∀a∈S,∀ l ≤ m,c.digit (n-a) l∈R l) :
    (S.card : ℝ) ≤ (∏ l∈range m,U l)*B := by
  classical
  apply slab_card_le (rad c) (fun l => (c.slot l).pos) L R m n t U B hu
    (fun _ b => (b%(rad c m:ℤ)).toNat∈R m) hb S hst han
  · exact fun a ha l hl => ⟨hL a ha l hl,hR a ha l hl.le⟩
  · intro a ha
    have h := hR a ha m le_rfl
    simp only [← Int.natCast_emod,Int.toNat_natCast]
    exact h

/-- Extend a verified local cap to a common upper cost across participating slots. -/
lemma caps_mono {s : Roll.Slot} {A B : ℝ} (h : Caps s A) (hAB : A≤B) : Caps s B where
  ge_two := h.ge_two.trans hAB
  card_live := h.card_live.trans (mul_le_mul_of_nonneg_right hAB (Nat.cast_nonneg _))
  live_live z := (h.live_live z).trans hAB
  live_tag z v := (h.live_tag z v).trans hAB
  tag_live z v := (h.tag_live z v).trans hAB
  card_tag v := (h.card_tag v).trans (mul_le_mul_of_nonneg_right hAB (sqrt_nonneg _))
  partial_live z t ht := (h.partial_live z t ht).trans (mul_le_mul_of_nonneg_right hAB (sqrt_nonneg _))
  partial_tag z v t := (h.partial_tag z v t).trans (mul_le_mul_of_nonneg_right hAB (by positivity))

/-- Cost before normalizing the low digits, with both endpoints free, assuming their support. -/
def meanU (i j : ℕ) (K : ℝ) (l : ℕ) : ℝ :=
  if l∈c.active i then if l∈c.active j then K else (live (c.slot l)).card
  else if l∈c.active j then (live (c.slot l)).card else rad c l

lemma meanU_nn {i j l} {K : ℝ} (hK : 0 ≤ K) : 0 ≤ meanU c i j K l := by
  unfold meanU; split_ifs <;> first | exact hK | exact Nat.cast_nonneg _

lemma mean_local (i j l : ℕ) {K : ℝ} (h : Caps (c.slot l) K) (z : ℤ) :
    (hits (rad c l) (free c i l) (free c j l) z : ℝ) ≤ meanU c i j K l := by
  by_cases hi : l∈c.active i <;> by_cases hj : l∈c.active j <;>
    simp only [free,meanU,hi,hj,if_true,if_false]
  · exact h.live_live z
  · exact_mod_cast cyclicHits_le_left ..
  · exact_mod_cast cyclicHits_le_right ..
  · exact_mod_cast cyclicHits_le_radix ..

lemma mean_norm (i j l : ℕ) {K : ℝ} (h : Caps (c.slot l) K) :
    on (c.active i) (root c) l * on (c.active j) (root c) l * meanU c i j K l ≤
    (if l∈c.active i ∪ c.active j then K else 1) * (rad c l:ℝ) := by
  by_cases hi : l∈c.active i <;> by_cases hj : l∈c.active j <;>
    simp [FarProducts.on,meanU,hi,hj,sq_root,mul_comm (rad c l:ℝ) K] <;> exact h.card_live

/-- Cost before normalizing the low digits of the endpoints when one key is prescribed. -/
def starU (i : ℕ) (v : Key) (K : ℝ) (l : ℕ) : ℝ :=
  if l∈c.active v.i then if l∈c.active i then K else (tag (c.slot l) (v.labels l)).card
  else 1

lemma starU_nn {i v l} {K : ℝ} (hK : 0 ≤ K) : 0 ≤ starU c i v K l := by
  unfold starU; split_ifs <;> first | exact hK | exact Nat.cast_nonneg _ | norm_num

lemma new_local (i l : ℕ) (v : Key) {K : ℝ} (h : Caps (c.slot l) K) (z : ℤ) :
    (hits (rad c l) (free c i l) (fixed c v l) z : ℝ) ≤ starU c i v K l := by
  by_cases hv : l∈c.active v.i <;> by_cases hi : l∈c.active i <;>
    simp only [free,fixed,starU,hi,hv,if_true,if_false]
  · exact h.live_tag z _
  · exact_mod_cast cyclicHits_le_right ..
  all_goals exact_mod_cast (cyclicHits_le_right ..).trans (le_of_eq (card_singleton _))

lemma old_local (i l : ℕ) (v : Key) {K : ℝ} (h : Caps (c.slot l) K) (z : ℤ) :
    (hits (rad c l) (fixed c v l) (free c i l) z : ℝ) ≤ starU c i v K l := by
  by_cases hv : l∈c.active v.i <;> by_cases hi : l∈c.active i <;>
    simp only [free,fixed,starU,hi,hv,if_true,if_false]
  · exact h.tag_live z _
  · exact_mod_cast cyclicHits_le_left ..
  all_goals exact_mod_cast (cyclicHits_le_left ..).trans (le_of_eq (card_singleton _))

lemma star_norm (i l : ℕ) (v : Key) {K : ℝ} (h : Caps (c.slot l) K) :
    on (c.active i) (root c) l * starU c i v K l ≤
    (if l ∈ c.active i ∪ c.active v.i then K else 1) * root c l := by
  by_cases hv : l∈c.active v.i <;> by_cases hi : l∈c.active i <;>
    simp [on,starU,hi,hv,mul_comm (root c l) K, root_one]
  · exact h.card_tag _
  exact le_mul_of_one_le_left (sqrt_nonneg _) (le_trans (by norm_num) h.ge_two)

/-- If a passive upper digit is fixed, an interval of `2t ≤ 2q` includes at most two
copies. This is the fixed-key substitute for a partial section of the parabolas. -/
lemma passive_partial {q t : ℕ} (hq : 0<q) (ht : t≤q) (d : ℕ) (z : ℤ) :
    partialCount q {d} z (2*t) ≤ 2 := by
  calc
    _ ≤ (range 2).card := by
      apply card_le_card_of_injOn (fun i : ℕ => i / q)
      · intro i hi
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
          ((mem_range.mp (mem_filter.mp hi).1).trans_le (Nat.mul_le_mul_left 2 ht)))
      · intro i hi j hj e
        have ei : ((z-i) % (q:ℤ)).toNat = d := mem_singleton.mp (mem_filter.mp hi).2
        have ej : ((z-j) % (q:ℤ)).toNat = d := mem_singleton.mp (mem_filter.mp hj).2
        have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
        have en : z-(i:ℤ) ≡ z-(j:ℤ) [ZMOD q] := by
          change (z-i) % (q:ℤ) = (z-j) % (q:ℤ)
          have := Int.emod_nonneg (z-i) hq'; have := Int.emod_nonneg (z-j) hq'; omega
        have em : i % q = j % q := Int.natCast_modEq_iff.mp (by
          simpa using (Int.ModEq.refl z).sub en)
        exact (Nat.mod_add_div i q).symm.trans <|
          (congrArg₂ (·+·) em (congrArg (q*·) e)).trans (Nat.mod_add_div j q)
    _ = 2 := card_range _

lemma partial_free (j i t : ℕ) {K : ℝ} (h : Caps (c.slot i) K) (htr : t≤rad c i) (z : ℤ) :
    (partialCount (rad c i) (free c j i) z (2*t) : ℝ) ≤
      if i∈c.active j then K*√(t:ℝ) else 2*(t:ℝ) := by
  by_cases hi : i∈c.active j
  · simpa [free,hi] using h.partial_live z t htr
  · simp only [free,hi,if_false]
    exact_mod_cast (Finset.card_filter_le ..).trans (le_of_eq (Finset.card_range (2*t)))

lemma partial_fixed (v : Key) (i t : ℕ) {K : ℝ} (h : Caps (c.slot i) K)
    (htr : t≤rad c i) (z : ℤ) :
    (partialCount (rad c i) (fixed c v i) z (2*t) : ℝ) ≤ K*(1+(t:ℝ)/root c i) := by
  by_cases hi : i∈c.active v.i
  · simpa [fixed,hi,root,D] using h.partial_tag z (v.labels i) t
  · rw [fixed,if_neg hi]
    have htwo : (partialCount (rad c i) {passive c v i} z (2*t):ℝ) ≤ 2 :=
      by exact_mod_cast passive_partial (c.slot i).pos htr _ z
    exact htwo.trans (h.ge_two.trans (le_mul_of_one_le_right (by linarith [h.ge_two])
      (by rw [le_add_iff_nonneg_right]; exact div_nonneg (Nat.cast_nonneg t) (sqrt_nonneg _))))

end
end Erdos66.Roll.FarCounts
