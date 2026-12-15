import Submission.Prefix
import Submission.Bits
/-! Sum the lower bounds on information over prefixes, with decreasing weights. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators

variable {K j h l : ℕ} {z : Path} {i : SP} {D : Pref} {P : Finset SP}

/-- Prefixes given by the order on rational moduli. -/
def before (P : Finset SP) : Pref := fun i ↦ P.filter fun k ↦ k.p < i.p

theorem ordered (P : Finset SP) : Chain (before P) P := by
  suffices ∀ S ⊆ P, (∀ i ∈ S, before P i ⊆ S) → Chain (before P) S from
    this P (Subset.refl _) (fun i _ ↦ filter_subset ..)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs hc
    rcases S.eq_empty_or_nonempty with rfl|hn
    · exact .empty
    obtain ⟨i,hi,hmax⟩ := exists_max_image S SP.p hn
    have he : before P i = S.erase i := by
      ext k
      constructor
      · intro hk
        have hl := (mem_filter.mp hk).2
        exact mem_erase.mpr ⟨fun he ↦ by simp [he] at hl,hc _ hi hk⟩
      · intro hk
        obtain ⟨hne,hk⟩ := mem_erase.mp hk
        exact mem_filter.mpr ⟨hs hk,(hmax k hk).lt_of_ne (SP.inj.ne hne)⟩
    have hc' : ∀ k ∈ S.erase i, before P k ⊆ S.erase i := by
      intro k hk a ha
      have hk' := (mem_erase.mp hk).2
      have hl : a.p < i.p := (mem_filter.mp ha).2.trans_le (hmax k hk')
      exact mem_erase.mpr ⟨fun he ↦ by simp [he] at hl,hc _ hk' ha⟩
    have h := ih _ (erase_ssubset hi) ((erase_subset ..).trans hs) hc'
    simpa only [insert_erase hi] using Chain.push h (notMem_erase i S) he

/-- Summation by parts: when every prefix has nonnegative sum, so does any
nonnegatively and decreasingly weighted sum. -/
private theorem abel_chain (hc : Chain D P) (f g : SP → ℝ)
    (ha : ∀ J ⊆ P, Chain D J → 0 ≤ ∑ i ∈ J, f i)
    (hg : ∀ i ∈ P, 0 ≤ g i) (hm : ∀ i ∈ P, ∀ k ∈ D i, g i ≤ g k) :
    0 ≤ ∑ i ∈ P, g i * f i := by
  induction hc generalizing g with
  | empty => simp
  | @push J i hc hi hd ih =>
    have hgi := hg i (mem_insert_self i J)
    have hl := mul_nonneg hgi (ha _ (Subset.refl _) (.push hc hi hd))
    have hh := ih (fun k ↦ g k - g i) (fun S hs ↦ ha S (hs.trans (subset_insert i J)))
      (fun k hk ↦ sub_nonneg.mpr (hm i (mem_insert_self ..) k (hd.symm ▸ hk)))
      (fun k hk a ha ↦ sub_le_sub (hm k (mem_insert_of_mem hk) a ha) le_rfl)
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hh
    rw [sum_insert hi] at hl ⊢
    linarith only [hl,hh]

private theorem difference_le (i : SP) (hj : 10^6 ≤ slot i) (l : ℕ) (z : Path) (D : Pref) :
    ((slot i:ℝ) * E (slot i))⁻¹ * (price l z D i - (4999:ℝ)/10000 * slot i) ≤
      (light (501*slot i/1000) l z D i - 1/2000) / E (slot i) := by
  let b := 501*slot i/1000
  have hl : (501:ℝ) * slot i ≤ 1000*(b:ℝ)+1000 := by
    exact_mod_cast (show 501 * slot i ≤ 1000*b+1000 by dsimp [b]; omega)
  have hu : (b:ℝ) ≤ slot i := by exact_mod_cast (show b ≤ slot i by dsimp [b]; omega)
  have hs : (1000000:ℝ) ≤ slot i := by exact_mod_cast hj
  have hp : 0 < (slot i:ℝ) := by linarith only [hs]
  rw [← div_eq_inv_mul, ← div_div] -- cancel common weight
  apply div_le_div_of_nonneg_right _ (E_nonneg _)
  rw [div_le_iff₀ hp]
  have he := price_le (slot_bounds i).2 b l z D
  change price _ _ _ _ - _ ≤ (light b l z D i - _)*_
  linarith only [hs,hl,he,mul_le_mul_of_nonneg_right hu (light_nn b l z D i)]

theorem many_light (hh : 100 ≤ h) (hK : K ≤ 2^h) (w : Walk K (2^l) z)
    (hp : ∀ i ∈ P, 10^6*h ≤ slot i) (hl : ∑ i ∈ P, slot i ≤ l) :
    0 ≤ ∑ i ∈ P, (light (501*slot i/1000) l z (before P) i - 1/2000) / E (slot i) := by
  let f (i : SP) := price l z (before P) i - (4999:ℝ)/10000 * slot i
  let g (i : SP) := ((slot i:ℝ) * E (slot i))⁻¹
  have ha (J) (hs : J ⊆ P) (hc : Chain (before P) J) : 0 ≤ ∑ i ∈ J, f i := by
    simp only [f, sum_sub_distrib, ← mul_sum]
    exact sub_nonneg.mpr (price_ge hh hK w hc (fun i hi ↦ hp i (hs hi))
      ((sum_le_sum_of_subset hs).trans hl))
  have hm (i) (_ : i ∈ P) (k) (hk : k ∈ before P i) : g i ≤ g k := by
    have hki : slot k ≤ slot i := Nat.log_mono_right (mem_filter.mp hk).2.le
    have hj := hp k (mem_filter.mp hk).1
    have hkp : (0:ℝ) < slot k := Nat.cast_pos.mpr (by omega)
    exact inv_anti₀ (mul_pos hkp (E_pos _)) (mul_le_mul (Nat.cast_le.mpr hki)
      (E_le.mpr (Int.ofNat_le.mpr hki)) (E_nonneg _) (Nat.cast_nonneg _))
  refine le_trans (abel_chain (ordered P) f g ha (by intros; unfold g; positivity) hm) ?_
  exact sum_le_sum fun i hi ↦ difference_le _ (by have := hp i hi; omega) l z (before P)
end Moat.Start
