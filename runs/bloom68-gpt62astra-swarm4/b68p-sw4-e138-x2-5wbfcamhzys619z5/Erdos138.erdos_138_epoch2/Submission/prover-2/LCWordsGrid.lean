import Submission.LCWordsGeometry
import Submission.LCWordsArrangement

/-! # Uniform affine floor grids and word counts for absolute affine mantissas -/

namespace LogCut

open Finset

/-- Common polynomial envelope for all affine fine-grid floor words. -/
def fineLimit (m l : ℕ) : ℕ := 32*(m+1)*(l+1)^2

def dictBase (m l : ℕ) : ℕ := 128*(m+1)*(l+1)

theorem dictBase_pos (m l : ℕ) : 0 < dictBase m l := by dsimp [dictBase]; positivity

theorem fineLimit_covers (m l : ℕ) :
    m * zoomSize l * (l+1) ≤ fineLimit m l ∧ 2*m*zoomSize l ≤ fineLimit m l ∧
      l+2 ≤ fineLimit m l ∧ m*(l+1) ≤ fineLimit m l := by
  have hK := (zoomSize_bounds l).2
  have h1 := Nat.mul_le_mul_right (l+1) (Nat.mul_le_mul_left m hK)
  have h2 := Nat.mul_le_mul_left (2*m) hK
  dsimp [fineLimit]; constructor
  · apply h1.trans; ring_nf; omega
  · constructor
    · apply h2.trans; ring_nf; omega
    · constructor <;> ring_nf <;> omega

noncomputable def fineTable (m l : ℕ) : Finset (Fin l → ℤ) :=
  (affineFloorDictionary l (fineLimit m l)).choose

theorem fineTable_card (m l : ℕ) : (fineTable m l).card ≤ (dictBase m l)^7 := by
  have h := (affineFloorDictionary l (fineLimit m l)).choose_spec.1
  have h1 : l*(2*fineLimit m l + 1) + 1 ≤ (dictBase m l)^3 := by
    dsimp [fineLimit,dictBase]; ring_nf; omega
  have h3 : 3 ≤ dictBase m l := by dsimp [dictBase]; ring_nf; omega
  calc (fineTable m l).card ≤ 3*(l*(2*fineLimit m l+1)+1)^2 := h
    _ ≤ dictBase m l * ((dictBase m l)^3)^2 := by gcongr
    _ = _ := by ring

private theorem absFloor_le_of_abs_le {x : ℝ} {B : ℕ} (h : |x| ≤ (B : ℝ)) :
    |⌊x⌋| ≤ (B : ℤ) := by
  rw [abs_le] at h ⊢
  exact ⟨Int.le_floor.mpr (by simpa using h.1), Int.floor_le_iff.mpr (by push_cast; linarith [h.2])⟩

theorem offsetFloor_mem {m l : ℕ} (a b c d : ℝ)
    (h : ∀ i : Fin l, |c * slot a b i + d| ≤ fineLimit m l) :
    (fun i : Fin l => ⌊c * slot a b i + d⌋) ∈ fineTable m l := by
  have hh (i : Fin l) : c * slot a b i + d = (c*a+d) + (i.val : ℝ)*(c*b) := by dsimp [slot]; ring
  simp_rw [hh] at h ⊢
  exact (affineFloorDictionary l (fineLimit m l)).choose_spec.2 _ _ (fun i => absFloor_le_of_abs_le (h i))

theorem signedFloors_mem {m l : ℕ} (a b c : ℝ)
    (h : ∀ i : Fin l, |c * slot a b i| ≤ fineLimit m l) :
    (fun i : Fin l => ⌊c * slot a b i⌋) ∈ fineTable m l ∧
      (fun i : Fin l => ⌊-(c * slot a b i)⌋) ∈ fineTable m l := by
  constructor
  · simpa only [add_zero] using offsetFloor_mem a b c 0 (by simpa only [add_zero] using h)
  · simpa only [neg_mul, add_zero] using offsetFloor_mem a b (-c) 0 (by simpa only [neg_mul, add_zero, abs_neg] using h)

theorem floor_abs_eq (x : ℝ) : ⌊|x|⌋ = max ⌊x⌋ ⌊-x⌋ := by
  rcases le_total 0 x with h | h
  · exact (congrArg Int.floor (abs_of_nonneg h)).trans (max_eq_left (Int.floor_mono (neg_le_self h))).symm
  · exact (congrArg Int.floor (abs_of_nonpos h)).trans (max_eq_right (Int.floor_mono (by linarith))).symm

/-- All length-`l` words of the dyadic mantissa of an absolute affine function (no
modulo here), with no size bound on its real coefficients. -/
theorem absMantDictionary {m l : ℕ} (hm : 0 < m) (hl : 0 < l) :
    ∃ S : Finset (Fin l → ℤ), S.card ≤ (dictBase m l)^16 ∧
      ∀ a b : ℝ, (fun i : Fin l => mantbin m |slot a b i|) ∈ S := by
  classical
  let F := fineTable m l
  let D := F ×ˢ (F ×ˢ (univ : Finset (Fin l × Fin m)))
  let dec (p : (Fin l → ℤ) × (Fin l → ℤ) × (Fin l × Fin m)) (i : Fin l) : ℤ :=
    if i = p.2.2.1 then (p.2.2.2.val : ℤ)
    else mantbin m ((max (p.1 i) (p.2.1 i) : ℤ) / (m : ℝ))
  refine ⟨D.image dec, card_image_le.trans ?_, ?_⟩
  · have hF := fineTable_card m l
    have hM : m ≤ dictBase m l := by dsimp [dictBase]; ring_nf; omega
    have hL : l ≤ dictBase m l := by dsimp [dictBase]; ring_nf; omega
    simp only [D,card_product,card_univ,Fintype.card_prod,Fintype.card_fin]
    calc F.card * (F.card * (l*m)) ≤ (dictBase m l)^7 * ((dictBase m l)^7 * (dictBase m l * dictBase m l)) := by gcongr
      _ = _ := by ring
  intro a b
  obtain ⟨e,j,hB,hj⟩ := normalize_affine_slots hl a b
  let c := (m : ℝ)*(2 : ℝ)^e
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hgrid (i : Fin l) : |c*slot a b i| = (m : ℝ)*((2 : ℝ)^e*|slot a b i|) := by
    rw [abs_mul, abs_of_nonneg hc]; exact mul_assoc _ _ _
  have hlim (i : Fin l) : |c*slot a b i| ≤ fineLimit m l := by
    rw [hgrid]
    calc _ ≤ (m : ℝ)*(2*zoomSize l) := mul_le_mul_of_nonneg_left (hB i) (Nat.cast_nonneg m)
      _ ≤ _ := by exact_mod_cast (show m*(2*zoomSize l) ≤ fineLimit m l by rw [← mul_assoc,mul_comm m 2]; exact (fineLimit_covers m l).2.1)
  obtain ⟨hPlus,hMinus⟩ := signedFloors_mem a b c hlim
  let val := mantbin m |slot a b j|
  have hv : 0 ≤ val ∧ val < (m : ℤ) := mantbin_bounds hm (abs_nonneg _)
  let k : Fin m := ⟨val.toNat, by omega⟩
  let p := ((fun i : Fin l => ⌊c*slot a b i⌋), (fun i : Fin l => ⌊-(c*slot a b i)⌋), j, k)
  refine mem_image.mpr ⟨p, mem_product.mpr ⟨hPlus, mem_product.mpr ⟨hMinus,mem_univ _⟩⟩, funext fun i => ?_⟩
  by_cases h : i = j
  · subst i; simpa only [dec,p,if_pos rfl] using Int.toNat_of_nonneg hv.1
  simp only [dec,p,if_neg h, ← floor_abs_eq, hgrid]
  rcases hj i h with hz | hlo
  · simp [hz]
  · rw [mantbin_quantize hm hlo, mantbin_zpow_mul _ _ (abs_nonneg _)]

end LogCut
