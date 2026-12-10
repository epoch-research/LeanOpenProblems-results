import Mathlib

/-! A polynomial-size catalogue of floor-affine words, including boundary ties.
After separating off integer intercept/slope, changes of feasibility occur at
rational slopes with numerator and denominator bounded in terms of word length. -/
namespace Erdos138.Tag
open Finset
noncomputable section

private def cutInts (k : ℕ) : Finset ℤ := Icc (-((k:ℤ)+2)) ((k:ℤ)+2)
private def cuts (k : ℕ) : Finset ℝ :=
  ((cutInts k) ×ˢ (cutInts k)).image fun p => (p.1 : ℝ)/(p.2 : ℝ)
private def angles (k : ℕ) : Finset ℝ :=
  ((cuts k) ×ˢ (cuts k)).image fun p => (p.1 + p.2)/2

private theorem cut_mem {k : ℕ} {a d : ℤ} (ha : a ∈ cutInts k) (hd : d ∈ cutInts k) :
    (a:ℝ)/(d:ℝ) ∈ cuts k :=
  mem_image.mpr ⟨(a,d), mem_product.mpr ⟨ha,hd⟩,rfl⟩

private theorem select_angle {k : ℕ} (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ z ∈ angles k, (∀ a ∈ cuts k, a < v → a < z) ∧ (∀ a ∈ cuts k, v < a → z < a) := by
  classical
  let L := (cuts k).filter fun a => a < v
  let U := (cuts k).filter fun a => v < a
  have h1 : (1:ℤ) ∈ cutInts k := by simp only [cutInts,mem_Icc]; omega
  have hm2 : (-2:ℤ) ∈ cutInts k := by simp only [cutInts,mem_Icc]; omega
  have h2 : (2:ℤ) ∈ cutInts k := by simp only [cutInts,mem_Icc]; omega
  have hL : L.Nonempty := ⟨-2, mem_filter.mpr ⟨by simpa using cut_mem hm2 h1, by linarith⟩⟩
  have hU : U.Nonempty := ⟨2, mem_filter.mpr ⟨by simpa using cut_mem h2 h1, by linarith⟩⟩
  let l := L.max' hL
  let u := U.min' hU
  have hl : l ∈ cuts k ∧ l < v := mem_filter.mp (L.max'_mem hL)
  have hu : u ∈ cuts k ∧ v < u := mem_filter.mp (U.min'_mem hU)
  refine ⟨(l+u)/2, mem_image.mpr ⟨(l,u),mem_product.mpr ⟨hl.1,hu.1⟩,rfl⟩, ?_, ?_⟩
  · intro a ha hav
    have h : a ≤ l := L.le_max' a (mem_filter.mpr ⟨ha,hav⟩)
    linarith [hl.2,hu.2]
  · intro a ha hva
    have h : u ≤ a := U.min'_le a (mem_filter.mpr ⟨ha,hva⟩)
    linarith [hl.2,hu.2]

private theorem residual_rep {k : ℕ} (hk : 0 < k) (x y : ℝ)
    (hx : 0 ≤ x) (hx' : x < 1) (hy : 0 ≤ y) (hy' : y < 1) :
    ∃ z ∈ angles k, ∃ j f : ℤ, j ∈ Icc (0:ℤ) k ∧ f ∈ Icc (0:ℤ) k ∧
      ∀ i : Fin k, ⌊x + i.val*y⌋ = ⌊(f:ℝ) + ((i.val:ℝ) - j)*z⌋ := by
  classical
  let w (i : Fin k) : ℤ := ⌊x + i.val*y⌋
  have h0 (i : Fin k) : 0 ≤ w i := (Int.floor_nonneg).mpr (by positivity)
  have hK (i : Fin k) : w i ≤ k := by
    have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
    have h : w i < (k:ℤ)+1 := Int.floor_lt.mpr (by push_cast; nlinarith [mul_nonneg (show (0:ℝ) ≤ i.val by positivity) (sub_nonneg.mpr hy'.le)])
    omega
  obtain ⟨z,hz,hbelow,habove⟩ := select_angle (k:=k) y hy hy'
  have strip (i j : Fin k) : (w i:ℝ) - i.val*z < (w j:ℝ) + 1 - j.val*z := by
    let a : ℤ := w i - w j - 1
    let d : ℤ := (i.val:ℤ) - j.val
    have ha : a ∈ cutInts k := by
      simp only [cutInts,mem_Icc,a]; have := h0 i; have := h0 j; have := hK i; have := hK j; omega
    have hd : d ∈ cutInts k := by
      simp only [cutInts,mem_Icc,d]; have := i.isLt; have := j.isLt; omega
    have hc := cut_mem ha hd
    have had : (a:ℝ) < y * (d:ℝ) := by
      have hli : (w i:ℝ) ≤ x + i.val*y := Int.floor_le _
      have huj : x + j.val*y < (w j:ℝ)+1 := Int.lt_floor_add_one _
      dsimp [a,d]; push_cast; nlinarith
    have had' : (a:ℝ) < z * (d:ℝ) := by
      rcases lt_trichotomy (0:ℝ) (d:ℝ) with hp|he|hn
      · exact (div_lt_iff₀ hp).mp (hbelow _ hc ((div_lt_iff₀ hp).mpr had))
      · linarith [show z*(d:ℝ)=0 by rw [←he,mul_zero], show y*(d:ℝ)=0 by rw [←he,mul_zero]]
      · exact (lt_div_iff_of_neg hn).mp (habove _ hc ((lt_div_iff_of_neg hn).mpr had))
    dsimp [a,d] at had'; push_cast at had'; nlinarith
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  obtain ⟨j,-,hj⟩ := exists_max_image (univ : Finset (Fin k)) (fun i => (w i:ℝ)-i.val*z) hne
  refine ⟨z,hz,j.val,w j, mem_Icc.mpr ⟨by positivity, by exact_mod_cast j.isLt.le⟩,
    mem_Icc.mpr ⟨h0 j,hK j⟩, ?_⟩
  intro i
  change w i = _
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · have h := hj i (mem_univ i); nlinarith
  · have h := strip j i; nlinarith

private def coordParams (k M : ℕ) :=
  ((Icc (0:ℤ) M ×ˢ Icc (0:ℤ) M) ×ˢ (Icc (0:ℤ) k ×ˢ Icc (0:ℤ) k)) ×ˢ angles k

private def coordEval {k : ℕ} (M : ℕ) (p : ((ℤ×ℤ)×(ℤ×ℤ))×ℝ) (i : Fin k) : ℤ :=
    (p.1.1.1 + i.val*p.1.1.2 + ⌊(p.1.2.2:ℝ) + ((i.val:ℝ) - p.1.2.1)*p.2⌋) % (M:ℤ)

private def coordCatalogue (k M : ℕ) : Finset (Fin k → ℤ) :=
  (coordParams k M).image (coordEval M)

private theorem coord_mem {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (x y : ℝ) :
    (fun i : Fin k => ⌊(M:ℝ)*(x + i.val*y)⌋ % (M:ℤ)) ∈ coordCatalogue k M := by
  classical
  let X := (M:ℝ)*x
  let Y := (M:ℝ)*y
  let a := ⌊X⌋
  let d := ⌊Y⌋
  obtain ⟨z,hz,j,f,hj,hf,hrep⟩ := residual_rep hk (Int.fract X) (Int.fract Y)
    (Int.fract_nonneg _) (Int.fract_lt_one _) (Int.fract_nonneg _) (Int.fract_lt_one _)
  have hMI : (0:ℤ)<M := by exact_mod_cast hM
  have hrem (w:ℤ) : w % (M:ℤ) ∈ Icc (0:ℤ) M :=
    mem_Icc.mpr ⟨Int.emod_nonneg _ hMI.ne', (Int.emod_lt_of_pos _ hMI).le⟩
  let c := (((a % M,d % M),(j,f)),z)
  refine mem_image.mpr ⟨c, mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hrem _,hrem _⟩,
    mem_product.mpr ⟨hj,hf⟩⟩,hz⟩, ?_⟩
  funext i
  have he : (M:ℝ)*(x + i.val*y) = ((a+(i.val:ℤ)*d:ℤ):ℝ) +
      (Int.fract X + i.val * Int.fract Y) := by
    push_cast
    change (M:ℝ)*(x + i.val*y) = (⌊X⌋:ℝ) + i.val*(⌊Y⌋:ℝ) + _
    dsimp only [Int.fract,X,Y]; ring
  rw [he,Int.floor_intCast_add,hrep i]
  change (a % (M:ℤ) + (i.val:ℤ)*(d % (M:ℤ)) + _) ≡ a + (i.val:ℤ)*d + _ [ZMOD (M:ℤ)]
  exact ((Int.mod_modEq a M).add ((Int.mod_modEq d M).mul_left i.val)).add Int.ModEq.rfl

/-- Explicit polynomial-per-coordinate catalogue of all length-`k` tag words on
an `m`-dimensional linear torus orbit. -/
def wordCatalogue (m k M : ℕ) : Finset (Fin k → Fin m → ℤ) :=
  (Fintype.piFinset (fun _ : Fin m => coordCatalogue k M)).image fun ws i r => ws r i

/-- Matches `Erdos138.Tag.tag` pointwise by definitional equality. -/
theorem tag_mem_wordCatalogue {m k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (x y : Fin m → ℝ) :
    (fun (i : Fin k) (r : Fin m) => ⌊(M:ℝ)*(x r + i.val*y r)⌋ % (M:ℤ)) ∈ wordCatalogue m k M := by
  classical
  refine mem_image.mpr ⟨fun r (i : Fin k) => ⌊(M:ℝ)*(x r + i.val*y r)⌋ % (M:ℤ),
    Fintype.mem_piFinset.mpr (fun r => coord_mem hk hM (x r) (y r)), rfl⟩

private theorem cutInts_card (k : ℕ) : (cutInts k).card = 2*k+5 := by
  rw [cutInts,Int.card_Icc]; omega
private theorem angles_card (k : ℕ) : (angles k).card ≤ (2*k+5)^4 := by
  have hcut : (cuts k).card ≤ (2*k+5)^2 := by
    calc
      _ ≤ (cutInts k ×ˢ cutInts k).card := card_image_le
      _ = _ := by rw [card_product,cutInts_card]; ring
  calc
    _ ≤ (cuts k ×ˢ cuts k).card := card_image_le
    _ = _ := card_product _ _
    _ ≤ _ := Nat.mul_le_mul hcut hcut
    _ = _ := by ring
private theorem coordCatalogue_card (k M : ℕ) : (coordCatalogue k M).card ≤ (k+M+2)^16 := by
  calc
    _ ≤ (coordParams k M).card := card_image_le
    _ = (M+1)^2*(k+1)^2*(angles k).card := by
      simp only [coordParams,card_product,Int.card_Icc]
      simp [pow_two]
    _ ≤ (k+M+2)^2*(k+M+2)^2*((k+M+2)^3)^4 := by
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
      · apply le_trans (angles_card k)
        apply Nat.pow_le_pow_left
        have h := Nat.pow_le_pow_left (show 2 ≤ k+M+2 by omega) 2
        norm_num at h
        calc
          2*k+5 ≤ 3*(k+M+2) := by omega
          _ ≤ (k+M+2)^2*(k+M+2) := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
    _ = _ := by ring

theorem wordCatalogue_card_le (m k M : ℕ) : (wordCatalogue m k M).card ≤ (k+M+2)^(16*m) := by
  calc
    _ ≤ (Fintype.piFinset (fun _ : Fin m => coordCatalogue k M)).card := card_image_le
    _ = _ := Fintype.card_piFinset_const _ _
    _ ≤ ((k+M+2)^16)^m := Nat.pow_le_pow_left (coordCatalogue_card k M) m
    _ = _ := (Nat.pow_mul _ _ _).symm

end
end Erdos138.Tag
