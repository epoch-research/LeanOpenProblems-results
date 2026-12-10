import Submission.Proof.ChartDefs

/-! Seam counting for a radix divisible by the multiplier. For one coordinate,
write the site as a quotient and a residue. The two **closed** bad bands contain
at most `2*(⌊ξ*D⌋₊+1)` residue classes modulo the reduced period `D`. -/

namespace Erdos138.Bootstrap
open Finset

/-- The Boolean predicate used by the chart checks exactly the internal digit
boundaries, expressed here with natural exponents. -/
theorem chartOutside_false_iff_not_all (m Λ R : ℕ) (ξ : ℝ) (n : ℕ) :
    chartOutside m Λ R ξ n = false ↔ ¬ ∀ i : ℕ, 0 < i → i < m →
        ξ < Int.fract (((Λ*n:ℕ):ℝ)/(R:ℝ)^i) ∧ Int.fract (((Λ*n:ℕ):ℝ)/(R:ℝ)^i) < 1-ξ := by
  classical
  simp only [chartOutside, decide_eq_false_iff_not]
  apply not_congr
  constructor
  · intro H i hi hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact H ⟨j, by omega⟩
  · intro H i
    exact H (i.val+1) (by omega) (by have := i.isLt; omega)

/-- A finite estimate for a single periodic coordinate. The two scale
conditions let us absorb the last (possibly incomplete) period and grid
rounding, without a coprimality or equidistribution hypothesis. -/
theorem card_single_seam_le {D L : ℕ} {ξ : ℝ} (hD : 0 < D) (hDL : D ≤ L)
    (hξ : 0 < ξ) (hgrid : 1 ≤ ξ * D) :
    (((Icc 1 L).filter (fun n : ℕ ↦ ¬(ξ < Int.fract ((n:ℝ)/D) ∧
        Int.fract ((n:ℝ)/D) < 1-ξ))).card : ℝ) ≤ 8*ξ*L := by
  classical
  let B := range (⌊ξ*(D:ℝ)⌋₊+1)
  let S := B ∪ B.image (D - ·)
  let bad := (Icc 1 L).filter (fun n : ℕ ↦ ¬(ξ < Int.fract ((n:ℝ)/D) ∧ Int.fract ((n:ℝ)/D) < 1-ξ))
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hrem (n : ℕ) (hn : n ∈ bad) : n % D ∈ S := by
    have H := (mem_filter.mp hn).2
    rw [Int.fract_div_natCast_eq_div_natCast_mod] at H
    have hr := (Nat.mod_lt n hD).le
    by_cases small : ((n%D:ℕ):ℝ) ≤ ξ*D
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor small)))
    · have hu : 1-ξ ≤ ((n%D:ℕ):ℝ)/D := by
        by_contra! ht
        exact H ⟨(lt_div_iff₀ hDp).mpr (lt_of_not_ge small), ht⟩
      have huv := (le_div_iff₀ hDp).mp hu
      have hb : D-n%D ∈ B := by
        apply mem_range.mpr <| Nat.lt_succ_of_le <| Nat.le_floor ?_
        rw [Nat.cast_sub hr]; linarith only [huv]
      exact mem_union_right _ (mem_image.mpr ⟨_,hb,by omega⟩)
  have hc : bad.card ≤ (range (L/D+1) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun n : ℕ ↦ (n/D,n%D))
    · intro n hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2)), hrem n hn⟩
    · intro a _ b _ he
      have hq : a/D = b/D := congrArg Prod.fst he
      have hr : a%D = b%D := congrArg Prod.snd he
      rw [← Nat.mod_add_div a D, ← Nat.mod_add_div b D, hq, hr]
  have hS : S.card ≤ 2*(⌊ξ*(D:ℝ)⌋₊+1) := calc
    _ ≤ B.card + (B.image (D - ·)).card := card_union_le ..
    _ ≤ B.card + B.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [B,two_mul]
  rw [card_product, card_range] at hc
  have hmain := hc.trans (Nat.mul_le_mul_left _ hS)
  have hreal : (bad.card:ℝ) ≤ (((L/D:ℕ):ℝ)+1)*(2*((⌊ξ*(D:ℝ)⌋₊:ℝ)+1)) := by
    exact_mod_cast hmain
  have hnum : ((L/D:ℕ):ℝ) + 1 ≤ 2 * ((L:ℝ)/D) := by
    have := (one_le_div hDp).mpr (show (D:ℝ) ≤ L by exact_mod_cast hDL)
    linarith only [this,Nat.cast_div_le (α:=ℝ) (m:=L) (n:=D)]
  have hwidth : ((⌊ξ*(D:ℝ)⌋₊:ℝ)+1) ≤ 2*(ξ*D) := by
    linarith only [Nat.floor_le (mul_nonneg hξ.le hDp.le),hgrid]
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ _ := hreal
    _ ≤ (2*((L:ℝ)/D))*(2*(2*(ξ*D))) := by gcongr
    _ = _ := by field_simp; ring

/-- Finite bound for the union of seams. With `R=Λ*S`, the reduced periods
at the `m-1` boundaries are `S*R^i`, all between `S` and `R^(m-1)`. -/
theorem chart_seam_card_le {m Λ R S L : ℕ} {ξ : ℝ} (hΛ : 0 < Λ) (hS : 0 < S)
    (hR : R = Λ*S) (htop : R^(m-1) ≤ L) (hξ : 0 < ξ) (hgrid : 1 ≤ ξ*S) :
    (((Icc 1 L).filter (fun n ↦ chartOutside m Λ R ξ n = false)).card : ℝ) ≤
      (m-1:ℕ) * (8*ξ*L) := by
  classical
  let D (i : Fin (m-1)) := S*R^i.val
  let bad (i : Fin (m-1)) := (Icc 1 L).filter (fun n : ℕ ↦ ¬(ξ < Int.fract ((n:ℝ)/D i) ∧
    Int.fract ((n:ℝ)/D i) < 1-ξ))
  have hRp : 0 < R := hR ▸ Nat.mul_pos hΛ hS
  have hp (i : Fin (m-1)) : R^(i.val+1) = Λ*D i := by dsimp only [D]; rw [pow_succ,hR]; ring
  have hs (i : Fin (m-1)) : S ≤ D i := Nat.le_mul_of_pos_right _ (pow_pos hRp _)
  have hb (i : Fin (m-1)) : ((bad i).card:ℝ) ≤ 8*ξ*L := by
    apply card_single_seam_le (hS.trans_le (hs i)) _ hξ (hgrid.trans (by gcongr; exact_mod_cast hs i))
    calc D i ≤ Λ * D i := Nat.le_mul_of_pos_left _ hΛ
         _ = R^(i.val+1) := (hp i).symm
         _ ≤ R^(m-1) := Nat.pow_le_pow_right hRp i.isLt
         _ ≤ _ := htop
  have hsub : (Icc 1 L).filter (fun n ↦ chartOutside m Λ R ξ n = false) ⊆ univ.biUnion bad := by
    intro n hn
    obtain ⟨hn,hu⟩ := mem_filter.mp hn
    simp only [chartOutside,decide_eq_false_iff_not, not_forall] at hu
    obtain ⟨i,hi⟩ := hu
    have hfrac : ((Λ*n:ℕ):ℝ)/(R:ℝ)^(i.val+1) = (n:ℝ)/D i := by
      rw [← Nat.cast_pow,hp,Nat.cast_mul,Nat.cast_mul]
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hΛ.ne')
    rw [hfrac] at hi
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hn,hi⟩⟩
  calc
    _ ≤ ((univ.biUnion bad).card:ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ((∑ i, (bad i).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ i, ((bad i).card:ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _i : Fin (m-1), (8*ξ*L) := sum_le_sum (fun i _ ↦ hb i)
    _ = _ := by simp

end Erdos138.Bootstrap
