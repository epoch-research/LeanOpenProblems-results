import Submission.TorusGeomDefs

/-! # A minimum-gap certificate for a repeated torus cell -/

namespace Torus138

/-- Integer part of the displacement, before subtracting the two fractional parts. -/
private noncomputable def gapZ {D k : ℕ} (u β : Fin D → ℝ) (s t : Fin k) (i : Fin D) : ℤ :=
  ⌊u i + (t.val : ℝ) * β i⌋ - ⌊u i + (s.val : ℝ) * β i⌋

private theorem trX_sub_of_gap {D k g : ℕ} (u β : Fin D → ℝ) {s t : Fin k}
    (hst : s ≤ t) (hg : t.val - s.val = g) (i : Fin D) :
    trX u β t i - trX u β s i = (g : ℝ) * β i - (gapZ u β s t i : ℝ) := by
  rw [← hg, Nat.cast_sub (show s.val ≤ t.val from hst)]
  simp only [trX, Int.fract, gapZ, Int.cast_sub]
  ring

/-- Points in the same cell differ in each coordinate by strictly less than the cell width. -/
private theorem trX_sub_lt_width {D k Q : ℕ} {u β : Fin D → ℝ} {s t : Fin k}
    (hQ : (0 : ℝ) < Q) (hm : trM Q u β s = trM Q u β t) (i : Fin D) :
    |trX u β t i - trX u β s i| < 1 / (Q : ℝ) := by
  have heq := congrFun hm i
  change ⌊(Q : ℝ) * trX u β s i⌋ = ⌊(Q : ℝ) * trX u β t i⌋ at heq
  have hs₀ := Int.floor_le ((Q : ℝ) * trX u β s i)
  have hs₁ := Int.lt_floor_add_one ((Q : ℝ) * trX u β s i)
  have ht₀ := Int.floor_le ((Q : ℝ) * trX u β t i)
  have ht₁ := Int.lt_floor_add_one ((Q : ℝ) * trX u β t i)
  rw [← heq] at ht₀ ht₁
  rw [abs_lt]
  constructor
  · rw [← neg_div, div_lt_iff₀ hQ]
    linarith only [ht₀, hs₁]
  · rw [lt_div_iff₀ hQ]
    linarith only [hs₀, ht₁]

/-- The cross-product of two approximate integer slopes is an integer of absolute value < 1. -/
private theorem gap_cross_eq {l g Q : ℕ} {a b : ℤ} {r : ℝ} (hsum : l + g < Q)
    (ha : |(l : ℝ) * r - (a : ℝ)| < 1 / (Q : ℝ))
    (hb : |(g : ℝ) * r - (b : ℝ)| < 1 / (Q : ℝ)) :
    (g : ℤ) * a = (l : ℤ) * b := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hc : |(g : ℝ) * a - (l : ℝ) * b| < 1 := calc
    |(g : ℝ) * a - (l : ℝ) * b| = |(l : ℝ) * (g * r - b) - (g : ℝ) * (l * r - a)| := by
      congr 1
      ring
    _ ≤ |(l : ℝ) * (g * r - b)| + |(g : ℝ) * (l * r - a)| := abs_sub _ _
    _ = (l : ℝ) * |g * r - b| + (g : ℝ) * |l * r - a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hg]
    _ ≤ (l : ℝ) * (1 / Q) + (g : ℝ) * (1 / Q) :=
      add_le_add (mul_le_mul_of_nonneg_left hb.le hl) (mul_le_mul_of_nonneg_left ha.le hg)
    _ = ((l : ℝ) + g) / Q := by ring
    _ < 1 := (div_lt_one hQ).2 (by exact_mod_cast hsum)
  have hcZ : |(g : ℤ) * a - (l : ℤ) * b| < 1 := by exact_mod_cast hc
  rw [abs_lt] at hcZ
  omega

/-- A repeated coarse cell determines a common rational slope for all collisions. -/
theorem exists_gapCert {D k Q : ℕ} {u β : Fin D → ℝ} (hQ : 2 * k < Q)
    (hb0 : ∀ i, 0 ≤ β i) (hb1 : ∀ i, β i < 1)
    (hn : ¬ Function.Injective (trM (k := k) Q u β)) : Nonempty (GapCert (k := k) Q u β) := by
  classical
  let P (g : ℕ) : Prop := ∃ s t : Fin k, s < t ∧ trM Q u β s = trM Q u β t ∧ t.val - s.val = g
  have hex : ∃ g, P g := by
    by_contra hnone
    apply hn
    intro s t hm
    rcases lt_trichotomy s t with hlt | heq | hgt
    · exact (hnone ⟨_, s, t, hlt, hm, rfl⟩).elim
    · exact heq
    · exact (hnone ⟨_, t, s, hgt, hm.symm, rfl⟩).elim
  let h := Nat.find hex
  obtain ⟨a, b, hab, hmab, hdiff⟩ := (Nat.find_spec hex : P h)
  have hpos : 0 < h := (Nat.sub_pos_of_lt (show a.val < b.val from hab)).trans_eq hdiff
  have hlt : h < k := hdiff.symm.trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  let z := gapZ u β a b
  have hap (i : Fin D) : |(h : ℝ) * β i - (z i : ℝ)| < 1 / (Q : ℝ) := by
    rw [← trX_sub_of_gap u β hab.le hdiff i]
    exact trX_sub_lt_width hQpos hmab i
  have hz_bounds (i : Fin D) : 0 ≤ z i ∧ z i ≤ (h : ℤ) := by
    have hw : 1 / (Q : ℝ) ≤ 1 := (div_le_one hQpos).2 (by exact_mod_cast (show 1 ≤ Q by omega))
    obtain ⟨hl, hr⟩ := abs_lt.mp ((hap i).trans_le hw)
    have h₀ : (-1 : ℝ) < z i := by
      linarith only [hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) (hb0 i)]
    have h₁ : (z i : ℝ) < (h : ℝ) + 1 := by
      linarith only [hl, mul_le_mul_of_nonneg_left (hb1 i).le (Nat.cast_nonneg h)]
    have hlZ : (-1 : ℤ) < z i := by exact_mod_cast h₀
    have hrZ : z i < (h : ℤ) + 1 := by exact_mod_cast h₁
    omega
  have haff (s t : Fin k) (hst : s < t) (hm : trM Q u β s = trM Q u β t) (i : Fin D) :
      trX u β t i - trX u β s i = ((t.val : ℝ) - (s.val : ℝ)) * (β i - (z i : ℝ) / h) := by
    let g := t.val - s.val
    have hg : (g : ℝ) = (t.val : ℝ) - (s.val : ℝ) := Nat.cast_sub (show s.val ≤ t.val from hst.le)
    have hgl : g < k := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
    have hsum : h + g < Q := by omega
    have hdisp := trX_sub_of_gap u β hst.le (show t.val - s.val = g from rfl) i
    have hgp : |(g : ℝ) * β i - (gapZ u β s t i : ℝ)| < 1 / (Q : ℝ) := by
      rw [← hdisp]
      exact trX_sub_lt_width hQpos hm i
    have hcross := gap_cross_eq hsum (hap i) hgp
    have hreal : (g : ℝ) * (z i : ℝ) = (h : ℝ) * (gapZ u β s t i : ℝ) := by exact_mod_cast hcross
    have hne : (h : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hz : (gapZ u β s t i : ℝ) = (g : ℝ) * (z i : ℝ) / h := by
      apply (eq_div_iff hne).2
      rw [mul_comm, ← hreal]
    rw [hdisp, ← hg, hz]
    ring
  refine ⟨{ h := h, h_pos := hpos, h_lt := hlt, z := z,
            z_nonneg := fun i => (hz_bounds i).1, z_le := fun i => (hz_bounds i).2,
            approx := hap, spaced := ?_, affineX := ?_ }⟩
  · intro s t hst hm
    exact Nat.find_min' hex (show P (t.val - s.val) from ⟨s, t, hst, hm, rfl⟩)
  · intro s t hm i
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact haff s t hst hm i
    · simp
    · linarith only [haff t s hts hm.symm i]

end Torus138
