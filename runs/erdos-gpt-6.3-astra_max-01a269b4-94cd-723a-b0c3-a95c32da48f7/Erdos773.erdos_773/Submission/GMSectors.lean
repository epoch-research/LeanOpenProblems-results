import Submission.GMData

/-! # Rotated rows of the square shell and the size of its inverse-square mass -/
noncomputable section
open Finset
namespace E773.GM

/-- The half-open convention assigns each corner to exactly one of the four turns. -/
theorem sectors : Sectors := by
  intro r hr f
  let rows : Finset (Σ _ : ℤ, ℤ) := (Ico (r:ℤ) (2*r)).sigma fun c => Ico (-c) c
  let s := range 4 ×ˢ rows
  let rot : ℕ × (Σ _ : ℤ, ℤ) → ZZ := fun z => turn^[z.1] (z.2.1, z.2.2)
  have mem (k : ℕ) (c d : ℤ) : (k, ⟨c, d⟩) ∈ s ↔
      k < 4 ∧ ((r:ℤ) ≤ c ∧ c < 2*r) ∧ -c ≤ d ∧ d < c := by
    simp only [s, rows, mem_product, mem_range, mem_sigma, mem_Ico]
  have t₀ (c d : ℤ) : rot (0, ⟨c,d⟩) = (c,d) := rfl
  have t₁ (c d : ℤ) : rot (1, ⟨c,d⟩) = (-d,c) := rfl
  have t₂ (c d : ℤ) : rot (2, ⟨c,d⟩) = (-c,-d) := rfl
  have t₃ (c d : ℤ) : rot (3, ⟨c,d⟩) = (d,-c) := by
    change (- -d, -c) = _
    rw [neg_neg]
  have h : ∑ z ∈ s, f (rot z) = ∑ x ∈ shell r, f x := by
    refine sum_bij (fun z _ => rot z) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨k,c,d⟩ hz
      obtain ⟨hk,hc,hd⟩ := (mem k c d).mp hz
      interval_cases k <;> simp only [t₀,t₁,t₂,t₃,mem_shell] <;> omega
    · rintro ⟨k,c,d⟩ hz ⟨l,a,b⟩ hw e
      obtain ⟨hk,hc,hd⟩ := (mem k c d).mp hz
      obtain ⟨hl,ha,hb⟩ := (mem l a b).mp hw
      suffices k = l ∧ c = a ∧ d = b by
        rcases this with ⟨rfl,rfl,rfl⟩
        rfl
      interval_cases k <;> interval_cases l <;>
        simp only [t₀,t₁,t₂,t₃,Prod.mk.injEq] at e <;> omega
    · rintro ⟨x,y⟩ hp
      simp only [mem_shell] at hp
      have cases : (y < x ∧ 0 ≤ x+y) ∨ (x ≤ y ∧ 0 < x+y) ∨
          (x < y ∧ x+y ≤ 0) ∨ (y ≤ x ∧ x+y < 0) := by omega
      rcases cases with h|h|h|h
      · exact ⟨(0,⟨x,y⟩), (mem ..).mpr (by omega), t₀ ..⟩
      · exact ⟨(1,⟨y,-x⟩), (mem ..).mpr (by omega), by rw [t₁, neg_neg]⟩
      · exact ⟨(2,⟨-x,-y⟩), (mem ..).mpr (by omega), by rw [t₂, neg_neg, neg_neg]⟩
      · exact ⟨(3,⟨-y,x⟩), (mem ..).mpr (by omega), by rw [t₃, neg_neg]⟩
  simpa only [s, rows, rot, sum_product, sum_sigma] using h.symm

private theorem shell_norm_bounds {r : ℕ} {p : ZZ} (hp : p ∈ shell r) :
    (r:ℝ)^2 ≤ ‖emb p‖^2 ∧ ‖emb p‖^2 ≤ 8*(r:ℝ)^2 := by
  have sqcast (x : ℤ) : (x.natAbs:ℝ)^2 = (x:ℝ)^2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have e : ‖emb p‖^2 = (p.1.natAbs:ℝ)^2 + (p.2.natAbs:ℝ)^2 := by
    rw [sqcast, sqcast, Complex.sq_norm]
    simpa only [emb, Complex.ofReal_intCast] using
      Complex.normSq_add_mul_I (p.1:ℝ) (p.2:ℝ)
  obtain ⟨hl, hu⟩ := mem_shell.mp hp
  obtain ⟨hx, hy⟩ := max_le_iff.mp hu.le
  rw [e]
  norm_cast
  constructor
  · rcases le_max_iff.mp hl with hx'|hy'
    · exact (Nat.pow_le_pow_left hx' 2).trans (Nat.le_add_right _ _)
    · exact (Nat.pow_le_pow_left hy' 2).trans (Nat.le_add_left _ _)
  · exact (Nat.add_le_add (Nat.pow_le_pow_left hx 2) (Nat.pow_le_pow_left hy 2)).trans_eq
      (by ring)

/-- Compare the shell with an inscribed `r`-square and a containing box. -/
private theorem shell_card_bounds {r : ℕ} (hr : 0 < r) :
    r^2 ≤ (shell r).card ∧ (shell r).card ≤ 25*r^2 := by
  let side := Ico (r:ℤ) (2*r)
  have hs : side.card = r := by unfold side; rw [Int.card_Ico]; omega
  have sub : side ×ˢ side ⊆ shell r := by
    rintro ⟨x,y⟩ h
    simp only [side, mem_product, mem_Ico] at h
    simp only [mem_shell]
    omega
  constructor
  · simpa only [card_product, hs, sq] using card_le_card sub
  · refine (card_le_card (shell_subset_box r)).trans ?_
    rw [card_box]
    exact (Nat.pow_le_pow_left (show 2*(2*r)+1 ≤ 5*r by omega) 2).trans_eq (by ring)

/-- Each shell has order `r²` points and each inverse-square weight is of order `r⁻²`. -/
theorem normalization : Normalization := by
  intro r hr
  have hc : (r:ℝ)^2 ≤ ((shell r).card:ℝ) ∧ ((shell r).card:ℝ) ≤ 25*(r:ℝ)^2 := by
    exact_mod_cast shell_card_bounds hr
  have hpos : 0 < (r:ℝ)^2 := by positivity
  constructor
  · calc
      1/100 ≤ ∑ _ ∈ shell r, 1/(8*(r:ℝ)^2) := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        linarith [hc.1]
      _ ≤ baseMass r := sum_le_sum fun _ hp =>
        one_div_le_one_div_of_le (hpos.trans_le (shell_norm_bounds hp).1) (shell_norm_bounds hp).2
  · calc
      baseMass r ≤ ∑ _ ∈ shell r, 1/(r:ℝ)^2 := sum_le_sum fun _ hp =>
        one_div_le_one_div_of_le hpos (shell_norm_bounds hp).1
      _ ≤ 100 := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ hpos]
        linarith [hc.2]

end E773.GM
