import Submission.PumpDefs

open scoped BigOperators

namespace Pivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-sided certificate for the gate coordinate. -/
def Pin (u : ℚ) (h : ℤ) : Prop := (0 < h → (h : ℚ) ≤ u) ∧ (h < 0 → u ≤ (h : ℚ))

def Gate (A : Matrix ι ι ℚ) (g : ι) : Prop := ∀ z : ι → ℤ,
    (∀ j, j ≠ g → |(A.mulVec (fun l => (z l : ℚ))) j| < 1) →
    Pin ((A.mulVec (fun l => (z l : ℚ))) g) (∑ l, z l)

def Cube (A : Matrix ι ι ℚ) : Prop := ∀ z : ι → ℤ,
    (∀ j, |(A.mulVec (fun l => (z l : ℚ))) j| < 1) → z = 0

private def Step (a b : ℤ) : Prop :=
    (0 ≤ a → -a ≤ b ∧ b ≤ 0) ∧ (a ≤ 0 → 0 ≤ b ∧ b ≤ -a)

private theorem step_of_short {u : ℚ} {a b : ℤ} (p : Pin u b)
    (small : |u + (1/2 : ℚ) * a| < 1) : Step a b := by
  rcases abs_lt.mp small with ⟨hl, hu⟩
  rcases p with ⟨hp, hn⟩
  constructor
  · intro ha
    have hA : (0 : ℚ) ≤ a := by exact_mod_cast ha
    constructor
    · by_contra! hb
      have hB : (b : ℚ) ≤ -a - 1 := by exact_mod_cast (show b ≤ -a - 1 by omega)
      have hx := hn (by omega : b < 0)
      linarith
    · by_contra! hb
      have hB : (1 : ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have hx := hp hb
      linarith
  · intro ha
    have hA : (a : ℚ) ≤ 0 := by exact_mod_cast ha
    constructor
    · by_contra! hb
      have hB : (b : ℚ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
      have hx := hn hb
      linarith
    · by_contra! hb
      have hB : -(a : ℚ) + 1 ≤ b := by exact_mod_cast (show -a + 1 ≤ b by omega)
      have hx := hp (by omega : 0 < b)
      linarith

private theorem step_neg {a b : ℤ} (hs : Step a b) : Step (-a) (-b) := by
  rcases hs with ⟨h₁,h₂⟩
  constructor <;> intro h
  · specialize h₂ (by omega)
    omega
  · specialize h₁ (by omega)
    omega

private theorem even_prefix (k : ℕ) (h : ℕ → ℤ) (h₀ : 0 ≤ h 0)
    (steps : ∀ i < 2*k, Step (h i) (h (i+1))) :
    0 ≤ h (2*k) ∧ h (2*k) ≤ ∑ i ∈ Finset.range (2*k+1), h i ∧
    (∑ i ∈ Finset.range (2*k+1), h i) ≤ h 0 := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rcases ih (fun i hi => steps i (by omega)) with ⟨hpos,hlo,hhi⟩
    have s₁ := (steps (2*k) (by omega)).1 hpos
    have s₂ := (steps (2*k+1) (by omega)).2 s₁.2
    rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.add_assoc] at s₂ ⊢
    norm_num1 at s₂ ⊢
    omega

private theorem all_zero_prefix (n : ℕ) (h : ℕ → ℤ) (hz : h 0 = 0)
    (steps : ∀ i < n, Step (h i) (h (i+1))) : h n = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    have hz' := ih (fun i hi => steps i (by omega))
    have h₁ := (steps n (by omega)).1 (by omega)
    omega

private theorem sign_data (k : ℕ) (h : Fin (2*k+1) → ℤ)
    (steps : ∀ i : Fin (2*k), Step (h i.castSucc) (h i.succ)) :
    let s := ∑ i, h i; let l := h (Fin.last (2*k));
    (0 ≤ h 0 → 0 ≤ l ∧ l ≤ s ∧ s ≤ h 0) ∧
    (h 0 ≤ 0 → l ≤ 0 ∧ s ≤ l ∧ h 0 ≤ s) ∧
    (h 0 = 0 → ∀ i, h i = 0) := by
  dsimp only
  let H : ℕ → ℤ := fun i => if hi : i < 2*k+1 then h ⟨i,hi⟩ else 0
  have HH (i : Fin (2*k+1)) : H i.val = h i := by
    dsimp only [H]
    rw [dif_pos i.isLt]
  have h₀ : H 0 = h 0 := HH 0
  have hL : H (2*k) = h (Fin.last (2*k)) := HH (Fin.last (2*k))
  have hS : (∑ i ∈ Finset.range (2*k+1), H i) = ∑ i, h i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => HH i)
  have hst (i : ℕ) (hi : i < 2*k) : Step (H i) (H (i+1)) := by
    let j : Fin (2*k) := ⟨i,hi⟩
    have hh := steps j
    rw [← HH j.castSucc, ← HH j.succ] at hh
    exact hh
  constructor
  · intro hp
    simpa only [h₀,hL,hS] using even_prefix k H (h₀.symm ▸ hp) hst
  constructor
  · intro hn
    have e := even_prefix k (fun i => -(H i)) (by rw [h₀]; omega)
      (fun i hi => step_neg (hst i hi))
    simp only [Finset.sum_neg_distrib,h₀,hL,hS] at e
    omega
  · intro hz i
    rw [← HH i]
    exact all_zero_prefix i.val H (h₀.trans hz) (fun n h => hst n (by have := i.isLt; omega))


/-- Splitting the pumped output into an original block and the incoming integer height. -/
theorem pump_mulVec_int {m : ℕ} (A : Matrix ι ι ℚ) (g : ι)
    (z : Fin m × ι → ℤ) (i : Fin m) (j : ι) :
    ((pump m A g).mulVec (fun x => (z x : ℚ))) (i,j) =
      (A.mulVec (fun l => (z (i,l) : ℚ))) j +
      (if j = g then (1/2 : ℚ) * (∑ l, z ((finRotate m).symm i,l) : ℤ) else 0) := by
  classical
  have hh (a : Fin m) : (i = finRotate m a) ↔ a = (finRotate m).symm i := by
    constructor
    · intro he
      rw [he, Equiv.symm_apply_apply]
    · rintro rfl
      exact ((finRotate m).apply_symm_apply i).symm
  simp only [pump, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, hh, Int.cast_sum]
  congr 1
  · simp_rw [← Finset.ite_sum_zero]
    simp
  · by_cases h : j = g
    · simp only [h,and_true]
      simp_rw [← Finset.ite_sum_zero]
      simp [Finset.mul_sum]
    · simp [h]

private theorem pump_report {k : ℕ} {A : Matrix ι ι ℚ} {g : ι} (hA : Gate A g)
    (z : Fin (2*k+1) × ι → ℤ)
    (small : ∀ p, p ≠ (0,g) → |((pump (2*k+1) A g).mulVec (fun p => (z p : ℚ))) p| < 1) :
    Pin (((pump (2*k+1) A g).mulVec (fun p => (z p : ℚ))) (0,g)) (∑ p, z p) ∧
    (|((pump (2*k+1) A g).mulVec (fun p => (z p : ℚ))) (0,g)| < 1 →
      ∀ i, (∑ j, z (i,j)) = 0) := by
  let h : Fin (2*k+1) → ℤ := fun i => ∑ j, z (i,j)
  let u : Fin (2*k+1) → ℚ := fun i => (A.mulVec (fun l => (z (i,l) : ℚ))) g
  have hp (i : Fin (2*k+1)) : Pin (u i) (h i) := by
    apply hA (fun l => z (i,l))
    intro j hj
    have hh := small (i,j) (fun he => hj (congrArg Prod.snd he))
    simpa only [pump_mulVec_int, if_neg hj, add_zero] using hh
  have hst (i : Fin (2*k)) : Step (h i.castSucc) (h i.succ) := by
    apply step_of_short (hp i.succ)
    have hrot : (finRotate (2*k+1)).symm i.succ = i.castSucc :=
      (finRotate _).symm_apply_eq.mpr (finRotate_of_lt i.isLt).symm
    have hh := small (i.succ,g) (fun he => i.succ_ne_zero (congrArg Prod.fst he))
    simpa only [pump_mulVec_int, if_pos rfl, if_true, hrot, h, u] using hh
  have hrot₀ : (finRotate (2*k+1)).symm 0 = Fin.last (2*k) :=
    (finRotate _).symm_apply_eq.mpr finRotate_last.symm
  rw [pump_mulVec_int, if_pos rfl, hrot₀, Fintype.sum_prod_type]
  change Pin (u 0 + (1/2 : ℚ) * (h (Fin.last _) : ℚ)) (∑ i, h i) ∧
    (|u 0 + (1/2 : ℚ) * (h (Fin.last _) : ℚ)| < 1 → ∀ i, h i = 0)
  rcases sign_data k h hst with ⟨nonneg, nonpos, zeros⟩
  constructor
  · constructor
    · intro hsum
      have first : 0 < h 0 := by
        by_contra! hn
        have := nonpos hn
        omega
      rcases nonneg (le_of_lt first) with ⟨last, _, high⟩
      have hn' : (0 : ℚ) ≤ h (Fin.last (2*k)) := by exact_mod_cast last
      have hi' : (↑(∑ i, h i) : ℚ) ≤ h 0 := by exact_mod_cast high
      have hgate := (hp 0).1 first
      linarith
    · intro hsum
      have first : h 0 < 0 := by
        by_contra! hn
        have := nonneg hn
        omega
      rcases nonpos (le_of_lt first) with ⟨last, _, low⟩
      have hn' : (h (Fin.last (2*k)) : ℚ) ≤ 0 := by exact_mod_cast last
      have hi' : (h 0 : ℚ) ≤ ↑(∑ i, h i) := by exact_mod_cast low
      have hgate := (hp 0).2 first
      linarith
  · intro closed
    have wrap := step_of_short (hp 0) closed
    apply zeros
    rcases lt_trichotomy (h 0) 0 with first | first | first
    · have last := (nonpos first.le).1
      have := (wrap.2 last).1
      omega
    · exact first
    · have last := (nonneg first.le).1
      have := (wrap.1 last).2
      omega

/-- The pivot inequality is retained by odd-cycle pumping. -/
theorem pump_gate {m : ℕ} [NeZero m] {A : Matrix ι ι ℚ} {g : ι}
    (hm : Odd m) (hA : Gate A g) : Gate (pump m A g) (0,g) := by
  obtain ⟨k, rfl⟩ := hm
  intro z hs
  exact (pump_report hA z hs).1

/-- The cube is still free of nonzero lattice vectors after odd-cycle pumping. -/
theorem pump_cube {m : ℕ} [NeZero m] {A : Matrix ι ι ℚ} {g : ι}
    (hm : Odd m) (hA : Gate A g) (hC : Cube A) : Cube (pump m A g) := by
  obtain ⟨k, rfl⟩ := hm
  intro z hs
  have zeroH := (pump_report hA z (fun p _ => hs p)).2 (hs (0,g))
  funext ⟨i,j⟩
  have block := hC (fun l => z (i,l)) (by
    intro l
    have hh := hs (i,l)
    simpa only [pump_mulVec_int, zeroH, Int.cast_zero, mul_zero, ite_self, add_zero] using hh)
  exact congrFun block j

/-- Base of the integer-height induction. -/
theorem gate_one : Gate (1 : Matrix (Fin 1) (Fin 1) ℚ) 0 := by
  intro z _
  simp only [Matrix.one_mulVec, Fin.sum_univ_one]
  exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

theorem cube_one : Cube (1 : Matrix (Fin 1) (Fin 1) ℚ) := by
  intro z hz
  funext i
  have h := abs_lt.mp (by simpa only [Matrix.one_mulVec] using hz i : |(z i : ℚ)| < 1)
  have lo : (-1 : ℤ) < z i := by exact_mod_cast h.1
  have hi : z i < 1 := by exact_mod_cast h.2
  change z i = 0
  omega

end Pivot
