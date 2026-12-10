import Submission.Core

/-! Integer sign and magnitude propagation around an odd cycle with a distinguished endpoint. -/

namespace Erdos1Construction.GateCycle

private def Step (a b : ℤ) : Prop := (0 < a → b ≤ -a) ∧ (a < 0 → -a ≤ b)

private theorem partial_bounds (f : ℕ → ℤ) (n : ℕ)
    (H : ∀ j < n, Step (f j) (f (j + 1))) :
    min 0 (f n) ≤ ∑ i ∈ Finset.range (n+1), f i ∧
        ∑ i ∈ Finset.range (n+1), f i ≤ max 0 (f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (fun i hi ↦ H i (by omega))
    obtain ⟨hp, hn⟩ := H n (by omega)
    rw [Finset.sum_range_succ]
    rcases lt_trichotomy (f n) 0 with h | h | h
    · specialize hn h
      omega
    · omega
    · specialize hp h
      omega

private theorem same_sign_even (f : ℕ → ℤ) (k : ℕ)
    (H : ∀ j < 2*k, Step (f j) (f (j + 1))) :
    (0 < f 0 → 0 < f (2*k)) ∧ (f 0 < 0 → f (2*k) < 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ep,en⟩ := ih (fun i hi ↦ H i (by omega))
    obtain ⟨p,n⟩ := H (2*k) (by omega)
    obtain ⟨p',n'⟩ := H (2*k + 1) (by omega)
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    constructor <;> intro h
    · have := p (ep h)
      have := n' (show f (2*k+1) < 0 by omega)
      omega
    · have := n (en h)
      have := p' (show 0 < f (2*k+1) by omega)
      omega

private theorem zeros_of_last (f : ℕ → ℤ) (n : ℕ)
    (H : ∀ j < n, Step (f j) (f (j + 1))) (hn : f n = 0) :
    ∀ j ≤ n, f j = 0 := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    obtain ⟨hp, hg⟩ := H n (by omega)
    have h : f n = 0 := by
      rcases lt_trichotomy (f n) 0 with he | he | he
      · have := hg he
        omega
      · exact he
      · have := hp he
        omega
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hn
    · exact ih (fun j hj ↦ H j (by omega)) h i (by omega)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Local rule at a gateway: the sum `w` of a block cannot outweigh the
incoming scalar `c`, after rounding that scalar away from zero. -/
def Responds (w : ℤ) (c : R) : Prop :=
  (0 < w → c < 1 - (w : R)) ∧ (w < 0 → -(1 : R) - w < c)

private theorem step_of_responds {u : R} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    {a b : ℤ} (hr : Responds a (u*(b:R))) : Step a b := by
  constructor
  · intro ha
    have h₁ : (1 : R) ≤ (a:R) := by exact_mod_cast (by omega : (1:ℤ) ≤ a)
    have h := hr.1 ha
    have hb : (b:R) ≤ 0 := by
      by_contra! hpos
      have := mul_nonneg hu₀ hpos.le
      linarith
    have := mul_le_mul_of_nonpos_right hu₁ hb
    have hab : (b:R) < 1 - (a:R) := by linarith
    have hab' : b < 1 - a := by exact_mod_cast hab
    omega
  · intro ha
    have h₁ : (a:R) ≤ -1 := by exact_mod_cast (by omega : a ≤ (-1:ℤ))
    have h := hr.2 ha
    have hb : 0 ≤ (b:R) := by
      by_contra! hneg
      have := mul_nonpos_of_nonneg_of_nonpos hu₀ hneg.le
      linarith
    have := mul_le_mul_of_nonneg_right hu₁ hb
    have hab : -(1:R) - (a:R) < b := by linarith
    have hab' : -1 - a < b := by exact_mod_cast hab
    omega

/-- One odd ring of inner gateway responses gives an outer gateway response.
If the external signal `c` vanishes, every inner block sum vanishes as well. -/
theorem cycle_response (k : ℕ) (w : Fin (2*k+1) → ℤ) {u c : R}
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)
    (hr : ∀ i, Responds (w i) (u * (w (finRotate (2*k+1) i) : R) +
      (if i = Fin.last (2*k) then c else 0))) :
    Responds (∑ i, w i) c ∧ (c = 0 → ∀ i, w i = 0) := by
  let f : ℕ → ℤ := fun j ↦ if hj : j < 2*k+1 then w ⟨j,hj⟩ else 0
  have H : ∀ j < 2*k, Step (f j) (f (j+1)) := by
    intro j hj
    have hj' : j < 2*k+1 := by omega
    have hne : (⟨j,hj'⟩ : Fin (2*k+1)) ≠ Fin.last (2*k) := fun he ↦ by
      have := congrArg Fin.val he
      simp at this
      omega
    have hres := hr ⟨j,hj'⟩
    rw [finRotate_of_lt hj, if_neg hne, add_zero] at hres
    simpa only [f, dif_pos hj', dif_pos (show j+1 < 2*k+1 by omega)] using step_of_responds hu₀ hu₁ hres
  have hsum : (∑ i, w i) = ∑ j ∈ Finset.range (2*k+1), f j :=
    Finset.sum_fin_eq_sum_range w
  have fEnd : f (2*k) = w (Fin.last (2*k)) := by simp [f,Fin.last]
  have fStart : f 0 = w 0 := by simp [f]
  have hend : Responds (f (2*k)) (u*(f 0:R) + c) := by
    simpa [fEnd,fStart,finRotate_last] using hr (Fin.last (2*k))
  have ⟨hlo,hhi⟩ := partial_bounds f (2*k) H
  rw [← hsum] at hlo hhi
  have ⟨hpos,hneg⟩ := same_sign_even f k H
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hp
    have hl : 0 < f (2*k) := by omega
    have ha : 0 ≤ f 0 := by by_contra! hn; have := hneg hn; omega
    have hs : (∑ i, w i : ℤ) ≤ f (2*k) := by omega
    have hsR : ((∑ i, w i : ℤ) : R) ≤ (f (2*k):R) := by exact_mod_cast hs
    have hz : (0:R) ≤ u*(f 0:R) := mul_nonneg hu₀ (by exact_mod_cast ha)
    have := hend.1 hl
    linarith
  · intro hn
    have hl : f (2*k) < 0 := by omega
    have ha : f 0 ≤ 0 := by by_contra! hp; have := hpos hp; omega
    have hs : f (2*k) ≤ (∑ i, w i : ℤ) := by omega
    have hsR : (f (2*k):R) ≤ ((∑ i, w i : ℤ) : R) := by exact_mod_cast hs
    have hz : u*(f 0:R) ≤ (0:R) := mul_nonpos_of_nonneg_of_nonpos hu₀ (by exact_mod_cast ha)
    have := hend.2 hl
    linarith
  · intro hc i
    rw [hc, add_zero] at hend
    obtain ⟨hp,hn⟩ := step_of_responds hu₀ hu₁ hend
    have hz : f (2*k) = 0 := by
      rcases lt_trichotomy (f (2*k)) 0 with he | he | he
      · have := hn he
        have := hpos (by omega : 0 < f 0)
        omega
      · exact he
      · have := hp he
        have := hneg (by omega : f 0 < 0)
        omega
    simpa only [f, dif_pos i.isLt, Fin.eta] using zeros_of_last f (2*k) H hz i.val (by omega)

end Erdos1Construction.GateCycle

namespace Erdos1Construction

/-- Joining blocks into an odd cycle at their distinguished endpoints preserves
both the zero-input condition (at the level of block sums) and the bound on
the total response to a single scalar input. -/
theorem gate_cycle {p : ℕ} (_hp : 0 < p) (w : Cycle p → ℤ) (c : ℚ)
    (hw : ∀ j, let c' : ℚ := (1/2:ℚ) * (w (nxt j) : ℚ) + (if j=Fin.last (2*p) then c else 0)
               (0 < w j → c' < 1 - (w j : ℚ)) ∧ (w j < 0 → -1 - (w j : ℚ) < c')) :
    (c = 0 → w = 0) ∧ (0 < ∑ j, w j → c < 1 - ((∑ j, w j : ℤ) : ℚ)) ∧
      (∑ j, w j < 0 → -1 - ((∑ j, w j : ℤ) : ℚ) < c) := by
  have hr := GateCycle.cycle_response p w (u := (1/2:ℚ)) (c := c) (by norm_num) (by norm_num)
    (fun i ↦ by simpa only [GateCycle.Responds, nxt, finRotate_apply] using hw i)
  exact ⟨fun hc ↦ funext (hr.2 hc), hr.1⟩

end Erdos1Construction
