import Mathlib

/-!
# Finite real probability and relative entropy

All distributions are normalized nonnegative finite arrays. Relative entropy is
used only with the explicit support condition `AC`; zero reference atoms are
never silently assigned a finite information cost. This elementary interface
is independent of any graph or extremal upper bound.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy
open Finset

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- A probability array on a finite space. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

instance : CoeFun (Law A) (fun _ => A → ℝ) := ⟨Law.mass⟩

@[ext] theorem ext {p q : Law A} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q
  congr
  exact funext h

/-- Finite expectation. -/
def expect (p : Law A) (f : A → ℝ) : ℝ := ∑ x, p x * f x

@[simp] theorem expect_one (p : Law A) : p.expect (fun _ => 1) = 1 := by
  simpa [expect] using p.total

@[simp] theorem expect_const (p : Law A) (c : ℝ) : p.expect (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, p.total, one_mul]

theorem expect_nonneg (p : Law A) {f : A → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ p.expect f := Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (h x))

theorem expect_mono (p : Law A) {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- Pushforward, including all zero-mass fibres. -/
def map (p : Law A) (f : A → B) : Law B where
  mass y := ∑ x, if f x = y then p x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by split_ifs <;> simp [p.nonneg x]
  total := by rw [Finset.sum_comm]; simpa using p.total

@[simp] theorem map_apply (p : Law A) (f : A → B) (y : B) :
    p.map f y = ∑ x, if f x = y then p x else 0 := rfl

/-- The exact change-of-variables formula, for arbitrary signed payloads. -/
theorem expect_map (p : Law A) (f : A → B) (g : B → ℝ) :
    (p.map f).expect g = p.expect (fun x => g (f x)) := by
  simp only [expect, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

@[simp] theorem map_id (p : Law A) : p.map id = p := by
  ext x
  simp

@[simp] theorem map_map (p : Law A) (f : A → B) (g : B → C) :
    (p.map f).map g = p.map (g ∘ f) := by
  ext z
  have h := expect_map p f (fun y => if g y = z then (1 : ℝ) else 0)
  simpa only [expect, mul_ite, mul_one, mul_zero, map_apply, Function.comp_apply] using h

/-- Every atom is at most the mass of its image fibre. -/
theorem le_map (p : Law A) (f : A → B) (x : A) : p x ≤ p.map f (f x) := by
  calc
    p x = (if f x = f x then p x else 0) := by simp
    _ ≤ ∑ y, if f y = f x then p y else 0 :=
      Finset.single_le_sum (f := fun y => if f y = f x then p y else 0)
        (fun y _ => by split_ifs <;> simp [p.nonneg y]) (mem_univ x)

theorem map_pos (p : Law A) (f : A → B) {x : A} (hx : 0 < p x) :
    0 < p.map f (f x) := hx.trans_le (p.le_map f x)

/-- Absolute continuity, in its finite support form. -/
def AC (q p : Law A) : Prop := ∀ x, p x = 0 → q x = 0

theorem AC.refl (p : Law A) : AC p p := fun _ h => h

theorem AC.pos {q p : Law A} (h : AC q p) {x : A} (hx : 0 < q x) : 0 < p x :=
  lt_of_le_of_ne (p.nonneg x) (fun hz => (ne_of_gt hx) (h x hz.symm))

theorem AC.map {q p : Law A} (h : AC q p) (f : A → B) : AC (q.map f) (p.map f) := by
  intro y hy
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : f x = y
  · rw [if_pos hx]
    apply h
    have hp := p.le_map f x
    rw [hx, hy] at hp
    exact le_antisymm hp (p.nonneg x)
  · simp [hx]

/-- Relative entropy. Theorems that use it require `AC q p`. -/
def kl (q p : Law A) : ℝ := ∑ x, q x * (Real.log (q x) - Real.log (p x))

@[simp] theorem kl_self (p : Law A) : kl p p = 0 := by simp [kl]

/-- Gibbs' inequality, including zero atoms on either side. -/
theorem kl_nonneg {q p : Law A} (h : AC q p) : 0 ≤ kl q p := by
  have hpw (x : A) : q x - p x ≤ q x * (Real.log (q x) - Real.log (p x)) := by
    by_cases hq : q x = 0
    · simp [hq, p.nonneg x]
    · have hqpos : 0 < q x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hq)
      have hppos := h.pos hqpos
      have hl := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hppos hqpos)) (q.nonneg x)
      rw [Real.log_div (ne_of_gt hppos) hq] at hl
      have he : q x * (p x / q x - 1) = p x - q x := by field_simp
      rw [he] at hl
      linarith
  have hs := Finset.sum_le_sum (s := (univ : Finset A)) (fun x _ => hpw x)
  simpa [Finset.sum_sub_distrib, q.total, p.total, kl] using hs

/-- Reweight by a nonnegative profile of positive mean. -/
def tilt (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hδ : 0 < p.expect f) : Law A where
  mass x := p x * f x / p.expect f
  nonneg x := div_nonneg (mul_nonneg (p.nonneg x) (hf x)) hδ.le
  total := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hδ)

@[simp] theorem tilt_apply (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hδ : 0 < p.expect f) (x : A) :
    p.tilt f hf hδ x = p x * f x / p.expect f := rfl

theorem tilt_ac (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hδ : 0 < p.expect f) : AC (p.tilt f hf hδ) p := by
  intro x hx
  simp [hx]

/-- Bounded profiles have information cost at most minus log of their mean.
This is not an event-support statement. -/
theorem kl_tilt_le (p : Law A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hδ : 0 < p.expect f) (hf1 : ∀ x, f x ≤ 1) :
    kl (p.tilt f hf hδ) p ≤ -Real.log (p.expect f) := by
  let q := p.tilt f hf hδ
  calc
    kl q p ≤ q.expect (fun _ => -Real.log (p.expect f)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : q x = 0
      · simp [hx]
      · have hqx : 0 < q x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hx)
        have hpx : 0 < p x := (p.tilt_ac f hf hδ).pos hqx
        have hfx : f x ≠ 0 := by
          intro hz
          apply hx
          simp [q, hz]
        have hfp : 0 < f x := lt_of_le_of_ne (hf x) (Ne.symm hfx)
        have hlog : Real.log (q x) - Real.log (p x) =
            Real.log (f x) - Real.log (p.expect f) := by
          dsimp [q]
          rw [Real.log_div (mul_ne_zero (ne_of_gt hpx) hfx) (ne_of_gt hδ),
            Real.log_mul (ne_of_gt hpx) hfx]
          ring
        rw [hlog]
        apply mul_le_mul_of_nonneg_left _ (q.nonneg x)
        have := Real.log_le_log hfp (hf1 x)
        simpa using this
    _ = _ := q.expect_const _

/-- Event probability in the same finite interface. -/
def prob (p : Law A) (E : A → Prop) : ℝ := p.expect (fun x => if E x then 1 else 0)

theorem prob_nonneg (p : Law A) (E : A → Prop) : 0 ≤ p.prob E := by
  apply p.expect_nonneg
  intro x
  split_ifs <;> norm_num

theorem prob_pos_of_ac_support {q p : Law A} (h : AC q p) (E : A → Prop)
    (hs : ∀ x, 0 < q x → E x) : 0 < p.prob E := by
  obtain ⟨x, _, hx⟩ := Finset.sum_pos_iff_of_nonneg (fun x _ => q.nonneg x) |>.mp
    (show 0 < ∑ x, q x by rw [q.total]; norm_num)
  have hp := h.pos hx
  have he := hs x hx
  apply Finset.sum_pos_iff_of_nonneg (fun x _ =>
    mul_nonneg (p.nonneg x) (by split_ifs <;> norm_num)) |>.mpr
  exact ⟨x, mem_univ _, by simpa [he] using hp⟩

/-- Any law supported on an event pays at least minus log of its reference mass. -/
theorem neg_log_prob_le_kl {q p : Law A} (h : AC q p) (E : A → Prop)
    (hs : ∀ x, 0 < q x → E x) : -Real.log (p.prob E) ≤ kl q p := by
  have hδ := prob_pos_of_ac_support h E hs
  let f : A → ℝ := fun x => if E x then 1 else 0
  have hf : ∀ x, 0 ≤ f x := fun x => by dsimp [f]; split_ifs <;> norm_num
  let r := p.tilt f hf hδ
  have hqr : AC q r := by
    intro x hx
    by_contra hqx
    have hqpos : 0 < q x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hqx)
    have hp := h.pos hqpos
    have he := hs x hqpos
    have hrpos : 0 < r x := by simpa [r, tilt, f, he, prob] using div_pos hp hδ
    exact (ne_of_gt hrpos) hx
  have hid : kl q r = kl q p + Real.log (p.prob E) := by
    rw [← q.expect_const (Real.log (p.prob E))]
    unfold kl expect
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hqx : q x = 0
    · simp [hqx]
    · have hqpos : 0 < q x := lt_of_le_of_ne (q.nonneg x) (Ne.symm hqx)
      have hp := h.pos hqpos
      have he := hs x hqpos
      have hr : r x = p x / p.prob E := by simp [r, tilt, f, he, prob]
      rw [hr, Real.log_div (ne_of_gt hp) (ne_of_gt hδ)]
      ring
  have hn := kl_nonneg hqr
  linarith

/-- Entropy-to-event lower bound in multiplicative form. -/
theorem exp_neg_kl_le_prob {q p : Law A} (h : AC q p) (E : A → Prop)
    (hs : ∀ x, 0 < q x → E x) : Real.exp (-kl q p) ≤ p.prob E := by
  have hδ := prob_pos_of_ac_support h E hs
  have hb := neg_log_prob_le_kl h E hs
  calc
    Real.exp (-kl q p) ≤ Real.exp (Real.log (p.prob E)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_log hδ

end Law
end Erdos571.BlockEntropy
