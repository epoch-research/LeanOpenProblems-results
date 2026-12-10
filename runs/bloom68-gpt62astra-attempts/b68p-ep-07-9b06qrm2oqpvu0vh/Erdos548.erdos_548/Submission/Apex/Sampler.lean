import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Choose

/-!
# Marginal-preserving gluing of finite sequential laws

`K d F p` specifies the increment laws admitted with `d` slots left. `Exchange K`
asks only for a *two-variable* reversible coupling: either conditional has one slot
less. `Program.splice` moves one extra draw through a whole sequence. Iterating this
in `Program.glue` preserves both input laws, not just individual one-point marginals.
All integrals here are finite sums. No independence of the corrected branches is assumed.
-/

namespace Erdos548.Diffuse.Apex

noncomputable section
open Finset

universe w
variable {V W : Type*}

abbrev Family (W : Type*) := ℕ → Set W → (W → ℝ) → Prop

/-- A probability vector in the chosen family, which may depend on the used labels. -/
structure Allowed [Fintype W] (K : Family W) (d : ℕ) (F : Set W) (p : W → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  member : K d F p

/-- The forward and reverse conditionals describe the same table (`balance`). -/
def Exchange [Fintype W] (K : Family W) : Prop :=
  ∀ (d : ℕ) (F : Set W) (p q : W → ℝ), 2 ≤ d → Allowed K d F p → Allowed K d F q →
    ∃ a b : W → W → ℝ,
      (∀ x, p x ≠ 0 → Allowed K (d-1) (insert x F) (a x)) ∧
      (∀ y, q y ≠ 0 → Allowed K (d-1) (insert y F) (b y)) ∧
      ∀ x y, p x * a x y = q y * b y x

/-- The cells of a row have names in `V`, in a deterministic order, and values in `W`. -/
def Row (W : Type w) : List V → Type w
  | [] => PUnit
  | _ :: l => W × Row W l

/-- Split off the first block without any truncation or default label. -/
def split (a b : List V) : Row W (a ++ b) → Row W a × Row W b :=
  match a with
  | [] => fun t => (PUnit.unit, t)
  | _ :: l => fun t => ((t.1, (split l b t.2).1), (split l b t.2).2)

/-- A conditional finite sampler for one ordered row. -/
inductive Program (W : Type*) : List V → Type _ where
  | stop : Program W []
  | draw {l : List V} (v : V) (p : W → ℝ) (next : W → Program W l) : Program W (v :: l)

namespace Program

variable [Fintype W] {K : Family W}

private def dummy : (l : List V) → Program W l
  | [] => .stop
  | v :: l => .draw v 0 (fun _ => dummy l)

instance (l : List V) : Inhabited (Program W l) := ⟨dummy l⟩

/-- Expected value of an arbitrary test function on the completed row. -/
def eval {l : List V} : Program W l → (Row W l → ℝ) → ℝ
  | .stop, f => f PUnit.unit
  | .draw _ p next, f => ∑ x, p x * (next x).eval (fun t => f (x, t))

/-- Prefix invariant. A null branch does not need a probability kernel. -/
def Valid {l : List V} : Program W l → ℕ → Set W → Prop
  | .stop, _, _ => True
  | .draw _ p next, d, F => Allowed K d F p ∧
      ∀ x, p x ≠ 0 → (next x).Valid (d-1) (insert x F)

lemma eval_const {l : List V} {P : Program W l} {d F} (h : P.Valid (K := K) d F) (c : ℝ) :
    P.eval (fun _ => c) = c := by
  induction P generalizing d F with
  | stop => rfl
  | draw v p next ih =>
    simp only [eval]
    calc
      _ = ∑ x, p x * c := by
        apply sum_congr rfl; intro x _
        by_cases hx : p x = 0
        · simp [hx]
        · rw [ih x (h.2 x hx)]
      _ = c := by rw [← sum_mul, h.1.total, one_mul]

/-- Integrate a finite sum by integrating each summand. No validity assumption needed. -/
lemma eval_sum {l : List V} (P : Program W l) {ι : Type*} [Fintype ι]
    (f : ι → Row W l → ℝ) : P.eval (fun t => ∑ i, f i t) = ∑ i, P.eval (f i) := by
  induction P with
  | stop => rfl
  | draw v p next ih =>
    simp only [eval]
    calc
      _ = ∑ x, ∑ i, p x * (next x).eval (fun t => f i (x,t)) := by
        apply sum_congr rfl; intro x _; rw [← mul_sum, ih x (fun i t => f i (x,t))]
      _ = _ := sum_comm

/-- The row `t` can be emitted along a nonzero branch. -/
def Emits {l : List V} : Program W l → Row W l → Prop
  | .stop, _ => True
  | .draw _ p next, t => p t.1 ≠ 0 ∧ (next t.1).Emits t.2

lemma eval_congr {l : List V} (P : Program W l) {f g : Row W l → ℝ}
    (h : ∀ t, P.Emits t → f t = g t) : P.eval f = P.eval g := by
  induction P with
  | stop => exact h _ trivial
  | draw v p next ih =>
    apply sum_congr rfl; intro x _
    by_cases hx : p x = 0
    · simp [hx]
    · rw [ih x (fun t ht => h (x,t) ⟨hx, ht⟩)]

lemma eval_nonneg {l : List V} {P : Program W l} {d F} (hP : P.Valid (K := K) d F)
    {f : Row W l → ℝ} (hf : ∀ t, P.Emits t → 0 ≤ f t) : 0 ≤ P.eval f := by
  induction P generalizing d F with
  | stop => exact hf _ trivial
  | draw v p next ih =>
    apply sum_nonneg; intro x _
    by_cases hx : p x = 0
    · simp [hx]
    · exact mul_nonneg (hP.1.nonneg x) (ih x (hP.2 x hx) (fun t ht => hf (x,t) ⟨hx,ht⟩))

/-- Insert an extra draw `p` *before* a sampler `B`, disintegrating `B` with
respect to that draw. Averaging the new samplers gives back the entire old row law. -/
theorem splice (ex : Exchange K) {l : List V} {B : Program W l} {d : ℕ} {F : Set W}
    {p : W → ℝ} (hp : Allowed K d F p) (hB : B.Valid (K := K) d F) (room : l.length + 1 ≤ d) :
    ∃ C : W → Program W l,
      (∀ x, p x ≠ 0 → (C x).Valid (K := K) (d-1) (insert x F)) ∧
      ∀ f, (∑ x, p x * (C x).eval f) = B.eval f := by
  induction B generalizing d F p with
  | stop =>
    refine ⟨fun _ => .stop, fun _ _ => trivial, fun f => ?_⟩
    simp only [eval, ← sum_mul, hp.total, one_mul]
  | @draw l v q next ih =>
    have hd : 2 ≤ d := by simp at room; omega
    obtain ⟨a, b, ha, hb, bal⟩ := ex d F p q hd hp hB.1
    have sub (y : W) : ∃ C : W → Program W l, q y ≠ 0 →
        (∀ x, b y x ≠ 0 → (C x).Valid (K := K) (d-1-1) (insert x (insert y F))) ∧
        ∀ f, (∑ x, b y x * (C x).eval f) = (next y).eval f := by
      by_cases hy : q y = 0
      · exact ⟨fun _ => dummy _, fun h => (h hy).elim⟩
      · obtain ⟨C, hC⟩ := ih y (hb y hy) (hB.2 y hy) (by simp at room; omega)
        exact ⟨C, fun _ => hC⟩
    choose C hC using sub
    refine ⟨fun x => .draw v (a x) (fun y => C y x), ?_, ?_⟩
    · intro x hx
      refine ⟨ha x hx, fun y hxy => ?_⟩
      have ne : q y * b y x ≠ 0 := (bal x y) ▸ mul_ne_zero hx hxy
      rw [Set.insert_comm]
      exact (hC y (left_ne_zero_of_mul ne)).1 x (right_ne_zero_of_mul ne)
    · intro f
      simp only [eval, mul_sum, ← mul_assoc, bal]
      rw [sum_comm]; apply sum_congr rfl; intro y _
      simp only [mul_assoc, ← mul_sum]
      by_cases hy : q y = 0
      · simp [hy]
      · rw [(hC y hy).2 (fun t => f (y,t))]

/-- Merge two row samplers in succession, preserving the prefix property and
both (possibly multivariate) input marginals. -/
theorem glue (ex : Exchange K) {a b : List V} {A : Program W a} {B : Program W b}
    {d : ℕ} {F : Set W} (hA : A.Valid (K := K) d F) (hB : B.Valid (K := K) d F)
    (room : a.length + b.length ≤ d) :
    ∃ C : Program W (a ++ b), C.Valid (K := K) d F ∧
      (∀ f, C.eval (fun t => f (split a b t).1) = A.eval f) ∧
      (∀ f, C.eval (fun t => f (split a b t).2) = B.eval f) := by
  induction A generalizing B d F with
  | stop => exact ⟨B, hB, fun f => eval_const hB (f PUnit.unit), fun _ => rfl⟩
  | @draw l v p next ih =>
    obtain ⟨B', ok, avg⟩ := splice ex hA.1 hB (by simp at room; omega)
    have sub (x : W) : ∃ C : Program W (l ++ b), p x ≠ 0 →
        C.Valid (K := K) (d-1) (insert x F) ∧
        (∀ f, C.eval (fun t => f (split l b t).1) = (next x).eval f) ∧
        (∀ f, C.eval (fun t => f (split l b t).2) = (B' x).eval f) := by
      by_cases hx : p x = 0
      · exact ⟨dummy _, fun h => (h hx).elim⟩
      · obtain ⟨C, hc⟩ := ih x (hA.2 x hx) (ok x hx) (by simp at room; omega)
        exact ⟨C, fun _ => hc⟩
    choose C hC using sub
    refine ⟨.draw v p C, ⟨hA.1, fun x hx => (hC x hx).1⟩, ?_, ?_⟩
    · intro f
      apply sum_congr rfl; intro x _
      by_cases hx : p x = 0
      · simp [hx]
      · exact congrArg (p x * ·) ((hC x hx).2.1 (fun t => f (x,t)))
    · intro f
      rw [← avg f]; apply sum_congr rfl; intro x _
      by_cases hx : p x = 0
      · simp [hx]
      · exact congrArg (p x * ·) ((hC x hx).2.2 f)

end Program
end
end Erdos548.Diffuse.Apex
