import Submission.E101.Field.CriticalPeriod
import Mathlib

/-! # Open comparison paths and signed critical periods

An edge keeps its third witness, even when another edge has the same two
endpoints. `ClosedIn` tests precisely `Critical.ComparisonCycle.period`, not
products around simple cycles or just cross-ratios inside a pencil.
-/

namespace E101.Periods
open Critical
noncomputable section

/-- The fixed, countable subfield of real algebraic numbers. -/
abbrev k₀ : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield

theorem mem_k₀ {a : ℝ} : a ∈ k₀ ↔ IsAlgebraic ℚ a := mem_algebraicClosure_iff

instance : Countable k₀ := by
  change Set.Countable (k₀ : Set ℝ)
  simpa only [show (k₀ : Set ℝ) = {a | IsAlgebraic ℚ a} from Set.ext fun _ => mem_k₀] using
    Algebraic.countable ℚ ℝ

abbrev Edges (W : Type*) := W → W → W → Prop
abbrev Step (W : Type*) := W × W × W
abbrev Path (W : Type*) := List (Step W)
variable {W W' : Type*}

def gain (v : W → ℝ) (i j k : W) : ℝ := (v i - v k) / (v j - v k)

def ClosedIn (K : Subfield ℝ) (E : Edges W) (v : W → ℝ) : Prop :=
  ∀ {n : ℕ} (c : ComparisonCycle W n), (∀ e, E (c.wire e) (c.target e) (c.third e)) →
    c.period v ∈ K

def SymmetricEdges (E : Edges W) : Prop := ∀ ⦃i j k⦄, E i j k → E j i k

def RegularEdges (E : Edges W) (v : W → ℝ) : Prop := ∀ ⦃i j k⦄, E i j k → gain v i j k ≠ 0

namespace Path

/-- A list goes **from** `i` **to** `j`. The empty path is legal only on the diagonal. -/
def On (E : Edges W) (i : W) : Path W → W → Prop
  | [], j => i = j
  | (a,b,k)::p, j => i = a ∧ E a b k ∧ On E b p j

def weight (v : W → ℝ) (p : Path W) : ℝ := (p.map fun (a,b,k) => gain v a b k).prod

@[simp] theorem weight_nil (v : W → ℝ) : weight v [] = 1 := rfl
@[simp] theorem weight_cons (v : W → ℝ) (a b k : W) (p : Path W) :
    weight v ((a,b,k)::p) = gain v a b k * weight v p := rfl
@[simp] theorem weight_append (v : W → ℝ) (p q : Path W) :
    weight v (p ++ q) = weight v p * weight v q := by simp [weight]

variable {E : Edges W} {v : W → ℝ} {p q : Path W} {i j k : W}

theorem single (h : E i j k) : On E i [(i,j,k)] j := ⟨rfl,h,rfl⟩

theorem On.append (hp : On E i p j) (hq : On E j q k) : On E i (p ++ q) k := by
  induction p generalizing i with
  | nil => exact (show i = j from hp) ▸ hq
  | cons e p ih => exact ⟨hp.1,hp.2.1,ih hp.2.2⟩

def back : Path W → Path W
  | [] => []
  | (a,b,k)::p => back p ++ [(b,a,k)]

@[simp] theorem length_back (p : Path W) : p.back.length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [back,ih]

theorem On.back (hs : SymmetricEdges E) (hp : On E i p j) : On E j (Path.back p) i := by
  induction p generalizing i with
  | nil => exact (show i = j from hp).symm
  | cons e p ih => exact hp.1 ▸ (ih hp.2.2).append (single (hs hp.2.1))

theorem weight_back (v : W → ℝ) (p : Path W) : weight v (back p) = (weight v p)⁻¹ := by
  induction p with
  | nil => simp [back]
  | cons e p ih => rcases e with ⟨a,b,k⟩; simp [back,ih,gain]

theorem On.weight_ne (hr : RegularEdges E v) (hp : On E i p j) : weight v p ≠ 0 := by
  induction p generalizing i with
  | nil => exact one_ne_zero
  | cons e p ih => exact mul_ne_zero (hr hp.2.1) (ih hp.2.2)

/-- The endpoint equalities, including the seam, are checked *before* invoking the critical theorem. -/
private theorem reads {p : Path W} (hp : On E i p j) (a : Fin p.length) :
    E p[a.val].1 p[a.val].2.1 p[a.val].2.2 ∧
    (a.val = 0 → p[a.val].1 = i) ∧
    (∀ h : a.val + 1 < p.length, p[a.val+1].1 = p[a.val].2.1) ∧
    (a.val + 1 = p.length → j = p[a.val].2.1) := by
  induction p generalizing i with
  | nil => exact a.elim0
  | cons e p ih =>
    rcases a with ⟨_ | n, hn⟩
    · refine ⟨hp.2.1,fun _ => hp.1.symm,?_,?_⟩
      · intro h; exact (ih hp.2.2 ⟨0,by simpa using h⟩).2.1 rfl
      · intro h; cases p with
        | nil => exact hp.2.2.symm
        | cons => simp at h
    · have H := ih hp.2.2 ⟨n,by simpa using hn⟩
      exact ⟨H.1,by simp,fun h => H.2.2.1 (by simpa using h),fun h => H.2.2.2 (by simpa using h)⟩

private theorem rotate_val {n : ℕ} (a : Fin n) :
    (finRotate n a).val = if a.val+1 < n then a.val+1 else 0 := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    rcases a with ⟨a,ha⟩
    by_cases h : a < n
    · simp [finRotate_of_lt h,h]
    · obtain rfl : a = n := by omega
      rw [finRotate_last']; simp

theorem On.closed_weight {K : Subfield ℝ}
    (h : ∀ c : ComparisonCycle W p.length, (∀ e, E (c.wire e) (c.target e) (c.third e)) → c.period v ∈ K) (hp : On E i p i) : weight v p ∈ K := by
  let c : ComparisonCycle W p.length := ⟨fun a => p[a.val].1,fun a => p[a.val].2.2⟩
  have ht (a : Fin p.length) : c.target a = p[a.val].2.1 := by
    by_cases ha : a.val+1 < p.length
    · have e : (finRotate p.length a).val = a.val+1 := by rw [rotate_val,if_pos ha]
      change p[(finRotate p.length a).val].1 = _
      simpa only [e] using (reads hp a).2.2.1 ha
    · have e : (finRotate p.length a).val = 0 := by rw [rotate_val,if_neg ha]
      have ha' := a.isLt
      change p[(finRotate p.length a).val].1 = _
      simpa only [e] using ((reads hp ⟨0,by omega⟩).2.1 rfl).trans ((reads hp a).2.2.2 (by omega))
  have H := h c fun a => ht a ▸ (reads hp a).1
  unfold ComparisonCycle.period ComparisonCycle.gain at H
  simp_rw [ht] at H
  change (∏ a : Fin p.length, gain v p[a.val].1 p[a.val].2.1 p[a.val].2.2) ∈ K at H
  rw [← List.prod_ofFn] at H
  unfold weight
  conv in List.map _ p => arg 2; rw [← List.ofFn_get p]
  rw [List.map_ofFn]; exact H

/-- Reindexing can move every label; a graph map need not preserve its root enumeration. -/
def relabel (f : W → W') (p : Path W) : Path W' := p.map fun (a,b,k) => (f a,f b,f k)

theorem On.relabel {E' : Edges W'} (f : W → W') (hf : ∀ ⦃a b k⦄, E a b k → E' (f a) (f b) (f k))
    (hp : On E i p j) : On E' (f i) (Path.relabel f p) (f j) := by
  induction p generalizing i with
  | nil => exact congrArg f hp
  | cons e p ih => exact ⟨congrArg f hp.1,hf hp.2.1,ih hp.2.2⟩

end Path

end
end E101.Periods
