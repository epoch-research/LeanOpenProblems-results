import Mathlib.Tactic

/-! Kernel-only integer scalar certificate, using a deliberately enlarged
histogram envelope. This file contains no floating-point evaluation. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar
noncomputable section

def beta : ℕ → ℕ
  | 1 => 0 | 2 => 50 | 3 => 100 | 4 => 67 | 5 => 94
  | 6 => 115 | 7 => 130 | 8 => 148 | 9 => 166 | 10 => 184
  | _ => 100

/-- Explicit kernel list recursor, without an auxiliary executable recursion. -/
noncomputable def dot (w : ℕ → ℕ) (r : ℕ) (h : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ f j => w j*a+f (j+1)) h r

@[simp] theorem dot_nil (w : ℕ → ℕ) (r : ℕ) : dot w r [] = 0 := rfl
@[simp] theorem dot_cons (w : ℕ → ℕ) (r a : ℕ) (h : List ℕ) :
    dot w r (a :: h) = w r*a + dot w (r+1) h := rfl

def envelope (s inc n₁ n₂ n₃ : ℕ) : ℕ := inc +
  if s ≤ 3 then n₂*(n₂-1) + 2*n₂*(s-n₁-n₂) + 2*n₃*(n₃-1)
  else 2*(n₂+n₃)

def bound (h : List ℕ) : ℕ :=
  envelope h.sum (dot (fun r => r-1) 1 h) (h.getD 0 0) (h.getD 1 0) (h.getD 2 0)

def z (h : List ℕ) : ℕ :=
  h.sum * (300 + (if h.sum = 3 then 0 else 15) + beta h.sum) - dot beta 1 h

def Valid (h : List ℕ) : Prop := h.sum = 0 ∨
  (0 < z h ∧ bound h ≤ 9*h.sum^2 ∧
    z h ^ 2 * (h.sum^2 + bound h) ≤
      27*h.sum^2*(10000*h.sum^2 - (bound h - 2*h.sum^2)))
instance (h : List ℕ) : Decidable (Valid h) := by unfold Valid; infer_instance

/-- All length-k histograms of total at most fuel, including zero counts. -/
noncomputable def histograms : ℕ → ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => [[]])
    (fun _ f fuel => (List.range (fuel+1)).flatMap fun a =>
      (f (fuel-a)).map (a :: ·))

@[simp] theorem histograms_zero (fuel : ℕ) : histograms 0 fuel = [[]] := rfl
@[simp] theorem histograms_succ (k fuel : ℕ) : histograms (k+1) fuel =
    (List.range (fuel+1)).flatMap (fun a => (histograms k (fuel-a)).map (a :: ·)) := rfl

theorem mem_histograms {k fuel : ℕ} {h : List ℕ} :
    h ∈ histograms k fuel ↔ h.length = k ∧ h.sum ≤ fuel := by
  induction k generalizing h fuel with
  | zero =>
    cases h <;> simp [histograms]
  | succ k ih =>
    cases h with
    | nil => simp [histograms]
    | cons a h =>
      simp only [histograms, List.mem_flatMap, List.mem_range, List.mem_map,
        List.cons.injEq, List.length_cons, List.sum_cons]
      constructor
      · rintro ⟨b, hb, t, ht, he, hth⟩
        subst b; subst t
        obtain ⟨hl, hs⟩ := ih.mp ht
        exact ⟨by omega, by omega⟩
      · rintro ⟨hl, hs⟩
        refine ⟨a, by omega, h, ih.mpr ⟨by omega, by omega⟩, rfl, rfl⟩

theorem of_all_valid {k fuel : ℕ} {pre h : List ℕ}
    (hc : (histograms k fuel).all (fun t => decide (Valid (pre ++ t))) = true)
    (hl : h.length = k) (hs : h.sum ≤ fuel) : Valid (pre ++ h) := by
  exact of_decide_eq_true (List.all_eq_true.mp hc h (mem_histograms.mpr ⟨hl,hs⟩))


theorem all_cons (k fuel : ℕ) (pre : List ℕ)
    (h : ∀ a, a ≤ fuel → (histograms k (fuel-a)).all
      (fun t => decide (Valid ((pre ++ [a]) ++ t))) = true) :
    (histograms (k+1) fuel).all (fun t => decide (Valid (pre ++ t))) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  have hx := List.all_eq_true.mp (h a (by have := List.mem_range.mp ha; omega)) u hu
  simpa using hx


end
end Density160.Scalar
