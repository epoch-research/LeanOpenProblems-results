import Mathlib

/-! The integer packing and port invariants, from the one-port construction. -/

namespace OnePort

open scoped BigOperators

private theorem matching {κ : Type*} [Fintype κ] (pred : Equiv.Perm κ) (o : κ) (s : κ → ℤ)
    (h : ∀ i, i ≠ o → 0 < s i → 2*s i + s (pred i) ≤ 1) :
    (∑ i, s i) ≤ max (s o) 0 - max (-s (pred o)) 0 := by
  classical
  let P := fun i => max (s i) 0
  let N := fun i => max (-s i) 0
  have hsum : (∑ i, s i) = ∑ i, (P i - N (pred i)) := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp pred N, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [P, N]; omega)
  rw [hsum]
  calc
    _ ≤ ∑ i, (if i = o then P o - N (pred o) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hio : i = o
      · simp [hio]
      · simp only [if_neg hio]; dsimp [P, N]
        by_cases hi : 0 < s i
        · have := h i hio hi; omega
        · omega
    _ = _ := by simp [P, N]

private theorem no_alternation {κ : Type*} (f : κ → κ) (a : ℕ)
    (per : ∀ i, (f^[a+a+1]) i = i) (s : κ → ℤ)
    (hp : ∀ i, 0 < s i → s (f i) < 0) (hn : ∀ i, s i < 0 → 0 < s (f i)) :
    ∀ i, s i = 0 := by
  have even (k : ℕ) : ∀ i, 0 < s i → 0 < s ((f^[k+k]) i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i hi
      rw [show k.succ+k.succ=(k+k)+2 by omega, Function.iterate_add_apply]
      exact ih _ (hn _ (hp _ hi))
  have np (i : κ) : ¬ 0 < s i := by
    intro hi
    have hneg := hp _ (even a i hi)
    rw [← Function.iterate_succ_apply' f (a+a) i, per] at hneg
    omega
  intro i
  have h1 := np i
  have h2 := np (f i)
  have h3 := hn i
  omega

/-- s is the raw input sum, y is the doubled physical output. -/
structure Certified {α ι : Type*} [Zero α] (s : α → ℤ) (y : α → ι → ℤ) (p : ι) : Prop where
  cube : ∀ z, (∀ j, |y z j| ≤ 1) → z = 0
  port : ∀ (z : α) (e : ℤ), (e=1 ∨ e= -1) → 0 < e*s z →
    (∀ j, j ≠ p → e * y z j ≤ 1) → 2*(e*s z) ≤ e*y z p

theorem leaf : Certified (id : ℤ → ℤ) (fun z (_ : Unit) => 2*z) () := by
  constructor
  · intro z h
    have := abs_le.mp (h ())
    omega
  · intros; dsimp; ring_nf; rfl

variable {α ι κ : Type*} [Zero α] [DecidableEq ι] [Fintype κ]

/-- The sum term is added only at the old port. -/
def feed (s : α → ℤ) (y : α → ι → ℤ) (p : ι) (pred : Equiv.Perm κ)
    (z : κ → α) (j : κ × ι) : ℤ :=
  y (z j.1) j.2 + if j.2=p then s (z (pred j.1)) else 0

theorem step (s : α → ℤ) (y : α → ι → ℤ) (p : ι) (pred : Equiv.Perm κ) (o : κ)
    (a : ℕ) (per : ∀ i, ((pred : κ → κ)^[a+a+1]) i = i) (old : Certified s y p) :
    Certified (fun (z : κ → α) => ∑ i, s (z i)) (feed s y p pred) (o,p) := by
  constructor
  · intro z hy
    have nonport (i : κ) (j : ι) (hj : j ≠ p) : |y (z i) j| ≤ 1 := by
      simpa [feed, hj] using hy (i,j)
    have port (i : κ) : |y (z i) p + s (z (pred i))| ≤ 1 := by
      simpa [feed] using hy (i,p)
    have hp (i : κ) (hi : 0 < s (z i)) : s (z (pred i)) < 0 := by
      have h := old.port (z i) 1 (Or.inl rfl) (by simpa using hi) (fun j hj => by
        simpa using (abs_le.mp (nonport i j hj)).2)
      have h' := (abs_le.mp (port i)).2
      omega
    have hn (i : κ) (hi : s (z i) < 0) : 0 < s (z (pred i)) := by
      have h := old.port (z i) (-1) (Or.inr rfl) (by omega) (fun j hj => by
        have := (abs_le.mp (nonport i j hj)).1; omega)
      have h' := (abs_le.mp (port i)).1
      omega
    have hz := no_alternation (pred : κ → κ) a per (fun i => s (z i)) hp hn
    funext i
    apply old.cube
    intro j
    simpa [feed, hz] using hy (i,j)
  · intro z e he ht hy
    let u := fun i => e*s (z i)
    have hp (i : κ) (hu : 0 < u i) : 2*u i ≤ e*y (z i) p := by
      apply old.port (z i) e he hu
      intro j hj
      have h := hy (i,j) (by intro q; exact hj (congrArg Prod.snd q))
      simpa [feed, hj] using h
    have hmatch := matching pred o u (fun i hio hi => by
      have h := hy (i,p) (by intro q; exact hio (congrArg Prod.fst q))
      simp [feed, mul_add] at h
      have h' := hp i hi
      change 2*u i + e*s (z (pred i)) ≤ 1
      omega)
    have eqsum : (∑ i, u i) = e*(∑ i, s (z i)) := (Finset.mul_sum ..).symm
    rw [← eqsum] at ht ⊢
    have hpos : 0 < u o := by omega
    have ho := hp o hpos
    simp only [feed, ↓reduceIte, mul_add]
    change 2*(∑ i, u i) ≤ e*y (z o) p + u (pred o)
    omega

end OnePort
