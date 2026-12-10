import Mathlib

/-! # Partial Latin tables and data for group reconstruction -/

namespace NonFano.Latin
open Finset

structure Table (q : ℕ) where
  cell : Fin q → Fin q → Option (Fin q)
  rowInj : ∀ {r x y s}, cell r x = some s → cell r y = some s → x = y
  colInj : ∀ {r t x s}, cell r x = some s → cell t x = some s → r = t

def Success {q : ℕ} (T : Table q) (s t x : Fin q) : Prop :=
  ∃ z y w, T.cell s x = some y ∧ T.cell t z = some y ∧ T.cell s z = some w ∧ T.cell t x = some w

open scoped Classical in
noncomputable def successCount {q : ℕ} (T : Table q) : ℕ :=
  (Finset.univ.filter fun a : Fin q × Fin q × Fin q => Success T a.1 a.2.1 a.2.2).card

abbrev Perm (q : ℕ) := Equiv.Perm (Fin q)

def ham {q : ℕ} (u v : Perm q) : ℕ := hammingDist (fun x => u x) (fun x => v x)
noncomputable def pd {q : ℕ} (u v : Perm q) : ℝ := (ham u v : ℝ) / q

@[simp] lemma ham_self {q : ℕ} (u : Perm q) : ham u u = 0 := hammingDist_self _
lemma ham_symm {q : ℕ} (u v : Perm q) : ham u v = ham v u := hammingDist_comm ..
lemma ham_triangle {q : ℕ} (u v w : Perm q) : ham u w ≤ ham u v + ham v w := hammingDist_triangle ..
@[simp] lemma ham_mul_left {q : ℕ} (a u v : Perm q) : ham (a*u) (a*v) = ham u v := by
  unfold ham
  exact hammingDist_comp _ (fun _ => a.injective)
@[simp] lemma ham_mul_right {q : ℕ} (a u v : Perm q) : ham (u*a) (v*a) = ham u v := by
  unfold ham hammingDist
  apply Finset.card_bij' (fun x _ => a x) (fun x _ => a.symm x)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hx).2
  · simp
  · simp

@[simp] lemma pd_self {q : ℕ} (u : Perm q) : pd u u = 0 := by simp [pd]
lemma pd_symm {q : ℕ} (u v : Perm q) : pd u v = pd v u := by rw [pd,pd,ham_symm]
lemma pd_triangle {q : ℕ} (u v w : Perm q) : pd u w ≤ pd u v + pd v w := by
  unfold pd
  rw [←add_div, ←Nat.cast_add]
  gcongr
  exact_mod_cast ham_triangle u v w
@[simp] lemma pd_mul_left {q : ℕ} (a u v : Perm q) : pd (a*u) (a*v) = pd u v := by simp [pd]
@[simp] lemma pd_mul_right {q : ℕ} (a u v : Perm q) : pd (u*a) (v*a) = pd u v := by simp [pd]

open scoped Classical in
noncomputable def holes {q : ℕ} (D : Finset (Fin q × Fin q)) : ℕ := q^2 - D.card

/-- Normalized row permutations `g`, column padding `p`, and their three global error bounds. -/
structure ApproxData (q E : ℕ) where
  g : Fin q → Perm q
  p : Fin q → Perm q
  D : Finset (Fin q × Fin q)
  agree : ∀ s x, (s,x) ∈ D → p x s = g s x
  holeBound : q * holes D ≤ E
  invBound : q * ∑ s, ham (g s * g s) 1 ≤ E
  commBound : (∑ a, ∑ b, ham (g a * g b) (g b * g a)) ≤ 3 * E

open scoped Classical in
noncomputable def badPairs {q : ℕ} (g : Fin q → Perm q) (B : Finset (Fin q)) : ℕ :=
  ((univ : Finset (Fin q × Fin q)).filter fun ab => ¬∃ c ∈ B, 100 * ham (g ab.1 * g ab.2) (g c) ≤ q).card

open scoped Classical in
structure RoundData (q : ℕ) where
  P : Finset (Perm q)
  A : Finset (Perm q)
  sub : A ⊆ P
  cardP : P.card ≤ q
  large : 99*q ≤ 100*A.card
  sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (3:ℝ)/4 ≤ pd x y
  invol : ∀ x ∈ A, pd (x*x) 1 ≤ (1:ℝ)/8
  dense : ∀ x ∈ A, 99 * P.card ≤ 100 * (P.filter fun y => ∃ z ∈ P, pd (x*y) z ≤ (1:ℝ)/100).card

open scoped Classical in
noncomputable def words {q : ℕ} (D : RoundData q) : Finset (Perm q) :=
  (D.A ×ˢ D.A).image fun ab => ab.1 * ab.2⁻¹

open scoped Classical in
structure WordFacts {q : ℕ} (D : RoundData q) : Prop where
  gap : ∀ u ∈ words D, ∀ v ∈ words D, pd u v ≤ (1:ℝ)/10 ∨ (3:ℝ)/5 ≤ pd u v
  round : ∀ u ∈ words D, ∀ v ∈ words D, ∃ w ∈ words D, pd (u*v) w ≤ (1:ℝ)/20
  embed : ∀ u ∈ D.A, ∃ w ∈ words D, pd u w ≤ (1:ℝ)/50
  repr : ∀ w ∈ words D, 4*q ≤ 5 * ((D.A ×ˢ D.A).filter fun ab => pd w (ab.1 * ab.2⁻¹) ≤ (1:ℝ)/10).card

end NonFano.Latin
