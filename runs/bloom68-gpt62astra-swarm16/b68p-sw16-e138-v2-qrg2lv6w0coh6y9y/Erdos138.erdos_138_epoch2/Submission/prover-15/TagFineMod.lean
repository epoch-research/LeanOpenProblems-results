import Submission.TagFineDefs

/-!
# The modular quadratic table

All local tests are indexed by a tag, a prefix length, a bit, and three bounded
coefficient representatives. The global tests see the very same keys `(tag, residue)`.
-/

namespace Erdos138.TagFine

open Finset

universe v w
variable {T : Type v} {E : Type w}

/-- A nondegenerate quadratic modulo a prime takes each value at most twice on a
prefix of length at most the modulus. Coefficients and the target may be arbitrary integers. -/
theorem mod_quad_fiber_card_le_two (p ℓ : ℕ) (hp : p.Prime) (hℓ : ℓ ≤ p)
    (a d c y : ℤ) (ha : a % (p : ℤ) ≠ 0) :
    ((range ℓ).filter (fun j : ℕ => (a * (j : ℤ)^2 + d*j + c) % (p : ℤ) = y)).card ≤ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ≠ 0 := fun h =>
    ha (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h))
  let P : Polynomial (ZMod p) := Polynomial.C (a : ZMod p) * Polynomial.X^2 +
    Polynomial.C (d : ZMod p) * Polynomial.X + Polynomial.C ((c : ZMod p) - (y : ZMod p))
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_quadratic ha'
  have hP : P ≠ 0 := by
    intro h
    simp [h] at hdeg
  let S := (range ℓ).filter (fun j : ℕ => (a * (j : ℤ)^2 + d*j + c) % (p : ℤ) = y)
  have hlt {j : ℕ} (hj : j ∈ S) : j < p :=
    (mem_range.mp (mem_filter.mp hj).1).trans_le hℓ
  have hinj : Set.InjOn (fun j : ℕ => (j : ZMod p)) (↑S) := by
    intro i hi j hj hij
    simpa only [ZMod.val_cast_of_lt (hlt hi), ZMod.val_cast_of_lt (hlt hj)] using
      congrArg ZMod.val hij
  change S.card ≤ 2
  rw [← card_image_of_injOn hinj, ← hdeg]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  change x ∈ S.image (fun j : ℕ => (j : ZMod p)) at hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have hcast := congrArg (fun n : ℤ => (n : ZMod p)) (mem_filter.mp hj).2
  change (((a * (j : ℤ)^2 + d*j + c) % (p : ℤ) : ℤ) : ZMod p) = (y : ZMod p) at hcast
  rw [ZMod.intCast_mod] at hcast
  push_cast at hcast
  apply (Polynomial.mem_roots hP).2
  simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  linear_combination hcast

/-- All local indices, including the ones later discarded by `modSelected`. -/
private abbrev ModIndex (T : Type v) (k pMax : ℕ) :=
  T × Fin (k+1) × Bool × Fin pMax × Fin pMax × Fin pMax

private def modLocal {k pMax : ℕ} (p : T → ℕ) : ModIndex T k pMax → Test (T × ℤ)
  | (t, ℓ, z, a, d, c) =>
    ⟨range ℓ.val, (fun j => (t, ((a.val : ℤ) * (j : ℤ)^2 + (d.val : ℤ)*j + c.val) % (p t : ℤ))),
      fun _ => z⟩

private noncomputable def modSelected [Fintype T] {k pMax : ℕ} (s : ℕ) (p : T → ℕ) :
    Finset (ModIndex T k pMax) := by
  classical
  exact univ.filter (fun (t, ℓ, _, a, _, _) => s ≤ ℓ.val ∧ (a.val : ℤ) % (p t : ℤ) ≠ 0)

private theorem modLocal_two [Fintype T] {k s pMax : ℕ} {p : T → ℕ}
    (hp : ∀ t, (p t).Prime ∧ k < p t ∧ p t ≤ pMax) :
    ∀ x ∈ modSelected (k := k) (pMax := pMax) s p, (modLocal p x).two := by
  classical
  rintro ⟨t, ℓ, z, a, d, c⟩ hx ⟨t', y⟩
  have ha : (a.val : ℤ) % (p t : ℤ) ≠ 0 := (mem_filter.mp hx).2.2
  have hℓ : ℓ.val ≤ p t := (Nat.le_of_lt_succ ℓ.isLt).trans (hp t).2.1.le
  refine (card_le_card (t := (range ℓ.val).filter (fun j : ℕ =>
    ((a.val : ℤ) * (j : ℤ)^2 + (d.val : ℤ)*j + c.val) % (p t : ℤ) = y)) ?_).trans
    (mod_quad_fiber_card_le_two (p t) ℓ.val (hp t).1 hℓ _ _ _ y ha)
  intro i hi
  simp only [mem_filter] at hi ⊢
  exact ⟨hi.1, congrArg Prod.snd hi.2⟩

/-- Canonical coefficients in `Fin pMax` for the test at a particular tag. -/
private def modRep (p pMax : ℕ) (hp : 0 < p) (hb : p ≤ pMax) (a : ℤ) : Fin pMax :=
  ⟨(a % (p : ℤ)).toNat,
    ((Int.toNat_lt (Int.emod_nonneg a (by exact_mod_cast hp.ne'))).2
      (Int.emod_lt_of_pos a (by exact_mod_cast hp))).trans_le hb⟩

private theorem modRep_val (p pMax : ℕ) (hp : 0 < p) (hb : p ≤ pMax) (a : ℤ) :
    ((modRep p pMax hp hb a).val : ℤ) = a % (p : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hp.ne'))

private theorem modLocal_sum_le [Fintype T] {k s pMax : ℕ} (R : ℕ) (p : T → ℕ) :
    (∑ x ∈ modSelected (k := k) (pMax := pMax) s p,
      Real.exp (-((modLocal p x).s.card : ℝ) / (8*R))) ≤
    (Fintype.card T : ℝ) * (k+1) * 2 * (pMax : ℝ)^3 * Real.exp (-(s : ℝ) / (8*R)) := by
  classical
  let ss := modSelected (k := k) (pMax := pMax) s p
  have hlen : ∀ x ∈ ss, s ≤ (modLocal p x).s.card := by
    rintro ⟨t, ℓ, z, a, d, c⟩ hx
    simpa only [modLocal, card_range] using! (mem_filter.mp hx).2.1
  have hc : ss.card ≤ Fintype.card T * (k+1) * 2 * pMax^3 := calc
    ss.card ≤ Fintype.card (ModIndex T k pMax) := card_le_univ ss
    _ = _ := by simp [ModIndex, pow_succ, mul_assoc]
  calc
    _ ≤ ∑ _x ∈ ss, Real.exp (-(s : ℝ) / (8*R)) := by
      apply sum_le_sum
      intro x hx
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast hlen x hx)) (by positivity)
    _ = (ss.card : ℝ) * Real.exp (-(s : ℝ) / (8*R)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le

private theorem modGlobal_sum_le (ee : Finset E) (k R : ℕ) (good : E → Finset ℕ)
    (hgood : ∀ e ∈ ee, good e ⊆ range k) (u : ℝ) :
    (∑ e ∈ ee, (2 : ℝ)^(good e).card / (R : ℝ)^(u/2)) ≤
    ee.card * (2 : ℝ)^k / (R : ℝ)^(u/2) := by
  calc
    _ ≤ ∑ _e ∈ ee, (2 : ℝ)^k / (R : ℝ)^(u/2) := by
      apply sum_le_sum
      intro e he
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_right₀ (by norm_num)
      simpa using card_le_card (hgood e he)
    _ = _ := by simp [mul_div_assoc]

private theorem modLocal_all [Fintype T] {k s R pMax : ℕ} (p : T → ℕ)
    (hp : ∀ t, 0 < p t ∧ p t ≤ pMax) (U : T × ℤ → Bool)
    (hU : ∀ x ∈ modSelected (k := k) (pMax := pMax) s p,
      ((modLocal p x).s.card : ℝ) / (8*R) ≤ (modLocal p x).matches U) :
    ∀ t (A D C : ℤ), A % (p t : ℤ) ≠ 0 → ∀ ℓ : ℕ, s ≤ ℓ → ℓ ≤ k → ∀ z : Bool,
      (ℓ : ℝ) / (8*R) ≤ (bitcount ℓ (fun j => U (t, (A*(j : ℤ)^2 + D*j + C) % (p t : ℤ))) z : ℝ) := by
  classical
  intro t A D C hA ℓ hs hle z
  let rep := modRep (p t) pMax (hp t).1 (hp t).2
  have hrep (a : ℤ) : ((rep a).val : ℤ) = a % (p t : ℤ) := modRep_val _ _ _ _ a
  let idx : ModIndex T k pMax := (t, ⟨ℓ, Nat.lt_succ_of_le hle⟩, z, rep A, rep D, rep C)
  have hidx : idx ∈ modSelected s p := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, hs, ?_⟩
    simpa only [hrep, Int.emod_emod] using! hA
  have hpoly (j : ℕ) : (((rep A).val : ℤ)*(j : ℤ)^2 + ((rep D).val : ℤ)*j + (rep C).val) % (p t : ℤ) =
      (A*(j : ℤ)^2 + D*j + C) % (p t : ℤ) := by
    rw [hrep A, hrep D, hrep C]
    exact (((Int.mod_modEq A _).mul (Int.ModEq.refl _)).add
      ((Int.mod_modEq D _).mul (Int.ModEq.refl _))).add (Int.mod_modEq C _)
  simpa only [idx, modLocal, card_range, Test.matches, bitcount, hpoly] using hU idx hidx

open scoped Classical in
/-- D1: choose a sparse modular flip table preserving every designated global test,
while both bits occur frequently along every nondegenerate modular quadratic prefix. -/
theorem exists_modTable [Fintype T] (hJ : JointTable.{v,v,w}) (ee : Finset E)
    (k s R pMax : ℕ) (hR : 2 ≤ R) (hs : 1 ≤ s) (hsk : s ≤ k) (p : T → ℕ)
    (hp : ∀ t, (p t).Prime ∧ k < p t ∧ p t ≤ pMax) (_b : T → Bool)
    (wk : E → ℕ → T) (qv : E → ℕ → ℤ) (good : E → Finset ℕ)
    (hgood : ∀ e ∈ ee, good e ⊆ range k)
    (htwo : ∀ e ∈ ee, ∀ x : T × ℤ,
      ((good e).filter (fun i => (wk e i, qv e i % (p (wk e i) : ℤ)) = x)).card ≤ 2)
    (u : ℝ) (hsum : (Fintype.card T : ℝ) * (k+1) * 2 * (pMax : ℝ)^3 * Real.exp (-(s : ℝ) / (8*R)) +
      ee.card * (2 : ℝ)^k / (R : ℝ)^(u/2) < 1) :
    ∃ U : T × ℤ → Bool,
      (∀ e ∈ ee, (((good e).filter (fun i => U (wk e i, qv e i % (p (wk e i) : ℤ)) = true)).card : ℝ) < u) ∧
      (∀ t (A D C : ℤ), A % (p t : ℤ) ≠ 0 → ∀ ℓ : ℕ, s ≤ ℓ → ℓ ≤ k → ∀ z : Bool,
        (ℓ : ℝ) / (8*R) ≤ (bitcount ℓ (fun j => U (t, (A*(j : ℤ)^2 + D*j + C) % (p t : ℤ))) z : ℝ)) := by
  classical
  let globals (e : E) : Test (T × ℤ) :=
    ⟨good e, (fun i => (wk e i, qv e i % (p (wk e i) : ℤ))), fun _ => true⟩
  have hg : ∀ e ∈ ee, (globals e).two := by
    intro e he x
    simpa only [globals] using htwo e he x
  obtain ⟨U, hlocal, hglobal⟩ := hJ R hR (modLocal p) globals (modSelected s p) ee u
    (modLocal_two (s := s) hp) hg ((add_le_add (modLocal_sum_le (k := k) (s := s) (pMax := pMax) R p)
      (modGlobal_sum_le ee k R good hgood u)).trans_lt hsum)
  have hmod (t : T) : 0 < p t ∧ p t ≤ pMax := ⟨(hs.trans hsk).trans (hp t).2.1.le, (hp t).2.2⟩
  exact ⟨U, hglobal, modLocal_all p hmod U hlocal⟩

end Erdos138.TagFine
