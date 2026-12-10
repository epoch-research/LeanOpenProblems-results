import Submission.TagFineDefs

/-!
# The final sparse table on integer quadratic profiles

The local key is the pair `(tag, value)`, not the index in the profile. A slot asking
for final bit `z` requests the table bit `g(key) ^^ z`. A positive match count is enough
to supply an index of the requested color.
-/

namespace Erdos138.TagFine

open Finset

universe v w
variable {T : Type v} {E : Type w}

/-- A nonconstant quadratic with nonzero leading coefficient over the integers takes a
prescribed value at most twice on any prefix of natural indices. -/
theorem int_quad_fiber_card_le_two (ℓ : ℕ) (a d c y : ℤ) (ha : a ≠ 0) :
    ((range ℓ).filter (fun j : ℕ => a * (j : ℤ)^2 + d*j + c = y)).card ≤ 2 := by
  classical
  have collision (i j : ℕ) (hij : i ≠ j)
      (h : a*(i : ℤ)^2 + d*i + c = a*(j : ℤ)^2 + d*j + c) :
      a*((i : ℤ) + j) + d = 0 := by
    have hprod : ((i : ℤ) - j) * (a*((i : ℤ) + j) + d) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hij))
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.mp h
  have e₁ := collision i j hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have e₂ := collision i k hik ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  exact hjk <| Int.ofNat_inj.mp <| add_left_cancel <|
    mul_left_cancel₀ ha (add_right_cancel (e₁.trans e₂.symm))

private abbrev IntIndex (T : Type v) := T × Bool × ℤ × ℤ × ℤ

private def intKey : IntIndex T → ℕ → T × ℤ
  | (t, _, a, d, c), j => (t, a * (j : ℤ)^2 + d*j + c)

private def intLocal (Ulen : ℕ) (g : T × ℤ → Bool) (x : IntIndex T) : Test (T × ℤ) :=
  ⟨range Ulen, intKey x, fun j => xor (g (intKey x j)) x.2.1⟩

private def intBox (X : ℕ) : Finset ℤ := Icc (-(2*(X : ℤ))) (2*(X : ℤ))

private noncomputable def intSelected [Fintype T] (X : ℕ) : Finset (IntIndex T) := by
  classical
  exact (univ ×ˢ (univ ×ˢ (intBox X ×ˢ (intBox X ×ˢ intBox X)))).filter (fun x => x.2.2.1 ≠ 0)

private theorem intSelected_mem [Fintype T] (X : ℕ) (t : T) (z : Bool) (a d c : ℤ)
    (ha : 1 ≤ a) (hax : a ≤ X) (hd : |d| ≤ 2*(X : ℤ)) (hc : |c| ≤ X) :
    (t, z, a, d, c) ∈ intSelected X := by
  classical
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  simp only [intSelected, intBox, mem_filter, mem_product, mem_univ, true_and, mem_Icc]
  omega

private theorem intSelected_card_le [Fintype T] (X : ℕ) :
    (intSelected (T := T) X).card ≤ Fintype.card T * 2 * (4*X+1)^3 := by
  classical
  have hbox : (intBox X).card = 4*X+1 := by rw [intBox, Int.card_Icc]; omega
  refine (card_filter_le _ _).trans_eq ?_
  simp only [card_product, card_univ, Fintype.card_bool, hbox]
  ring

private theorem intLocal_two [Fintype T] (X Ulen : ℕ) (g : T × ℤ → Bool) :
    ∀ x ∈ intSelected X, (intLocal Ulen g x).two := by
  classical
  rintro ⟨t, z, a, d, c⟩ hx ⟨t', y⟩
  have ha : a ≠ 0 := (mem_filter.mp hx).2
  refine (card_le_card (t := (range Ulen).filter
    (fun j : ℕ => a*(j : ℤ)^2 + d*j + c = y)) ?_).trans
      (int_quad_fiber_card_le_two Ulen a d c y ha)
  intro j hj
  simp only [mem_filter] at hj ⊢
  exact ⟨hj.1, congrArg Prod.snd hj.2⟩

private theorem intLocal_sum_le [Fintype T] (X Ulen R0 : ℕ) (g : T × ℤ → Bool) :
    (∑ x ∈ intSelected X, Real.exp (-((intLocal Ulen g x).s.card : ℝ) / (8*R0))) ≤
      (Fintype.card T : ℝ) * 2 * (4*(X : ℝ)+1)^3 * Real.exp (-(Ulen : ℝ) / (8*R0)) := by
  classical
  simp only [intLocal, card_range, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast intSelected_card_le (T := T) X) (Real.exp_pos _).le

open scoped Classical in
/-- D2: on each global edge fewer than `u` slots are flipped, while each bounded integer
quadratic profile at each tag contains both bits after correcting the given coloring `g`. -/
theorem exists_intTable [Fintype T] (hJ : JointTable.{v,v,w}) (ee : Finset E)
    (k X Ulen R0 : ℕ) (hR : 2 ≤ R0) (_hX : 0 < X) (hU : 0 < Ulen) (_hUk : Ulen ≤ k)
    (g : T × ℤ → Bool) (wk : E → ℕ → T) (qv : E → ℕ → ℤ)
    (htwo : ∀ e ∈ ee, ∀ x : T × ℤ,
      ((range k).filter (fun i => (wk e i, qv e i) = x)).card ≤ 2)
    (u : ℝ) (hsum :
      (Fintype.card T : ℝ) * 2 * (4*(X : ℝ)+1)^3 * Real.exp (-(Ulen : ℝ) / (8*R0)) +
      ee.card * (2 : ℝ)^k / (R0 : ℝ)^(u/2) < 1) :
    ∃ V : T × ℤ → Bool,
      (∀ e ∈ ee, (((range k).filter (fun i => V (wk e i, qv e i) = true)).card : ℝ) < u) ∧
      (∀ t (A D C : ℤ), 1 ≤ A → A ≤ (X : ℤ) → |D| ≤ 2*(X : ℤ) → |C| ≤ (X : ℤ) →
        ∀ z : Bool, ∃ j : ℕ, j < Ulen ∧
          xor (g (t, A*(j : ℤ)^2 + D*j + C)) (V (t, A*(j : ℤ)^2 + D*j + C)) = z) := by
  classical
  let globals (e : E) : Test (T × ℤ) :=
    ⟨range k, fun i => (wk e i, qv e i), fun _ => true⟩
  have hg : ∀ e ∈ ee, (globals e).two := by
    intro e he x
    simpa only [globals] using htwo e he x
  have hcost : (∑ e ∈ ee, (2 : ℝ)^(globals e).s.card / (R0 : ℝ)^(u/2)) =
      ee.card * (2 : ℝ)^k / (R0 : ℝ)^(u/2) := by simp [globals, mul_div_assoc]
  obtain ⟨V, hl, hv⟩ := hJ R0 hR (intLocal Ulen g) globals (intSelected X) ee u
    (intLocal_two X Ulen g) hg ((add_le_add (intLocal_sum_le X Ulen R0 g) hcost.le).trans_lt hsum)
  refine ⟨V, hv, ?_⟩
  intro t a d c ha hax hd hc z
  let x : IntIndex T := (t, z, a, d, c)
  have hx : x ∈ intSelected X := intSelected_mem X t z a d c ha hax hd hc
  have hm : (Ulen : ℝ) / (8*R0) ≤ ((intLocal Ulen g x).matches V : ℝ) := by
    simpa only [intLocal, card_range] using hl x hx
  have hRpos : 0 < R0 := by omega
  have hpos : (0 : ℝ) < (Ulen : ℝ) / (8*R0) := by positivity
  have hmpos : 0 < (intLocal Ulen g x).matches V := by exact_mod_cast hpos.trans_le hm
  unfold Test.matches at hmpos
  obtain ⟨j, hj⟩ := card_pos.mp hmpos
  simp only [mem_filter] at hj
  refine ⟨j, mem_range.mp hj.1, ?_⟩
  change xor (g (intKey x j)) (V (intKey x j)) = z
  rw [show V (intKey x j) = xor (g (intKey x j)) z from hj.2,
    ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

end Erdos138.TagFine
