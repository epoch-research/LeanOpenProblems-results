import Submission.Bounds

/-! ## Rationality in the interval between `K₂,₂` and `K₂,ₜ` -/

open Finset Filter SimpleGraph Asymptotics

namespace Erdos713

abbrev squareGraph := completeBipartiteGraph (Fin 2) (Fin 2)

section Field

variable (K : Type*) [Field K]

/-- The point `(x,y)` is adjacent to points on the line of slope `x`
with intercept `-y`, excluding the point itself. -/
def affine : SimpleGraph (K × K) where
  Adj u v := u ≠ v ∧ u.2 + v.2 = u.1 * v.1
  symm := ⟨fun u v h => ⟨Ne.symm h.1, by rw [add_comm, h.2, mul_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma affine_free : squareGraph.Free (affine K) := by
  rintro ⟨f⟩
  let p (i : Fin 2) := f (.inl i)
  let q (i : Fin 2) := f (.inr i)
  have he (i j : Fin 2) : (p i).2 + (q j).2 = (p i).1 * (q j).1 :=
    (f.toHom.map_adj (show squareGraph.Adj (.inl i) (.inr j) by simp [squareGraph])).2
  have h : ((p 0).1 - (p 1).1) * ((q 0).1 - (q 1).1) = 0 := by
    linear_combination -he 0 0 + he 1 0 + he 0 1 - he 1 1
  rcases mul_eq_zero.mp h with h|h
  · have hx := sub_eq_zero.mp h
    have h' := he 0 0
    rw [hx, ← he 1 0] at h'
    have hp : p 0 = p 1 := Prod.ext hx (add_right_cancel h')
    exact zero_ne_one (Sum.inl.inj (f.injective hp))
  · have hy := sub_eq_zero.mp h
    have h' := he 0 0
    rw [hy, ← he 0 1] at h'
    have hq : q 0 = q 1 := Prod.ext hy (add_left_cancel h')
    exact zero_ne_one (Sum.inr.inj (f.injective hq))

open scoped Classical in
lemma affine_degree [Fintype K] (p : K × K) : Fintype.card K - 1 ≤ (affine K).degree p := by
  let f (x : K) : K × K := (x, p.1 * x - p.2)
  let S := univ.erase p.1
  have hin : S.image f ⊆ (affine K).neighborFinset p := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine ((affine K).mem_neighborFinset _ _).mpr ⟨?_, ?_⟩
    · exact fun he => (mem_erase.mp hx).1 (congrArg Prod.fst he.symm)
    · simp [f]
  have hfi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hc := card_le_card hin
  rwa [card_neighborFinset_eq_degree, card_image_of_injective _ hfi,
    show S = _ from rfl, card_erase_of_mem (mem_univ _), card_univ] at hc

lemma sq_bound_field [Fintype K] :
    Fintype.card K ^ 2 * (Fintype.card K - 1) ≤
      2 * extremalNumber (Fintype.card K ^ 2) squareGraph := by
  classical
  have hb := card_edgeFinset_le_extremalNumber (affine_free K)
  have hl := sum_le_sum (s := univ) (fun p _ => affine_degree K p)
  rw [sum_const, card_univ, smul_eq_mul, (affine K).sum_degrees_eq_twice_card_edges] at hl
  have h := hl.trans (Nat.mul_le_mul_left 2 hb)
  rwa [Fintype.card_prod, ← sq] at h

end Field

/-- A lower bound along the unbounded sequence of squares of primes. -/
lemma square_lower {p : ℕ} (hp : p.Prime) :
    p^3 ≤ 4 * extremalNumber (p^2) squareGraph := by
  let : Fact p.Prime := ⟨hp⟩
  have h := sq_bound_field (ZMod p)
  rw [ZMod.card] at h
  have h' : p ≤ 2 * (p-1) := by have := hp.two_le; omega
  rw [pow_succ]
  exact (Nat.mul_le_mul_left _ h').trans (by linarith)

lemma lower_exponent_square {q : ℕ} {H : SimpleGraph (Fin q)} {c α : ℝ}
    (h : squareGraph ⊑ H) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ)^α)) :
    3 ≤ α * 2 := by
  suffices (3:ℝ) ≤ α * ((2:ℕ):ℝ) by simpa
  apply lower_of_monomial hc hf (C := 1/16) (by norm_num)
  rw [frequently_atTop]
  intro N
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes N
  refine ⟨p^2, hp.trans (Nat.le_self_pow (by decide) _), ?_⟩
  have he := (square_lower hprime).trans (Nat.mul_le_mul_left 4 (h.extremalNumber_le (n := p^2)))
  have he' : ((p:ℝ)^3)^2 ≤ (4 * (extremalNumber (p^2) H:ℝ))^2 := by
    exact_mod_cast Nat.pow_le_pow_left he 2
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
  linarith

lemma rational_of_square_sandwich {q t : ℕ} {H : SimpleGraph (Fin q)} {c α : ℝ}
    (h₁ : squareGraph ⊑ H) (h₂ : H ⊑ completeBipartiteGraph (Fin 2) (Fin t)) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ)^α)) :
    α ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hl := lower_exponent_square h₁ hc hf
  have hu := upper_exponent (by decide) h₂ hc hf
  refine ⟨3/2, ?_⟩
  push_cast at hu ⊢
  linarith

end Erdos713
