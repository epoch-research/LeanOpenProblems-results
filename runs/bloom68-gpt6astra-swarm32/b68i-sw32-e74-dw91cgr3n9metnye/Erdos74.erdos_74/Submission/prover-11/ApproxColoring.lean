import FormalConjecturesUtil

/-! # Four-coloring from a real potential with approximately odd increments -/

namespace SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A real vertex potential whose edge increments are close to odd integers gives
four colors, by rounding twice the potential modulo four. -/
theorem colorable_four_of_approx_odd_potential
    (h : V → ℝ)
    (hh : ∀ ⦃v w : V⦄, G.Adj v w →
      ∃ z : ℤ, Odd z ∧ |h v - h w - (z : ℝ)| < (1 : ℝ) / 2) :
    G.Colorable 4 := by
  classical
  let c : V → ZMod 4 := fun v => (⌊2 * h v⌋ : ℤ)
  have hc : ∀ ⦃v w : V⦄, G.Adj v w → c v ≠ c w := by
    intro v w hvw heq
    obtain ⟨z, hz, he⟩ := hh hvw
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
      ⌊2 * h v⌋ ⌊2 * h w⌋ 4).mp heq
    have hvlo := Int.floor_le (2 * h v)
    have hvhi := Int.lt_floor_add_one (2 * h v)
    have hwlo := Int.floor_le (2 * h w)
    have hwhi := Int.lt_floor_add_one (2 * h w)
    have hk' : (⌊2 * h w⌋ : ℝ) - (⌊2 * h v⌋ : ℝ) = 4 * (k : ℝ) := by
      exact_mod_cast hk
    obtain ⟨helo, hehi⟩ := abs_lt.mp he
    have hzlo : (-1 : ℝ) < (z : ℝ) + 2 * (k : ℝ) := by linarith
    have hzhi : (z : ℝ) + 2 * (k : ℝ) < 1 := by linarith
    have hzlo' : (-1 : ℤ) < z + 2 * k := by exact_mod_cast hzlo
    have hzhi' : z + 2 * k < 1 := by exact_mod_cast hzhi
    obtain ⟨m, hm⟩ := hz
    omega
  have C : G.Coloring (ZMod 4) := Coloring.mk c (fun e => hc e)
  exact C.colorable

end SimpleGraph

namespace SimpleGraph

universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V}

/-- Finite sums of approximate integer gradients can be rounded after subtracting
an integer vertex potential, provided the resulting edge integers are odd. -/
theorem colorable_four_of_sum_approx_potential
    (s : Finset I) (h : I → V → ℝ) (z : I → V → V → ℤ)
    (b : V → ℤ) (ε : I → ℝ)
    (hε : ∑ i ∈ s, ε i < (1 : ℝ) / 2)
    (happrox : ∀ i ∈ s, ∀ ⦃v w : V⦄, G.Adj v w →
      |h i v - h i w - (z i v w : ℝ)| ≤ ε i)
    (hodd : ∀ ⦃v w : V⦄, G.Adj v w →
      Odd ((∑ i ∈ s, z i v w) - (b v - b w))) :
    G.Colorable 4 := by
  classical
  apply colorable_four_of_approx_odd_potential
    (fun v => (∑ i ∈ s, h i v) - (b v : ℝ))
  intro v w hvw
  refine ⟨(∑ i ∈ s, z i v w) - (b v - b w), hodd hvw, ?_⟩
  have hsum :
      |∑ i ∈ s, (h i v - h i w - (z i v w : ℝ))| ≤ ∑ i ∈ s, ε i := by
    calc
      _ ≤ ∑ i ∈ s, |h i v - h i w - (z i v w : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum (fun i hi => happrox i hi hvw)
  have heq :
      (∑ i ∈ s, h i v) - (b v : ℝ) - ((∑ i ∈ s, h i w) - (b w : ℝ)) -
        (((∑ i ∈ s, z i v w) - (b v - b w) : ℤ) : ℝ) =
      ∑ i ∈ s, (h i v - h i w - (z i v w : ℝ)) := by
    simp only [Int.cast_sub, Int.cast_sum, Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact hsum.trans_lt hε

end SimpleGraph

namespace SimpleGraph

/-- Successive symmetric-difference parities telescope in characteristic two. -/
theorem odd_sum_sub_of_telescope_mod_two
    (N : ℕ) (d : ℕ → ZMod 2) (z : ℕ → ℤ) (b : ℤ)
    (hzero : d 0 = 0)
    (hstep : ∀ i < N, (z i : ZMod 2) = d i + d (i + 1))
    (hfinal : d N = 1 + (b : ZMod 2)) :
    Odd ((∑ i ∈ Finset.range N, z i) - b) := by
  rw [← ZMod.intCast_eq_one_iff_odd, Int.cast_sub, Int.cast_sum]
  have hs : (∑ i ∈ Finset.range N, (z i : ZMod 2)) = d 0 - d N := by
    calc
      _ = ∑ i ∈ Finset.range N, (d i - d (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hstep i (Finset.mem_range.mp hi), sub_eq_add_neg, CharTwo.neg_eq]
      _ = _ := Finset.sum_range_sub' d N
  rw [hs, hzero, zero_sub, CharTwo.neg_eq, hfinal, add_sub_cancel_right]

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Arithmetic assembly for the multiscale signature argument: small-error
integer edge cochains whose parities telescope from zero to a binary-cut
signature give a four-coloring. -/
theorem colorable_four_of_telescope_approx_potential
    (N : ℕ) (d : ℕ → V → V → ZMod 2)
    (h : ℕ → V → ℝ) (z : ℕ → V → V → ℤ)
    (b : V → ℤ) (ε : ℕ → ℝ)
    (hε : ∑ i ∈ Finset.range N, ε i < (1 : ℝ) / 2)
    (happrox : ∀ i < N, ∀ ⦃v w : V⦄, G.Adj v w →
      |h i v - h i w - (z i v w : ℝ)| ≤ ε i)
    (hzero : ∀ ⦃v w : V⦄, G.Adj v w → d 0 v w = 0)
    (hstep : ∀ i < N, ∀ ⦃v w : V⦄, G.Adj v w →
      (z i v w : ZMod 2) = d i v w + d (i + 1) v w)
    (hfinal : ∀ ⦃v w : V⦄, G.Adj v w →
      d N v w = 1 + ((b v - b w : ℤ) : ZMod 2)) :
    G.Colorable 4 := by
  apply colorable_four_of_sum_approx_potential (Finset.range N) h z b ε hε
  · intro i hi v w hvw
    exact happrox i (Finset.mem_range.mp hi) hvw
  · intro v w hvw
    exact odd_sum_sub_of_telescope_mod_two N (fun i => d i v w)
      (fun i => z i v w) (b v - b w) (hzero hvw)
      (fun i hi => hstep i hi hvw) (hfinal hvw)

end SimpleGraph

namespace SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The multiscale arithmetic assembler with the final binary potential valued
in `ZMod 2`, as naturally produced by signed-walk parity. -/
theorem colorable_four_of_telescope_approx_potential_zmod
    (N : ℕ) (d : ℕ → V → V → ZMod 2)
    (h : ℕ → V → ℝ) (z : ℕ → V → V → ℤ)
    (b : V → ZMod 2) (ε : ℕ → ℝ)
    (hε : ∑ i ∈ Finset.range N, ε i < (1 : ℝ) / 2)
    (happrox : ∀ i < N, ∀ ⦃v w : V⦄, G.Adj v w →
      |h i v - h i w - (z i v w : ℝ)| ≤ ε i)
    (hzero : ∀ ⦃v w : V⦄, G.Adj v w → d 0 v w = 0)
    (hstep : ∀ i < N, ∀ ⦃v w : V⦄, G.Adj v w →
      (z i v w : ZMod 2) = d i v w + d (i + 1) v w)
    (hfinal : ∀ ⦃v w : V⦄, G.Adj v w →
      d N v w = 1 + b v + b w) :
    G.Colorable 4 := by
  apply colorable_four_of_telescope_approx_potential N d h z
    (fun v => (b v).val) ε hε happrox hzero hstep
  intro v w hvw
  norm_cast
  simpa [sub_eq_add_neg, CharTwo.neg_eq, add_assoc] using hfinal hvw

end SimpleGraph

