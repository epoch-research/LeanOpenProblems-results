import Submission.Proof.Focus127CRT

/-! # The growing binomial moment, on abscissas and not on symbols -/
namespace Erdos970.Research.Focus127
open Finset
open scoped BigOperators Classical
noncomputable section

def hits (T : Finset ℕ) (A : (q : ℕ) → Finset (ZMod q)) (p : ℕ) := T.filter fun q => (p:ZMod q) ∈ A q

/-- Double-count the *subsets* of `j` distinct hit targets. There is no
independence hypothesis on the owners, target sets, or lists. -/
theorem binomial_moment {J T : Finset ℕ} {P S Y j : ℕ} (A : (q : ℕ) → Finset (ZMod q))
    (box : ∀ p ∈ J, P ≤ p ∧ p < 2*P) (hy : 0<Y)
    (pr : ∀ q ∈ T, q.Prime) (lo : ∀ q ∈ T, Y≤q) (hi : ∀ q ∈ T, q≤2*Y)
    (width : ∀ q ∈ T, (A q).card ≤ S) (room : (2*Y)^j ≤ P) :
    ∑ p ∈ J, (((hits T A p).card.choose j : ℕ):ℝ) ≤ 2*P*((S:ℝ)/Y)^j*T.card.choose j := by
  have count p : (((hits T A p).card.choose j : ℕ):ℝ) =
      ∑ U ∈ T.powersetCard j, if ∀ q ∈ U, (p:ZMod q) ∈ A q then (1:ℝ) else 0 := by
    rw [sum_boole,← Finset.card_powersetCard]; congr 2; ext U
    simp only [mem_powersetCard,mem_filter]; constructor
    · rintro ⟨h,c⟩; exact ⟨⟨fun q hq => (mem_filter.mp (h hq)).1,c⟩,fun q hq => (mem_filter.mp (h hq)).2⟩
    · rintro ⟨⟨h,c⟩,hh⟩; exact ⟨fun q hq => mem_filter.mpr ⟨h hq,hh q hq⟩,c⟩
  simp_rw [count]; rw [sum_comm]; simp only [sum_boole]
  calc _ ≤ ∑ _U ∈ T.powersetCard j, 2*P*((S:ℝ)/Y)^j := by
             apply sum_le_sum; intro U hU; obtain ⟨sub,card⟩ := mem_powersetCard.mp hU
             simpa only [card] using crt_cell (T:=U) A box hy (fun q h => pr q (sub h))
               (fun q h => lo q (sub h)) (fun q h => hi q (sub h)) (fun q h => width q (sub h)) (card ▸ room)
       _ = _ := by simp [mul_comm]

/-- Cancel the factorial in the two binomials; the order `j` need not be fixed. -/
theorem abscissa_sieve {J T : Finset ℕ} {P S Y j : ℕ} (A : (q : ℕ) → Finset (ZMod q))
    (box : ∀ p ∈ J, P ≤ p ∧ p < 2*P) (hy : 0<Y) (ne : T.Nonempty)
    (pr : ∀ q ∈ T, q.Prime) (lo : ∀ q ∈ T, Y≤q) (hi : ∀ q ∈ T, q≤2*Y)
    (width : ∀ q ∈ T, (A q).card ≤ S) (room : (2*Y)^j ≤ P) {a : ℝ} (ha : 0<a)
    (many : ∀ p ∈ J, a*T.card + j ≤ ((hits T A p).card:ℝ)) :
    (J.card:ℝ) ≤ 2*P*((S:ℝ)/(a*Y))^j := by
  have cap := binomial_moment A box hy pr lo hi width room
  have np : (0:ℝ) < T.card := Nat.cast_pos.mpr ne.card_pos
  have fp : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have low : (J.card:ℝ)*((a*T.card)^j/j.factorial) ≤ ∑ p ∈ J, (((hits T A p).card.choose j : ℕ):ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]; apply sum_le_sum; intro p hp
    let n := (hits T A p).card
    have le := many p hp
    have js : j ≤ n+1 := by exact_mod_cast (show (j:ℝ) ≤ (n:ℝ)+1 by change _ ≤ (n:ℝ) at le; linarith [mul_pos ha np])
    apply le_trans _ (Nat.pow_le_choose (α:=ℝ) j n)
    apply div_le_div_of_nonneg_right _ fp.le
    apply pow_le_pow_left₀ (mul_nonneg ha.le np.le)
    rw [Nat.cast_sub js,Nat.cast_add_one]; linarith only [le]
  have all := (low.trans cap).trans (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div (α:=ℝ) j T.card) (by positivity))
  apply (mul_le_mul_iff_left₀ (div_pos (pow_pos (mul_pos ha np) j) fp)).mp
  apply all.trans_eq
  simp only [div_pow,mul_pow]; field_simp

end
end Erdos970.Research.Focus127
