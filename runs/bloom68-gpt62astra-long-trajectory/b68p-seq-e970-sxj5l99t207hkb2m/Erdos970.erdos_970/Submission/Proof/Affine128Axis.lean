import Submission.Proof.Affine128Head

/-! # Count an actual last-prime fiber, preserving the total width of both signs. -/
namespace Erdos970.Research.Affine128
open Finset Real Filter
open scoped Classical
noncomputable section

/-- All numerical parameters of a call to the ordinary last-prime upper. -/
def LastCap (N L ε : ℝ) (D : ℕ) (E : Finset ℕ) (m b : ℕ) (c k : ℤ) (h : IsUnit (k:ZMod (modulus b))) :=
  ∀ l u : ℝ, N^(1/5:ℝ)≤l → l≤u → u≤N^2 → ((lastPrimes l u E m b c k h).card:ℝ) ≤
    (1+ε)*V E m/b*((u-l)/log l)+u/L^D

theorem axis_bound {S : Finset ℤ} {E : Finset ℕ} {Z X N L ε A B : ℝ} {m b d D : ℕ} {c k : ℤ}
    (unit : IsUnit (k:ZMod (modulus b))) (cap : LastCap N L ε D E m b c k unit)
    (z1 : 1<Z) (low : N^(1/5:ℝ)≤Z) (high : X≤N^2) (xp : 0≤X) (lp : 0<L) (ep : 0≤ε)
    (vnn : 0≤V E m) (ab : A≤B) (dp : 0<d) (bp : 0<b)
    (f : ℤ → ℕ) (data : ∀ i∈S, (f i).Prime ∧ Z≤f i ∧ (f i:ℝ)≤X ∧ A≤(d:ℝ)*f i ∧ (d:ℝ)*f i≤B ∧
      k*(f i:ℤ)=(b:ℤ)*i+c ∧ ∀ l u : ℝ, f i∈primes l u → f i∈lastPrimes l u E m b c k unit) :
    (S.card:ℝ) ≤ (1+ε)*V E m/b*((B-A)/d/log Z)+X/L^D := by
  let U := S.image f
  have dr : (0:ℝ)<d := Nat.cast_pos.mpr dp
  have main : 0≤(1+ε)*V E m/b := by positivity
  rcases U.eq_empty_or_nonempty with empty | non
  · have se := image_eq_empty.mp empty; rw [se,card_empty,Nat.cast_zero]; exact add_nonneg (mul_nonneg main (div_nonneg (div_nonneg (sub_nonneg.mpr ab) dr.le) (log_pos z1).le)) (div_nonneg xp (pow_nonneg lp.le _))
  let l := U.min' non; let u := U.max' non
  obtain ⟨i,hi,ei⟩ := mem_image.mp (U.min'_mem non)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (U.max'_mem non)
  change f i=l at ei; change f j=u at ej
  have lz : Z≤l := ei ▸ (data i hi).2.1; have ux : (u:ℝ)≤X := ej ▸ (data j hj).2.2.1
  have minmax : l≤u := U.min'_le _ (U.max'_mem non)
  have sub : U ⊆ lastPrimes (l:ℝ) u E m b c k unit := by
    intro s hs; obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact (data i hi).2.2.2.2.2.2 _ _ (mem_primes.mpr ⟨(data i hi).1,by exact_mod_cast U.min'_le _ hs,by exact_mod_cast U.le_max' _ hs⟩)
  have count : S.card = U.card := (card_image_of_injOn (f:=f) (s:=S) (fun i hi j hj e => by
    have eqn := (data i hi).2.2.2.2.2.1.symm.trans ((congrArg (fun x : ℕ => k*(x:ℤ)) e).trans (data j hj).2.2.2.2.2.1)
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr bp.ne') (add_right_cancel eqn))).symm
  have wa := (data i hi).2.2.2.1; rw [ei] at wa
  have wb := (data j hj).2.2.2.2.1; rw [ej] at wb
  have w : (u:ℝ)-l ≤ (B-A)/d := (le_div_iff₀ dr).mpr (by linarith only [wa,wb])
  exact ((Nat.cast_le.mpr (count.le.trans (card_le_card sub))).trans (cap l u (low.trans lz) (by exact_mod_cast minmax) (ux.trans high))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (div_le_div₀ (div_nonneg (sub_nonneg.mpr ab) dr.le) w (log_pos z1) (log_le_log (zero_lt_one.trans z1) lz)) main) (div_le_div_of_nonneg_right ux (pow_nonneg lp.le _)))

end
end Erdos970.Research.Affine128
