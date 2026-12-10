import Submission.Proof66.Research.ColorFromSizes
import Submission.Proof66.Research.SlopeFiber
import Submission.Proof66.Research.SlopeBounds
/-! # A simultaneous low-entropy hash for parabolic slopes over large prime fields -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Hash
open Finset Filter Erdos66.Work Erdos66.SlopeData
open scoped BigOperators
noncomputable section

/-- One color separates all but `2*s-1` antipodal pairs in *any* fixed-sum,
fixed-sign branch family, for *any* choice of the line's midpoint and scale. -/
def SeparatesSlopes {J P N : ℕ} (d : Fin J → ℕ) (η : ℕ) (f : Fin J → Bool)
    (α : Fin J → ZMod P) (H : ZMod P → Fin N) (s : ℕ) : Prop :=
  ∀ (B : Finset (Fin J)) (v : Fin J → Fin J) (h b : ℕ),
    (∀ i ∈ B, d i + d (v i) = h) → (∀ i ∈ B, signClass f i (v i)=b) →
    ∀ μ V : ZMod P, V ≠ 0 → (B.filter fun i => H (μ+theta d η f α i (v i)*V) = H (μ-theta d η f α i (v i)*V)).card ≤ 2*s-1

/-- Fixed radicands and signed branches admit, over all sufficiently large physical
primes realizing the roots, hashes with essentially `3/D` of the raw digit entropy. -/
theorem eventually_prime_hash {J : ℕ} (d : Fin J → ℕ) (η : ℕ) (f : Fin J → Bool)
    (hd : ∀ i, 0<d i) (hη : 0<η) (hinj : Function.Injective d)
    (hind : ∀ t : Finset (Fin J), t.Nonempty → ¬IsSquare (∏ i ∈ t, (c d η f i:ℚ)))
    (D s : ℕ) (hD : 0<D) (hs : D ≤ s^2) :
    ∀ᶠ P : ℕ in atTop, ∀ [Fact P.Prime] (α : Fin J → ZMod P), (∀ i, α i^2=(c d η f i : ZMod P)) →
    ∃ (N : ℕ) (H : ZMod P → Fin N), Real.log N ≤ (3/(D:ℝ))*Real.log P ∧
      SeparatesSlopes d η f α H s := by
  classical
  let nA (z : Fin J × Fin J × Finset (Fin J) × Finset (Fin J)) :=
    (tagSlopeMatrix d η f z.1 z.2.1 z.2.2.1 z.2.2.2).natAbs
  obtain ⟨a,ha⟩ := (Set.finite_range nA).bddAbove
  have hA (i j : Fin J) (x y : Finset (Fin J)) : |tagSlopeMatrix d η f i j x y| ≤ (a:ℤ) := by
    rw [←Int.natCast_natAbs]; exact_mod_cast ha (Set.mem_range_self (i,j,x,y))
  let g := castThreshold d η f
  obtain ⟨Q,hQ⟩ := eventually_hash_sizes (2^Fintype.card (Fin J)) D (∏ i, (1+c d η f i)) a g (by positivity) hD
  filter_upwards [hQ,eventually_gt_atTop g] with P hP hgP Pprime α hα
  obtain ⟨q⟩ := hP
  have cp := castFacts_of_lt_char (ZMod P) hd hη hinj hgP
  letI : Fact q.l.Prime := ⟨q.aux_prime⟩
  let K := GaloisField q.l 2
  letI : Fintype K := Fintype.ofFinite K
  have ck := castFacts_of_lt_char K hd hη hinj (lt_of_le_of_lt (Nat.le_add_right g q.M) q.aux_gt)
  letI : NeZero (2:K) := ⟨ck.two_ne_zero⟩
  have hK : Fintype.card K = q.l^2 := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card q.l 2 (by decide)
  have l_odd : q.l ≠ 2 := by have ⟨k,hk⟩ := q.aux_odd; omega
  have hroot (i : Fin J) : IsSquare (c d η f i : K) := by
    simpa using isSquare_scalar_quadratic q.l l_odd (c d η f i : ZMod q.l)
  choose β hβ using hroot
  have hβsq (i : Fin J) : β i^2 = (c d η f i : K) := by simpa [pow_two] using (hβ i).symm
  have hβne (i : Fin J) : β i ≠ 0 := fun he => ck.c_ne_zero i (by simpa [he] using (hβsq i).symm)
  obtain ⟨N,H,hlog,hH⟩ := exists_root_color (Fin J) hs (c d η f) hind α hα cp.two_ne_zero q hK β hβne
  refine ⟨N,H,hlog,?_⟩
  intro B v h b hsum hsign μ V hV
  rcases B.eq_empty_or_nonempty with h₀ | ⟨i₀,hi₀⟩
  · simp [h₀]
  have hne : (h : K) ≠ 0 := by rw [←hsum i₀ hi₀,Nat.cast_add]; exact ck.dSum_ne_zero i₀ (v i₀)
  let βs (e : Fin J→Bool) (i : Fin J) : K := sgn (e i) * β i
  have hsquare (e : Fin J→Bool) (i) : βs e i ^2 = (c d η f i : K) := (signedEval_sq β e i).trans (hβsq i)
  exact hH B (fun i => tagSlopeMatrix d η f i (v i)) (fun i => theta d η f α i (v i))
    (fun e i => theta d η f (βs e) i (v i))
    (fun i _ => mulEval_tagSlopeMatrix hα i (v i)) (fun i _ => hA i (v i))
    (fun i _ => theta_ne_zero cp.mass_ne_zero hα i (v i))
    (fun e i _ => mulEval_tagSlopeMatrix (hsquare e) i (v i))
    (fun e i _ => theta_ne_zero ck.mass_ne_zero (hsquare e) i (v i))
    (fun e => (theta_injOn_fiber ck.mass_ne_zero ck.cast_d_injective (hsquare e) hsum hne hsign).2) μ V hV

end
end Erdos66Hash
