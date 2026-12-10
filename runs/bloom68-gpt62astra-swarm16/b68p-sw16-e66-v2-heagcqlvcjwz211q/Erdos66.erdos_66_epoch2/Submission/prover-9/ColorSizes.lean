import Submission.RadicalMultiplier
import Submission.AuxCalibrate

/-! # Quantitative calibration of the radical-lattice digit coloring -/

namespace Erdos66.RadicalColor

/-- Number of digit bins can be chosen *before* the large primary prime: it is
independent of both the radius and the digit base. -/
theorem choose_bins (A N : ℕ) (hA : 0<A) (hN : 0<N) :
    ∃ K : ℕ, 0<K ∧ ∀ (B rho m : ℕ), K ≤ B → 2 ≤ B → B^m ≤ N*rho →
      ∃ S : ℤ, 0 < S ∧ (B:ℤ) ≤ K*S ∧ 2*(A:ℤ)*S < B ∧
        2*(A:ℤ)*(S*((B:ℤ)^m-1)/(B-1)) ≤ rho := by
  let K := 8*A*N
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro B rho m hKB hB hpow
  let k : ℤ := K
  let b : ℤ := B
  let S := b/k+1
  have hk : 0<k := by change 0<(K:ℤ); exact_mod_cast hK
  have hkb : k ≤ b := by change (K:ℤ)≤(B:ℤ); exact_mod_cast hKB
  have hb : 2 ≤ b := by change 2≤(B:ℤ); exact_mod_cast hB
  have hS : 0<S := by dsimp [S]; have := Int.ediv_nonneg (by omega : 0 ≤ b) hk.le; omega
  have hks : k*S = k*(b/k)+k := by dsimp [S]; ring
  have hble : b ≤ k*S := by
    rw [hks]
    have := Int.emod_lt_of_pos b hk
    have := Int.emod_add_mul_ediv b k
    omega
  have hks' : k*S ≤ 2*b := by
    rw [hks, mul_comm k (b/k)]
    have := Int.ediv_mul_le b hk.ne'
    omega
  have har : k = 8*(A:ℤ)*(N:ℤ) := by simp [k,K]
  have hsbound : (2*(A:ℤ)*S)*(N:ℤ) ≤ b-1 := by
    rw [har] at hks'
    have hpos : 0 < (2*(A:ℤ)*S)*(N:ℤ) := by positivity
    nlinarith
  have hapos : 0 ≤ 2*(A:ℤ)*S := by positivity
  have hslt : 2*(A:ℤ)*S < b := by
    have hN' : (1:ℤ) ≤ N := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_left hN' hapos]
  refine ⟨S,hS,hble,hslt,?_⟩
  change 2*(A:ℤ)*(S*(b^m-1)/(b-1)) ≤ (rho:ℤ)
  have hd : 0 < b-1 := by omega
  apply le_of_mul_le_mul_right (a := b-1) _ hd
  calc
    2*(A:ℤ)*(S*(b^m-1)/(b-1))*(b-1) = 2*(A:ℤ)*((S*(b^m-1)/(b-1))*(b-1)) := by ring
    _ ≤ 2*(A:ℤ)*(S*(b^m-1)) := mul_le_mul_of_nonneg_left (Int.ediv_mul_le _ hd.ne') (by positivity)
    _ ≤ ((2*(A:ℤ)*S)*N)*rho := by
      rw [← mul_assoc (2*(A:ℤ)) S, mul_assoc (2*(A:ℤ)*S)]
      have hpow' : b^m ≤ (N:ℤ)*rho := by dsimp [b]; exact_mod_cast hpow
      exact mul_le_mul_of_nonneg_left (by omega) hapos
    _ ≤ (b-1)*rho := mul_le_mul_of_nonneg_right hsbound (by positivity)
    _ = (rho:ℤ)*(b-1) := mul_comm ..

open Filter

/-- The arithmetic data common to all centers, slopes, and curvature sums. `rho`
is the radius on which reduction modulo `p` has no nonzero small kernel element;
the canonical section will have sup-norm at most `rank*(2*C)*rho`. -/
structure Sizes {ι : Type*} (d : ι → ℕ) (rank m C A extra qmin p : ℕ) where
  rho : ℕ
  B : ℕ
  K : ℕ
  S : ℤ
  q : ℕ
  hrho : 0 < rho
  hq : q.Prime
  hqmin : qmin < q
  hqodd : 2 < q
  squares : ∀ i, IsSquare (d i : ZMod q)
  hprad : C*rho^rank < p
  hpcov : p ≤ (2*C)*((rho+1)^rank - 1)+1
  hqrad : C * (2*B)^rank < q
  hsing : 2*(rank*(2*C)*rho) < B^m
  hB : 2 ≤ B
  hK : 0 < K
  hS : 0 < S
  hBin : (B:ℤ) ≤ K*S
  hSmall : 2*(A:ℤ)*S < B
  hSpan : 2*(A:ℤ)*(S*((B:ℤ)^m-1)/(B-1)) ≤ rho
  hlog : Real.log ((extra*(2^rank*(K*2)^(rank*m))*q : ℕ) : ℝ) ≤
    ((2*AuxCalibrate.gapLoss+1)/m) * Real.log p

/-- All size and entropy inequalities of the digit bridge hold simultaneously,
for every sufficiently large primary modulus. Only the auxiliary prime needs to
be chosen in its particular congruence class here. -/
theorem eventually_sizes {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0<d i)
    (g : AuxCalibrate.Gap (AuxCalibrate.splitMod d)) (rank m C A extra qmin : ℕ)
    (hr : 0 < rank) (hm : 0 < m) (hC : 0 < C) (hA : 0 < A) (hE : 0 < extra) :
    ∀ᶠ p : ℕ in atTop, Nonempty (Sizes d rank m C A extra qmin p) := by
  let L := 2*(rank*(2*C))
  have hL : 0<L := by dsimp [L]; positivity
  let N := 2^m*L
  have hN : 0<N := Nat.mul_pos (by positivity) hL
  obtain ⟨K,hK,hbins⟩ := choose_bins A N hA hN
  let E := extra*(2^rank*(K*2)^(rank*m))
  have hE' : 0<E := by dsimp [E]; positivity
  obtain ⟨rmin, hcal⟩ := eventually_atTop.mp
    (AuxCalibrate.calibrate d hd g rank m L E (C*2^rank) (max qmin 2) hr hm hL hE')
  let M := max rmin (K^m)
  filter_upwards [eventually_gt_atTop (C*(M+1)^rank)] with p hp
  obtain ⟨rho,hrho,hprad,hpcov⟩ := RadicalLattice.exists_lattice_radius rank C M p hr hC hp
  have hrpos : 0 < rho := by omega
  have hcal' : rmin ≤ rho := (le_max_left ..).trans (show M ≤ rho from hrho.le)
  obtain ⟨B,q,hq,hqmin,hsq,hB,hsingle,hwide,hqrad,hlog⟩ := hcal rho hcal'
  have hkpow : K^m ≤ rho := (le_max_right ..).trans (show M ≤ rho from hrho.le)
  have hKB : K ≤ B := by
    have hkb := (hkpow.trans (Nat.le_mul_of_pos_left _ hL)).trans_lt hsingle
    exact le_of_lt (lt_of_not_ge fun h => hkb.not_ge (Nat.pow_le_pow_left h m))
  obtain ⟨S,hS,hbin,hsmall,hspan⟩ := hbins B rho m hKB hB hwide
  have hlp : Real.log ((rho^rank : ℕ) : ℝ) ≤ Real.log p := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast ((Nat.le_mul_of_pos_left _ hC).trans hprad.le : rho^rank ≤ p)
  refine ⟨⟨rho,B,K,S,q,hrpos,hq,(le_max_left ..).trans_lt hqmin,(le_max_right ..).trans_lt hqmin,
    hsq,hprad,hpcov,?_,?_,hB,hK,hS,hbin,hsmall,hspan,?_⟩⟩
  · simpa [mul_pow,mul_assoc] using hqrad
  · simpa [L,mul_assoc] using hsingle
  · exact hlog.trans (mul_le_mul_of_nonneg_left hlp (by have := AuxCalibrate.gapLoss_pos; positivity))

end Erdos66.RadicalColor
