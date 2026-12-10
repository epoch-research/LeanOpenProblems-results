import Submission.Proof.Focus127Schedule

/-! # Installed-word readout and the short-period bound

Use `ρ s = -(a : ZMod s)` for an original official translate `a`. There is
no assertion here about `R` in archimedean coordinates. -/
namespace Erdos970.Research.Focus127
open Finset Group127 Surplus127 Packet126 LinePack125 Real Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- Direct per-group readout; target matching is asserted IN the requested
bank and IN the dyad, at actual installed symbols. `R` need only be *a* lift.
`E` is the original single-record support, not the union of several lines. -/
theorem Explains.readout {F : Family} {g : Key F.r} {I : Finset ℕ} {N b k H P R K G V S : ℕ} {δ Jmin : ℝ}
    (foc : Explains F g I N b k H P R K G V S δ Jmin) (ρ : (s : ℕ) → ZMod s)
    (rows : ∀ p ∈ I, (R:ZMod p)=ρ p) (targets : ∀ q ∈ Group127.targets F g, (R:ZMod q)=ρ q) :
    ∃ (l : Line) (E U : Finset ℕ), E ⊆ I ∧ 2≤E.card ∧ Jmin ≤ (E.card:ℝ) ∧
      (E.card-1)*l.slope.den < P ∧ l.beta.den ∣ l.slope.den ∧
      (l.physical g.m (R%g.m:ℕ)).den ∣ l.beta.den ∧
      |l.physical g.m (R%g.m:ℕ)| ≤ (g.m:ℚ)*(1+2*P+4*(P:ℚ)^2/(E.card-1:ℕ)) ∧
      (∀ p ∈ E, l.On (ordinate g.m R) p ∧ Matches (l.physical g.m (R%g.m:ℕ)) p (ρ p)) ∧
      sqrt g.Q < (U.card:ℝ) ∧ U ⊆ F.Q ∧
      (∀ q ∈ U, q.Prime ∧ g.Q≤q ∧ q<2*g.Q ∧ Matches (l.physical g.m (R%g.m:ℕ)) q (ρ q)) := by
  obtain ⟨box,ne,τ,_,_,w,_,l,hh,ct⟩ := foc
  let X := ownerBox I P g.m R box; let B := bank F ne
  let menu := w.menu (crtRule g.h (ruleWeight (J:=G) F N b k H P g)) g.m g.h S τ
  let E := support X B (glyph g.m R) menu τ l; let f := l.physical g.m (R%g.m:ℕ)
  let U := matchesIn B.Q R f
  have sub : E ⊆ I := filter_subset ..
  obtain ⟨j2,_,ht,_,_,matched⟩ := hh.certified
  refine ⟨l,E,U,sub,j2,ct,ht.slope_den,ht.beta_den,ht.physical_den,ht.physical_abs,fun p hp => ?_,hh.targets,?_,?_⟩
  · exact ⟨(mem_filter.mp hp).2.2,rows p (sub hp) ▸ matched p hp⟩
  · intro q hq; exact (mem_inter.mp (mem_filter.mp hq).1).2
  · intro q hq; obtain ⟨h,hit⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_inter.mp h).1
    exact ⟨target_prime F h,lo,hi,targets q h ▸ hit⟩

/-- Explicit subpower aperture. The last inequality uses `mP≤N` (not a
bound on the CRT origin). All are consequences of the very same line count. -/
theorem aperture {l : Line} {P m R N n : ℕ} {C L : ℝ} (hl : 1≤L) (hc : 0≤C) (pp : 0<P)
    (rich : 2≤n) (count : (P:ℝ)*exp (-C*scaleLoss L) ≤ n)
    (span : (n-1)*l.slope.den<P) (bden : l.beta.den ∣ l.slope.den)
    (abs : |l.physical m (R%m:ℕ)| ≤ (m:ℚ)*(1+2*P+4*(P:ℚ)^2/(n-1:ℕ))) (modulus : m*P≤N) :
    (l.slope.den:ℝ) < 2*exp (C*scaleLoss L) ∧ (l.beta.den:ℝ) < 2*exp (C*scaleLoss L) ∧
      (|(l.physical m (R%m:ℕ):ℝ)| ≤ 11*N*exp (C*scaleLoss L)) := by
  let W := exp (C*scaleLoss L)
  have wp : 0<W := exp_pos _
  have w1 : 1≤W := one_le_exp (mul_nonneg hc (mul_nonneg (sqrt_nonneg _) (log_nonneg hl)))
  have pos : 0<(n-1:ℕ) := by omega
  have hp : 0<(P:ℝ) := Nat.cast_pos.mpr pp
  have den : (P:ℝ) ≤ (n:ℝ)*W := by
    rw [neg_mul,exp_neg,←div_eq_mul_inv] at count
    exact (div_le_iff₀ wp).mp count
  have half : n≤2*(n-1) := by omega
  have lower : (P:ℝ) ≤ (2*W)*(n-1:ℕ) := den.trans (by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr half) wp.le; push_cast only [Nat.cast_mul,Nat.cast_ofNat] at h; linarith only [h])
  have sl : (l.slope.den:ℝ)<2*W := by
    apply (mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr pos : (0:ℝ)<(n-1:ℕ))).mp
    apply lt_of_lt_of_le _ lower; exact_mod_cast (show l.slope.den*(n-1)<P by simpa [mul_comm] using span)
  refine ⟨sl,(Nat.cast_le.mpr (Nat.le_of_dvd l.slope.den_pos bden)).trans_lt sl,?_⟩
  have ht : |(l.physical m (R%m:ℕ):ℝ)| ≤ (m:ℝ)*(1+2*P+4*(P:ℝ)^2/(n-1:ℕ)) := by
    simpa only [Rat.cast_abs,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr abs
  have frac : 4*(P:ℝ)^2/(n-1:ℕ) ≤ 8*P*W := (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left lower hp.le])
  have one : (1:ℝ) ≤ P := Nat.one_le_cast.mpr pp
  have pw := le_mul_of_one_le_right hp.le w1
  calc _ ≤ _ := ht
       _ ≤ (m:ℝ)*(11*P*W) := mul_le_mul_of_nonneg_left (by linarith only [one,pw,frac]) (Nat.cast_nonneg _)
       _ ≤ _ := by have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr modulus) wp.le; push_cast at h; linarith only [h]

/-- For the physical intercept itself the short-period denominator is a
DIVISOR of the slope denominator, also when `m` shares factors with the
reduced denominator. No inverse of the huge physical lift occurs here. -/
theorem reduced_period (l : Line) {m : ℕ} (mp : 0 < m) (r h : ℤ) (bd : l.beta.den ∣ l.slope.den) :
    ((h:ℚ)*(((l.physical m r).num:ℚ) - (l.physical m r).den*r)/((l.physical m r).den*m)).den ∣ l.slope.den := by
  let f := l.physical m r
  have he : (h:ℚ)*((f.num:ℚ)-f.den*r)/(f.den*m) = h*l.beta := by
    rw [div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.mpr f.den_ne_zero) (Nat.cast_ne_zero.mpr mp.ne')),←Rat.den_mul_eq_num f]
    dsimp only [f,Line.physical]; ring
  change (_ : ℚ).den ∣ _; rw [he]; exact (by simpa using Rat.mul_den_dvd (h:ℚ) l.beta : ((h:ℚ)*l.beta).den ∣ l.beta.den).trans bd

end
end Erdos970.Research.Focus127
