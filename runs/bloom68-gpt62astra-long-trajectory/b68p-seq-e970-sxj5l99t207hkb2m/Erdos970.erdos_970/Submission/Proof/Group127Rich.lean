import Submission.Proof.Group127Scales

/-! # From the original eight-box row test to one global dyadic group

The physical input is a rich-site ledger on the owner, not on a newly
chosen `pm` progression. Choose a single lift before pooling. The final
key and `m` are shared by all retained owners, in both defect cases. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Real Filter
open scoped Topology
noncomputable section

/-- Site, mass and precision hypotheses of the original eight-box theorem. -/
structure Rich (F : Family) (N p : ℕ) (L K : ℝ) (ρ : (s : ℕ) → ZMod s) : Prop where
  rowSize : 1 < (N:ℝ)/p
  gain : log ((N:ℝ)/p)/2+(K+2)*log L ≤ phiMass F.J
  ceiling : phiMass F.J ≤ log ((N:ℝ)/p)
  taper : 8/L^3 ≤ log L/log ((N:ℝ)/p)
  sites : ∃ E : Finset ℤ, (∀ x ∈ E, 0≤x ∧ x<N) ∧ (∀ x ∈ E, (x:ZMod p)=ρ p) ∧
    (∀ x ∈ E, ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (x:ZMod l)≠ρ l) ∧
      2*((N:ℝ)/p)/log ((N:ℝ)/p)-K*log L*((N:ℝ)/p)/(log ((N:ℝ)/p))^2 ≤ E.card

/-- Uniform (5)–(8) on the literal scheduled family. In addition to both
score thresholds this returns the installed lift, common modulus bound,
full-dyad scale bounds and a mesh certificate valid uniformly on the box. -/
theorem rich_to_group (r : ℕ) {A β M α B : ℝ} (hA : 10≤A) (win : 6*A+5<β) (gap : 4*A+β<M)
    (hα : 3*A+4≤α) (sepExp : α≤M) : ∀ᶠ L : ℝ in atTop,
    ∀ (F : Family) (N : ℕ) (P K : ℝ) (O : Finset ℕ) (ρ : (s : ℕ) → ZMod s),
      F.r=r → log N=L → F.X=sqrt (N/P) → F.W=L^A → F.Z=⌊F.X/L^10⌋₊ → 0<N → 0<P → 0≤K →
      F.Q ⊆ fullBank L M (2*M) → F.S ⊆ fullBank L α (α*B) → (∀ t ∈ F.D, L^α ≤ (t:ℝ)) →
      O.Nonempty → (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ (p:ℝ)<2*P ∧ 2*⌊F.W^4⌋₊<p ∧ Rich F N p L K ρ) →
      ∃ R : ℕ, (∀ p ∈ O, (R:ZMod p)=ρ p) ∧ (∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s) ∧
        ∃ g I, Selected F N (radius N L) 8 ⌊F.W^4⌋₊ R O (L^(-β)) g I ∧ (g.m:ℝ)*P ≤ N ∧
          (L^M ≤ g.Q ∧ 2*(g.Q:ℝ) ≤ L^(2*M)) ∧ (∀ i, L^α ≤ g.S i ∧ 2*(g.S i:ℝ) ≤ L^(α*B)) ∧
          ∀ J : ℕ, L^(2*β+20) ≤ (J:ℝ) → gridError N (radius N L) 8 J g.h g.Q ≤ L^(-β) := by
  let E := max (2*M) (α*B)
  have hE : 0≤E := le_trans (by linarith : 0≤2*M) (le_max_left ..)
  filter_upwards [scheduled r win hE,eventual_raw_slack hA hα,eventual_modulus (show 2*A<M by linarith),
    grid_error_scaled 8 (by linarith : 0≤β) gap,(tendsto_rpow_atTop (by linarith : 0<A)).eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with L choose slack mod grid wbig hl
  intro F N P K O ρ hr hN scale w z npos pp kp targets slots defects ne owners
  obtain ⟨R,rows,digs⟩ := F.row_lift O (fun p hp => (owners p hp).1) ρ
  have lpos := log_nonneg hl; have Xp : 0<F.X := scale ▸ sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr npos) pp)
  have Wp := zero_le_one.trans F.hW
  have size : 2≤F.W^4 := by rw [w]; exact (by norm_num : (2:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) wbig 4)
  have cap : F.cap≤N := by
    obtain ⟨p,hp⟩ := ne; obtain ⟨pr,ab,_,_,_,rich⟩ := owners p hp
    have h := (lt_div_iff₀ (Nat.cast_pos.mpr pr.pos)).mp rich.rowSize; rw [one_mul] at h
    exact ab.le.trans (Nat.cast_le.mp h.le)
  have up {a c : ℝ} (U : Finset ℕ) (sub : U ⊆ fullBank L a c) (le : c≤E) (s) (hs : s ∈ U) : (s:ℝ) ≤ L^E :=
    (mem_band.mp (mem_filter.mp (sub hs)).1).2.2.trans (rpow_le_rpow_of_exponent_le hl le)
  let H := ⌊F.W^4⌋₊; let b := radius N L
  have cut : (H:ℝ)≤F.W^4 := Nat.floor_le (by positivity)
  have ret (p) (hp : p ∈ O) : F.X^2 ≤ F.retainedSum N b 8 H p R := by
    obtain ⟨pr,ab,_,hi,sp,rich⟩ := owners p hp
    obtain ⟨U,valid,row,av,count⟩ := rich.sites
    have test := F.tests_dyad npos hl pp hi scale sepExp size sp targets slots defects
    have raw := F.eight_box (K:=K) (ℓ:=log L) (hN.symm ▸ test) (hN.symm ▸ z) pr ab U R ρ (rows p hp) digs valid row av kp lpos
    rw [hN] at raw
    apply retained_scale F pp pr.pos hi scale lpos (w.symm ▸ slack) (raw rich.rowSize rich.gain rich.ceiling count rich.taper)
  obtain ⟨g,I,sel⟩ := choose F N b 8 H R O hr hN.symm w cap cut (up _ targets (le_max_left ..)) (up _ slots (le_max_right ..)) ne (fun p hp => (owners p hp).2.2.2.2.1) Xp ret
  obtain ⟨q,ss⟩ := group_ranges F sel.group targets slots
  exact ⟨R,rows,digs,g,I,sel,mod F N H P g pp scale w sel.group q.1,q,ss,fun J hj => grid N H J _ _ npos (w ▸ cut) (group_mode F sel.group).2 q.1 hj⟩

end
end Erdos970.Research.Group127
