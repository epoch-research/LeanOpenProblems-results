import Submission.Proof.Focus127Supply

/-! # Optional upstream join to actual rich owners, with a word-wide lift

Use `F.Q` for the restriction and `F.T` for the full veto. Unused/empty
columns need not carry digits in the raw proof, but they MUST NOT be left
uninstalled at target readout. We install all of `F.Q` from the beginning.
-/
namespace Erdos970.Research.Focus127
open Finset Group127 Surplus127 Supply126 ClassSmooth126 Real Filter
open scoped Topology
noncomputable section

/-- One unrestricted-size physical lift, on EVERY requested target (even
ones with empty numerical fibers), all owners, and every column prime. -/
theorem word_lift (F : Family) (O : Finset ℕ) (prime : ∀ p ∈ O, p.Prime) (ρ : (s : ℕ) → ZMod s) :
    ∃ R : ℕ, (∀ p ∈ O, (R:ZMod p)=ρ p) ∧ (∀ q ∈ F.Q, (R:ZMod q)=ρ q) ∧
      ∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s := by
  let U := (O ∪ F.Q) ∪ F.primes
  have pr : ∀ s ∈ U, Nat.Prime s := fun s hs => (mem_union.mp hs).elim (fun h =>
    (mem_union.mp h).elim (prime s) (fun hq => F.banks.targetPrime s (F.banks.targets hq))) Nat.prime_of_mem_primesLE
  obtain ⟨R,_,lift⟩ := global_lift U pr ρ
  exact ⟨R,fun _ h => lift _ (mem_union_left _ (mem_union_left _ h)),fun _ h => lift _ (mem_union_left _ (mem_union_right _ h)),
    fun _ hj _ hs => lift _ (mem_union_right _ (F.support_sub hj hs))⟩

/-- Take any compatible physical lift, not the least representative and
not a new lift selected separately in each dyad. The raw eight-box supply
is used before selecting the common `(m,h)` key. -/
theorem rich_at_lift (r : ℕ) {A β M α B : ℝ} (hA : 10≤A) (win : 6*A+5<β) (gap : 4*A+β<M)
    (hα : 3*A+4≤α) (sepExp : α≤M) : ∀ᶠ L : ℝ in atTop,
    ∀ (F : Family) (N R : ℕ) (P K : ℝ) (O : Finset ℕ) (ρ : (s : ℕ) → ZMod s),
      F.r=r → log N=L → F.X=sqrt (N/P) → F.W=L^A → F.Z=⌊F.X/L^10⌋₊ → 0<N → 0<P → 0≤K →
      F.Q ⊆ fullBank L M (2*M) → F.S ⊆ fullBank L α (α*B) → (∀ t ∈ F.D, L^α ≤ (t:ℝ)) →
      O.Nonempty → (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ (p:ℝ)<2*P ∧ 2*⌊F.W^4⌋₊<p ∧ Rich F N p L K ρ) →
      (∀ p ∈ O, (R:ZMod p)=ρ p) → (∀ j ∈ F.J, ∀ s ∈ j.primeFactors, (R:ZMod s)=ρ s) →
      ∃ g I, Selected F N (radius N L) 8 ⌊F.W^4⌋₊ R O (L^(-β)) g I ∧ (g.m:ℝ)*P ≤ N := by
  let E := max (2*M) (α*B)
  have hE : 0≤E := le_trans (by linarith : 0≤2*M) (le_max_left ..)
  filter_upwards [scheduled r win hE,eventual_raw_slack hA hα,eventual_modulus (show 2*A<M by linarith),
    (tendsto_rpow_atTop (by linarith : 0<A)).eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)] with L pool slack mod wbig hl
  intro F N R P K O ρ hr hN scale w z npos pp kp targets slots defects ne owners rows digs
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
  obtain ⟨g,I,sel⟩ := pool F N b 8 H R O hr hN.symm w cap cut (up _ targets (le_max_left ..)) (up _ slots (le_max_right ..)) ne (fun p hp => (owners p hp).2.2.2.2.1) Xp ret
  exact ⟨g,I,sel,mod F N H P g pp scale w sel.group (group_ranges F sel.group targets slots).1.1⟩

end
end Erdos970.Research.Focus127
