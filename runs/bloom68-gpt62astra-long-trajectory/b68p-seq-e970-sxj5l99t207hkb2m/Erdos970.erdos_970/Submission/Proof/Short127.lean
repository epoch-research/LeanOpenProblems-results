import Submission.Proof.Short127Schedule
import Submission.Proof.Short127Focus

/-! # ShortGroup (4)–(9) for an actual selected integer-box group

`scheduled` accepts a general group on distinct product integers. This entry
point obtains that group and both coefficient budgets from Group127. It uses
the signed pool on **all O**, regardless of the density of the sparse focus line.
-/
namespace Erdos970.Research.Short127
open Finset Group127 ClassSmooth126 Supply126 Surplus127 LinePack125 Real Filter
open scoped BigOperators Classical
noncomputable section

/-- Uniform (9) on a prescribed matched, selected group. A fixed `B` absorbs
`2^(r+1)`, the owner-density constant and the harmless factor 2 in `modulus_price`.
`P` is an integer dyadic base. `f` is the input chart, not an existential output. -/
theorem selected_veto (B b A η : ℝ) (ep : 0<η) (ap : 0≤A) (B2 : 2≤B) : ∀ᶠ L : ℝ in atTop,
    let e := exponent b 0 A
    ∀ (F : Family) (g : Key F.r) (N H P R : ℕ) (O I : Finset ℕ) (f β : ℚ),
      0<N → log N=L → 8*η*L≤log P → 0<P → 2*H≤P → F.X=sqrt (N/P) → F.W=L^A →
      (H:ℝ)≤F.W^4 → (2:ℝ)^(F.r+1)≤B → L^(20*e)≤(g.Q:ℝ) → (P:ℝ)/O.card≤B*L →
      f=(R%g.m:ℕ)+g.m*β → (((g.h:ℚ)*β).den:ℝ)≤exp (η*L) → |(f:ℝ)|/N≤exp (η*L) →
      (∀ p ∈ O, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ Matches f p (R:ZMod p)) →
      (∀ q ∈ F.Q, Matches f q (R:ZMod q)) → (∀ s ∈ F.S, Matches f s (R:ZMod s)) →
      Selected F N (radius N L) 8 H R O (L^(-b)) g I →
      (((g.h:ℚ)*β).den:ℝ) ≤ L^(20*e) ∧ 1+|(f:ℝ)|/N ≤ L^(20*e) ∧ (f.den:ℝ)≤L^(21*e) ∧
      f.den ∣ g.h.natAbs*((g.h:ℚ)*β).den ∧ ∀ t : ℕ, t.Prime → t ∣ g.m → ¬(t:ℤ) ∣ g.h → ¬(t:ℤ) ∣ f.num-f.den*(R%g.m:ℕ) → t ∣ ((g.h:ℚ)*β).den := by
  filter_upwards [scheduled B b 0 A η ep ap,eventually_ge_atTop (1:ℝ)] with L veto hl
  dsimp only; intro F g N H P R O I f β np logN band pp sep row W Hmax rank K0 dense chart D0 F0 owners qt st sel
  have dt : 0<L^(-b) := rpow_pos_of_pos (zero_lt_one.trans_le hl) _
  have ne := sel.ne.mono sel.sub
  have sig := selected_signal F dt.le sel
  obtain ⟨G,N',b',l',m',h',P',O',R',f',β',K',C',signal,mass,sup⟩ := of_joint F sel.group O ne pp sep f β chart
    (fun p hp => ⟨(owners p hp).1,(owners p hp).2.1,(owners p hp).2.2.1,by have := (owners p hp).2.2.2.1; omega,
      core_unit F sel.group (owners p hp).1 (owners p hp).2.1,(owners p hp).2.2.2.2⟩) qt st sig
  have price := (modulus_price F sel.group).2
  have vol : (P:ℝ)*g.m*g.1.vol≤N*(B*L^(2*A)) := by
    have h := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg (α:=ℝ) P)
    rw [row,W,sq_sqrt (by positivity),← rpow_mul_natCast (zero_lt_one.trans_le hl).le] at h
    have pn : (0:ℝ)<P := Nat.cast_pos.mpr pp
    have v : (P:ℝ)*g.m*g.1.vol≤N*(2*L^(2*A)) := by
      rw [mul_assoc]; apply h.trans_eq; norm_num only [Nat.cast_ofNat]; rw [mul_comm A]; field_simp
    exact v.trans (by gcongr)
  have pk : g.Q≤g.1.vol := Nat.le_mul_of_pos_right _ (prod_pos fun i _ => (box_spec F (group_box F sel.group)).2.1 i)
  have md : (g.h.natAbs:ℝ)≤L^(4*A) := calc
    _ ≤ (H:ℝ) := Nat.cast_le.mpr (group_mode F sel.group).2
    _ ≤ F.W^4 := Hmax
    _ = _ := by rw [W,← rpow_mul_natCast (zero_lt_one.trans_le hl).le]; norm_num; ring_nf
  have ht := veto G (N' ▸ np) (N' ▸ logN) (by rw [b',N']) l' (P' ▸ band) (by simpa only [Group.D,Group.q,h',β'] using D0)
    (by simpa only [f',N'] using F0) (by rw [C']; exact_mod_cast rank) (by simpa only [P',O'] using dense)
    (mass.trans (by linarith)) (fun k _ => (sup k).trans (by simp only [rpow_zero,mul_one]; gcongr; linarith))
    (K0.trans (by rw [K']; exact_mod_cast pk)) (by simpa only [P',m',K',N'] using vol) (by simpa only [h'] using md) signal
  obtain ⟨d,fr,fb,_,facts⟩ := ht
  simpa only [Group.D,Group.q,h',β',f',N',R',m'] using And.intro d (And.intro fr (And.intro fb facts))

end
end Erdos970.Research.Short127
