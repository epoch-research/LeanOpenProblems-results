import Submission.Proof.Group127Slots

/-! # Transfer the class-smooth physical summand to a public grid

Uses the *literal* `ClassSmooth126.packetWeight`, including its extra
centered-frequency guard. The grid label depends only on the owner ratio.
No grid, CRT phase, or value of the mask is assumed to approximate a mode. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Packet126 Real
open scoped BigOperators Classical
noncomputable section
variable (F : Family)

def ruleWeight {J : ℕ} (N b k H : ℕ) (P : ℝ) (g : Key F.r) :=
  packetWeight (J:=J) N b k g.h P g.m (mask F H g)

def gridEntry {J : ℕ} [NeZero J] (N b k H R : ℕ) (P : ℝ) (g : Key F.r) (p q : ℕ) (u : Fin F.r → ℕ) :=
  let n := ∏ i,u i; let w := glyph g.m R
  ruleWeight F N b k H P g (gridLabel (J:=J) P p) q u * phase n g.h (w n p) q * phase q g.h (w q p) n

def gridError (N b k J : ℕ) (h : ℤ) (Q : ℕ) : ℝ :=
  2*Real.pi*|(h:ℝ)|/Q + (16*((width N b k:ℝ)/((b:ℝ)+1)) + 8*k + 9)/J

private theorem phases {q n m p : ℕ} [NeZero q] [NeZero n] (cq : (p*m).Coprime q) (cn : (p*m).Coprime n) (R : ℕ) (h : ℤ) :
    localPair (p*m) q n R h = phase q h (glyph m R q p) n * phase n h (glyph m R n p) q := by
  rw [localPair,glyph_eq_index _ _ _ _ cq,glyph_eq_index _ _ _ _ cn]
  simp only [phase,dif_neg (NeZero.ne q),dif_neg (NeZero.ne n),localPhase]

/-- Uniform over all box entries. The pointwise price has no loss depending
on the number of slots, because `|tariff|≤1`. -/
theorem grid_close {J : ℕ} [NeZero J] (N b k H R : ℕ) {P : ℝ} (pp : 0<P) {g : Key F.r} (hg : g ∈ groups F H)
    {p : ℕ} (pr : p.Prime) (above : F.cap<p) (lo : P ≤ p) (hi : (p:ℝ)<2*P) (sep : 2*H<p)
    (q : ℕ) (hq : q ∈ ints g.Q) (u : Fin F.r → ℕ) :
    ‖entry F N b (k+1) H p R g q u - gridEntry (J:=J) F N b (k+1) H R P g p q u‖ ≤ gridError N b (k+1) J g.h g.Q := by
  by_cases ok : mask F H g q u
  · let n := ∏ i,u i
    obtain ⟨pq,pu,_,qn,cq,cn⟩ := eligible_data ok pr above
    have np : 0<n := prod_pos fun i _ => (pu i).pos
    have mp := (modulus_price F hg).1
    let _ : NeZero p := ⟨pr.ne_zero⟩
    let _ : NeZero g.m := ⟨mp.ne'⟩
    let _ : NeZero q := ⟨pq.ne_zero⟩
    let _ : NeZero n := ⟨np.ne'⟩
    have nq : 0<g.m*q*n := Nat.mul_pos (Nat.mul_pos mp pq.pos) np
    have hm := group_mode F hg
    have half : 2*|(g.h:ℝ)*((p*g.m*q*n:ℕ):ℝ)⁻¹| ≤ 1 := by simpa only [Nat.mul_assoc] using centered hm.2 sep nq
    have gr := (common_grid (J:=J) qn cq cn N b k R hm.1 pp lo hi half).2
    let M := ((g.m*q*n:ℕ):ℝ)
    let j := gridLabel (J:=J) P p
    have lx : 1 ≤ (p:ℝ)/P := (one_le_div pp).mpr lo
    have ux : (p:ℝ)/P < 2 := (div_lt_iff₀ pp).mpr hi
    have lab : j = label (J:=J) ((p:ℝ)/P) lx ux := by simp [j,gridLabel,lx,ux]
    have jr : (p:ℝ)/P ≤ ratio J j := lab ▸ (label_spec lx ux).1
    have mup : 0<M := Nat.cast_pos.mpr nq
    have ge : (p:ℝ)*M ≤ P*ratio J j*M := mul_le_mul_of_nonneg_right ((div_le_iff₀ pp).mp jr |>.trans_eq (mul_comm ..)) mup.le
    have ppM : 0<(p:ℝ)*M := mul_pos (Nat.cast_pos.mpr pr.pos) mup
    have idn : ((p*g.m*q*n:ℕ):ℝ) = (p:ℝ)*M := by dsimp [M]; push_cast; ring
    have v : 0<(P*ratio J j*M)⁻¹ := inv_pos.mpr (ppM.trans_le ge)
    have half' : 2*|(g.h:ℝ)*(P*ratio J j*M)⁻¹| ≤ 1 := by
      rw [idn,abs_mul,abs_of_pos (inv_pos.mpr ppM)] at half
      rw [abs_mul,abs_of_pos v]; exact le_trans (by gcongr) half
    have wgt : ruleWeight F N b (k+1) H P g j q u = (tariff q u:ℂ)*gridded N b (k+1) g.h P M j := by
      exact if_pos ⟨ok,v,half'⟩
    have e1 : entry F N b (k+1) H p R g q u = (tariff q u:ℂ)*mode N b (k+1) R (p*g.m*q*n) g.h := if_pos ok
    have e2 : gridEntry (J:=J) F N b (k+1) H R P g p q u = (tariff q u:ℂ)*(localPair (p*g.m) q n R g.h * gridded N b (k+1) g.h P M j) := by
      change ruleWeight F N b (k+1) H P g j q u * _ * _ = _
      rw [wgt,phases cq cn]; ring
    change ‖_ - localPair (p*g.m) q n R g.h * gridded N b (k+1) g.h P M (label (J:=J) ((p:ℝ)/P) lx ux)‖ ≤ _ at gr
    rw [← lab,← mode_eq] at gr
    rw [e1,e2,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (norm_nonneg _) (tariff_unit q u)).trans (gr.trans ?_)
    unfold gridError; push_cast; apply add_le_add_left; apply div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (box_spec F (group_box F hg)).1)
    exact_mod_cast (mem_Ico.mp hq).1.trans (Nat.le_mul_of_pos_right q np)
  · have z : ruleWeight F N b (k+1) H P g (gridLabel (J:=J) P p) q u = 0 := by simp [ruleWeight,packetWeight,ok]
    simp [entry,gridEntry,z,ok,gridError]; positivity

end
end Erdos970.Research.Group127
