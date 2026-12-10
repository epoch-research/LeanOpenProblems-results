import Submission.Proof.Group127End
import Submission.Proof.Group127Catalogue
import Submission.Proof.Group127Scales

/-! # Scheduled packet specialization with no prime-density assumption

The sampled slot alphabet is all integers up to the upper slot scale,
not an alphabet of physical lifts. The target bank is *only* normalized
after (7); its proved density pays the moment. The same group and owners
therefore satisfy the actual Packet126 fits, at a positive rational threshold. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Packet126 LinePack125 Real Filter ClassSmooth126
open scoped BigOperators Topology
noncomputable section

theorem scheduled_fits (r j : ℕ) {A β M α E a : ℝ} (hb : 0≤β) (hM : 0<M) (hE : 0≤E)
    (gridGap : 4*A+β<M) (slotGap : β+1<α) (order : 2*M < (r*j:ℕ)/2) (widthGap : β*(2*j+2)<a) : ∀ᶠ L : ℝ in atTop,
    let K := ⌊sqrt L⌋₊; let V := ⌊L^E⌋₊; let J := ⌈L^(2*β+20)⌉₊; let S := ⌊L^a⌋₊; let δ := L^(-β)
    ∀ (F : Family) (N H R : ℕ) (P : ℝ) (I O : Finset ℕ) (g : Key F.r), F.r=r → 0<N → 0<P → (H:ℝ) ≤ (L^A)^4 →
      (∀ p ∈ I, p.Prime ∧ F.cap<p ∧ P≤p ∧ (p:ℝ)<2*P ∧ 2*H<p) →
      L^M ≤ (g.Q:ℝ) → (g.Q:ℝ) ≤ L^(2*M) → (∀ i, L^α ≤ g.S i ∧ 2*(g.S i:ℝ) ≤ L^E) →
      Selected F N (radius N L) 8 H R O δ g I →
      ∃ (ne : (targets F g).Nonempty) (τ : ℚ), δ ≤ (τ:ℝ) ∧ 0<τ ∧
        let B := bank F ne; let W := ruleWeight (J:=J) F N (radius N L) 8 H P g; let cat := catalogue F.r K J V
        let menu := fun (w : Record F.r K J V) => w.menu (crtRule g.h W) g.m g.h S τ
        log cat.card ≤ log J+2*(F.r:ℝ)*K*log V ∧ (∀ w ∈ cat, Width B (menu w) S) ∧
        (∀ p ∈ I, ∃ w ∈ cat, Fits B (glyph g.m R) (menu w) τ p) := by
  let t := ⌈E*r/M⌉₊
  have le : E*r ≤ M*t := by rw [mul_comm M]; exact (div_le_iff₀ hM).mp (Nat.le_ceil _)
  filter_upwards [eventually_density_cost r j t hb order widthGap,eventually_collision r slotGap,
    grid_error_scaled 8 hb gridGap,(tendsto_rpow_atTop hM).eventually_ge_atTop (2*j+2:ℝ),
    (tendsto_rpow_atTop (show 0<M-4*A by linarith)).eventually_gt_atTop 1,eventually_ge_atTop (1:ℝ)] with L mom coll grid big hg hl
  dsimp only; intro F N H R P I O g hr npos pp cut owners low high slots sel
  let δ := L^(-β); let K := ⌊sqrt L⌋₊; let d := ⌈L^α⌉₊; let V := ⌊L^E⌋₊; let J := ⌈L^(2*β+20)⌉₊
  have lp := zero_lt_one.trans_le hl; have dt : 0<δ := rpow_pos_of_pos lp _
  have jp : 0<J := Nat.ceil_pos.mpr (rpow_pos_of_pos lp _); let _ : NeZero J := ⟨jp.ne'⟩
  have vp : 0<V := (Nat.one_le_floor_iff _).mpr (one_le_rpow hl hE)
  have kp : 0<K := (Nat.one_le_floor_iff _).mpr (one_le_sqrt.mpr hl)
  have dp : 0<d := Nat.ceil_pos.mpr (rpow_pos_of_pos lp _)
  have ds (i) : d ≤ g.S i := Nat.ceil_le.mpr (slots i).1
  have ks : K ≤ d := Nat.floor_le_of_le (by
    calc sqrt L ≤ L := sqrt_le_self_iff.mpr (Or.inr hl)
         _ = L^(1:ℝ) := rpow_one L |>.symm
         _ ≤ L^α := rpow_le_rpow_of_exponent_le hl (by linarith only [hb,slotGap])
         _ ≤ _ := Nat.le_ceil _)
  have pos := (box_spec F (group_box F sel.group)).2.1
  have bd := alphabet F pos (V:=V) (fun i => Nat.le_floor (by exact_mod_cast (slots i).2))
  have pq : 1<g.Q := by exact_mod_cast (show (1:ℝ)<g.Q by linarith only [low,big,Nat.cast_nonneg (α:=ℝ) j])
  have hj : 2*j ≤ g.Q := by exact_mod_cast (show (2:ℝ)*j ≤ g.Q by linarith only [low,big])
  have gh := group_mode F sel.group
  have ht : g.h.natAbs<g.Q := by
    have small : L^(4*A)<L^M := calc
      _ < L^(M-4*A)*L^(4*A) := lt_mul_of_one_lt_left (rpow_pos_of_pos lp _) hg
      _ = _ := by rw [← rpow_add lp,sub_add_cancel]
    have eq : (L^A)^4=L^(4*A) := by rw [← rpow_natCast (L^A) 4,← rpow_mul lp.le]; congr 1; push_cast; ring
    exact Nat.cast_lt.mp ((Nat.cast_le.mpr gh.2).trans_lt ((cut.trans_eq eq).trans_lt (small.trans_le low)))
  have pu : V^r ≤ g.Q^t := by
    have v0 : (V:ℝ) ≤ L^E := Nat.floor_le (rpow_nonneg lp.le _)
    exact_mod_cast calc (V:ℝ)^r ≤ (L^E)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) v0 _
                        _ = L^(E*r) := by rw [← rpow_natCast (L^E) r,← rpow_mul lp.le]
                        _ ≤ L^(M*t) := rpow_le_rpow_of_exponent_le hl le
                        _ = (L^M)^t := by rw [← rpow_natCast (L^M) t,← rpow_mul lp.le]
                        _ ≤ (g.Q:ℝ)^t := pow_le_pow_left₀ (rpow_nonneg lp.le _) low _
  obtain ⟨p,hp⟩ := sel.ne
  have dens := density F sel.group (owners p hp).2.2.2.2 (sel.absolute p hp)
  have dens' : δ*g.Q ≤ ((targets F g).card:ℝ) := (mul_le_mul_of_nonneg_right (by linarith only [dt] : δ≤6*δ) (Nat.cast_nonneg _)).trans dens
  have cost := mom g.Q (V^r) (targets F g).card pq hj pu high dens'
  have risk := coll K d (Nat.floor_le (sqrt_nonneg _)) (Nat.le_ceil _)
  have mesh := grid N H J _ _ npos cut gh.2 low (Nat.le_ceil _)
  exact catalogue_of_budget F (k:=7) sel dt pp vp owners pos bd (fun i => ks.trans (ds i)) ds kp dp pq ht mesh
    (by simpa only [hr] using risk) (by simpa only [hr] using cost)

end
end Erdos970.Research.Group127
