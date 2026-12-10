import Submission.Proof.Focus127Group
import Submission.Proof.Focus127Entropy
import Submission.Proof.Focus127Order

/-! # Scheduled focus for an input group (not a newly selected group) -/
namespace Erdos970.Research.Focus127
open Finset Group127 Supply126 Surplus127 Packet126 LinePack125 ClassSmooth126 Real Filter
open scoped BigOperators Classical Topology
noncomputable section

/-- All witnesses refer to this exact group key, signed mode, physical lift
and window. `F.Q` is the requested target set (the veto bank `F.T` may be
larger). `Y` is the lower endpoint of the single target dyad, `g.Q`. -/
def Explains (F : Family) (g : Key F.r) (I : Finset ℕ) (N b k H P R K G V S : ℕ) (δ Jmin : ℝ) : Prop :=
  ∃ (box : ∀ p ∈ I, P≤p ∧ p<2*P) (ne : (Group127.targets F g).Nonempty) (τ : ℚ), δ ≤ (τ:ℝ) ∧ 0<τ ∧
    let X := ownerBox I P g.m R box; let B := bank F ne; let cat := catalogue F.r K G V
    let W := ruleWeight (J:=G) F N b k H P g
    ∃ w ∈ cat, ∃ l : Line, let menu := w.menu (crtRule g.h W) g.m g.h S τ
      Focused X B menu τ g.m R g.Q (cat.card*lineBudget S τ) l ∧
        Jmin ≤ ((support X B (glyph g.m R) menu τ l).card:ℝ)

/-- Public score/size interface for a single bounded group. There are no
packing, sampling, CRT-independence, PNT, or erasure-budget inputs. `u`
is the exponent of the slot alphabet. Constants are fixed before `L`;
the threshold is uniform in the whole finite instance, in particular `R`.
The cohort may be as sparse as `P exp(-c sqrt L log L)`. -/
theorem scheduled_focus (r : ℕ) {A b M α u c v : ℝ} (hb : 0≤b) (hu : 0≤u) (hc : 0≤c) (hv : 0<v)
    (meshGap : 4*A+b<M) (slotGap : b+1<α) (hr : 0<r) (slotsMany : 500*b≤r)
    (targetScale : 100*b+10<M) : ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop,
    let δ := L^(-b); let K := ⌊sqrt L⌋₊; let G := ⌈L^(2*b+20)⌉₊; let V := ⌊L^u⌋₊; let S := ⌊L^(M/8)⌋₊
    ∀ (F : Family) (N H P R : ℕ) (g : Key F.r) (I : Finset ℕ), F.r=r → log N=L → 0<P →
      v*L ≤ log P → log P ≤ L → (H:ℝ) ≤ (L^A)^4 → g ∈ groups F H →
      L^M ≤ (g.Q:ℝ) → (g.Q:ℝ) ≤ L^(2*M) → (∀ i, L^α ≤ (g.S i:ℝ) ∧ 2*(g.S i:ℝ) ≤ L^u) →
      (∀ p ∈ I, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*H<p) →
      (∀ p ∈ I, 6*δ ≤ qscore F N (radius N L) 8 H p R g) →
      (P:ℝ)*exp (-c*scaleLoss L) ≤ I.card →
      Explains F g I N (radius N L) 8 H P R K G V S δ ((P:ℝ)*exp (-C*scaleLoss L)) := by
  have hM : 0<M := by linarith
  let j := ⌈5*M/r⌉₊
  obtain ⟨ord,wid⟩ := order_margins M b r hM hr slotsMany (by linarith)
  let t := ⌈u*r/M⌉₊
  have le : u*r ≤ M*t := by rw [mul_comm M]; exact (div_le_iff₀ hM).mp (Nat.le_ceil _)
  obtain ⟨D,hD,entropy⟩ := catalogue_price r hb hM.le hu
  let C := c+D
  have Cp : 0<C := add_pos_of_nonneg_of_pos hc hD
  refine ⟨C,Cp,?_⟩
  filter_upwards [entropy,dyad_prices hb (show 8*b+8<M by linarith),beats_loss hv Cp.le,
    order_price (show 1≤M by linarith) hv,eventually_density_cost r j t hb ord wid,eventually_collision r slotGap,
    grid_error_scaled 8 hb meshGap,(tendsto_rpow_atTop hM).eventually_ge_atTop (max (exp 2) (2*j+2:ℝ)),
    eventually_gt_atTop (1:ℝ)] with L ent prices beat post mom coll grid big hl
  dsimp only; intro F N H P R g I rank eqn pp pl pu cut hg low high slots owners score dense
  let δ := L^(-b); let K := ⌊sqrt L⌋₊; let d := ⌈L^α⌉₊; let V := ⌊L^u⌋₊; let G := ⌈L^(2*b+20)⌉₊; let S := ⌊L^(M/8)⌋₊
  have lp := zero_lt_one.trans hl; have dt : 0<δ := rpow_pos_of_pos lp _
  have npos : 0<N := by
    by_contra! hn; have z : N=0 := by omega
    rw [z,Nat.cast_zero,log_zero] at eqn; linarith
  have neI : I.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr pp) (exp_pos _)).trans_le dense))
  have ⟨p,hp⟩ := neI
  have den6 := density F hg (owners p hp).2.2.2.2 (score p hp)
  have dens : δ*g.Q ≤ ((Group127.targets F g).card:ℝ) := (mul_le_mul_of_nonneg_right (by linarith only [dt] : δ≤6*δ) (Nat.cast_nonneg _)).trans den6
  have yp : 0<(g.Q:ℝ) := (rpow_pos_of_pos lp _).trans_le low
  have yl : 1≤log (g.Q:ℝ) := by
    have h := log_le_log (exp_pos 2) (((le_max_left ..).trans big).trans low)
    rw [log_exp] at h; linarith
  obtain ⟨rm,jl,powSave⟩ := post P g.Q pp pl pu yl high
  let n := crtOrder P g.Q
  have room : (2*g.Q)^n ≤ P := (Nat.pow_le_pow_right (by exact_mod_cast (show 0<(2:ℝ)*g.Q by positivity)) (by omega : n≤2*n)).trans rm
  obtain ⟨ygt,sp,loss,gap,ratio⟩ := prices P g.Q _ n pp pu low dens jl
  have kp : 0<K := (Nat.one_le_floor_iff _).mpr (one_le_sqrt.mpr hl.le)
  have dp : 0<d := Nat.ceil_pos.mpr (rpow_pos_of_pos lp _)
  have vp : 0<V := (Nat.one_le_floor_iff _).mpr (one_le_rpow hl.le hu)
  have gp : 0<G := Nat.ceil_pos.mpr (rpow_pos_of_pos lp _)
  let _ : NeZero G := ⟨gp.ne'⟩
  have ds i : d ≤ g.S i := Nat.ceil_le.mpr (slots i).1
  have ks : K ≤ d := Nat.floor_le_of_le (by
    calc sqrt L ≤ L := sqrt_le_self_iff.mpr (Or.inr hl.le)
         _ = L^(1:ℝ) := (rpow_one _).symm
         _ ≤ L^α := rpow_le_rpow_of_exponent_le hl.le (by linarith)
         _ ≤ _ := Nat.le_ceil _)
  have alph (i) : 2*g.S i ≤ V := Nat.le_floor (by exact_mod_cast (slots i).2)
  have hj : 2*j ≤ g.Q := by
    have q := ((le_max_right ..).trans big).trans low
    exact_mod_cast (show 2*(j:ℝ) ≤ g.Q by linarith only [q])
  have pu' : V^r ≤ g.Q^t := by
    have v0 : (V:ℝ) ≤ L^u := Nat.floor_le (rpow_nonneg lp.le _)
    exact_mod_cast calc (V:ℝ)^r ≤ (L^u)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) v0 _
                        _ = L^(u*r) := by rw [← rpow_natCast (L^u) r,← rpow_mul lp.le]
                        _ ≤ L^(M*t) := rpow_le_rpow_of_exponent_le hl.le le
                        _ = (L^M)^t := by rw [← rpow_natCast (L^M) t,← rpow_mul lp.le]
                        _ ≤ (g.Q:ℝ)^t := pow_le_pow_left₀ (rpow_nonneg lp.le _) low _
  have mode := group_mode F hg
  have ht : g.h.natAbs<g.Q := by
    have small : L^(4*A) < L^M := rpow_lt_rpow_of_exponent_lt hl (by linarith)
    have e : (L^A)^4 = L^(4*A) := by rw [←rpow_natCast (L^A) 4,←rpow_mul lp.le]; congr 1; push_cast; ring
    exact Nat.cast_lt.mp ((Nat.cast_le.mpr mode.2).trans_lt ((cut.trans_eq e).trans_lt (small.trans_le low)))
  have cost := mom g.Q (V^r) _ ygt hj pu' high dens
  have risk := coll K d (Nat.floor_le (sqrt_nonneg L)) (Nat.le_ceil _)
  obtain ⟨ne,τ,tlo,tp,width,fit⟩ := group_fits F (k:=7) dt pp vp hg neI owners score alph (fun i => ks.trans (ds i)) ds kp dp ygt ht
    (grid N H G _ _ npos cut mode.2 low (Nat.le_ceil _)) (by simpa only [rank] using risk) (by simpa only [rank] using cost)
  let Z := (catalogue F.r K G V).card*lineBudget S τ
  let Jmin := (P:ℝ)*exp (-C*scaleLoss L)
  have price : (Z:ℝ) ≤ exp (D*scaleLoss L) := by dsimp only [Z]; rw [rank]; exact ent τ tlo
  have count : (Z:ℝ)*Jmin ≤ (I.card:ℝ) := calc
    _ ≤ exp (D*scaleLoss L)*Jmin := mul_le_mul_of_nonneg_right price (by dsimp [Jmin]; positivity)
    _ = (P:ℝ)*exp (-c*scaleLoss L) := by dsimp [Jmin,C]; rw [mul_left_comm _ (P:ℝ),← exp_add]; congr 2; ring
    _ ≤ _ := dense
  have beats := beat P pp pl
  have bigS : 2*P*((S:ℝ)/((δ/2)*g.Q))^n < Jmin := calc
    _ ≤ 2*P*exp (-(log P)/24) := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) ratio _).trans powSave) (by positivity)
    _ < _ := beats.1
  have zp : 0<Z := by
    have cc : (catalogue F.r K G V).Nonempty := by obtain ⟨w,hw,_⟩ := fit p hp; exact ⟨w,hw⟩
    have hτ : τ≤1 := by
      obtain ⟨w,_,hh⟩ := fit p hp
      exact hh.trans ((sum_le_sum (fun q hq => (show (if glyph g.m R q p ∈ w.menu _ _ _ _ _ q then (bank F ne).weight q else 0) ≤ (bank F ne).weight q by
        split_ifs <;> first | exact le_rfl | exact (bank F ne).nonneg q hq))).trans_eq (bank F ne).total)
    have one : 1 ≤ 4*(S:ℚ)/τ := (one_le_div tp).mpr (by have : (1:ℚ)≤S := Nat.one_le_cast.mpr sp; linarith)
    exact Nat.mul_pos cc.card_pos (pow_pos ((Nat.one_le_floor_iff _).mpr one) _)
  have rich : Z < I.card := by exact_mod_cast (show (Z:ℝ)<I.card from (lt_mul_of_one_lt_right (Nat.cast_pos.mpr zp) beats.2).trans_le count)
  have sieve := (mul_lt_mul_of_pos_left bigS (Nat.cast_pos.mpr zp)).trans_le count
  let box := fun p (hp : p∈I) => And.intro (owners p hp).2.2.1 (owners p hp).2.2.2.1
  obtain ⟨w,hw,l,focus⟩ := packet_line (crtRule g.h (ruleWeight (J:=G) F N (radius N L) 8 H P g)) box
    (fun p hp => (owners p hp).1) (modulus_price F hg).1 ygt (fun _ h => (mem_Ico.mp (mem_inter.mp h).1).1)
    (fun _ h => (mem_Ico.mp (mem_inter.mp h).1).2.le) sp dt tlo width fit gap room loss rich sieve
  refine ⟨box,ne,τ,tlo,tp,w,hw,l,focus,?_⟩
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr zp : (0:ℝ)<Z)).mp
  apply count.trans; exact_mod_cast focus.certified.2.1

end
end Erdos970.Research.Focus127
