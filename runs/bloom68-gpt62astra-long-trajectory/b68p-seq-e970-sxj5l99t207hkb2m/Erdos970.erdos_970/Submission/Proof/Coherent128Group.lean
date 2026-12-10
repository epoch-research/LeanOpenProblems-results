import Submission.Proof.Coherent128Inputs
import Submission.Proof.Coherent128Fixed

/-! # Veto on the same physical lift, line, and supplying key

The sparse line is used to identify the chart and certify the short period;
the signed group estimate is applied on the original dense set `O`. -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126 Surplus127 Group127 LinePack125 ClassSmooth126
open scoped Classical Topology
noncomputable section

/-- A forced pole belongs to the retained common modulus before any
short-period estimate. In particular it cannot disappear in a tuple mask. -/
theorem group_pole (F : Family) {H : ℕ} {g : Key F.r} (hg : g ∈ groups F H) : g.t ∈ F.P ∧ g.t ∣ g.m := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  exact ⟨(eligible_name F.X_nonneg ((mem_atoms F).mp hx).2.1).pole,dvd_mul_right ..⟩

/-- Both tests consume the CRT representative fixed on the entire prefix.
In the last alternative the pole is too small to be a planted defect. -/
theorem veto_columns {s : Params} (hs : Ready s) {K d : ℝ} (kp : 0≤K) (dp : 0<d) :
    ∀ᶠ z in large, ∀ (P : ℕ) (O : Finset ℕ) (f : ℚ) (F : Family),
      Cohort z f K d P O → boxed z.N f → Columns z s F P O K f →
      (f.den:ℝ)≤z.L^s.J ∧ 1+|(f:ℝ)|/z.N≤z.L^s.J ∧
        ∃ t ∈ F.P, t=1 ∨ Hit z f t ∨ (t:ℝ)≤z.L^(2*s.M) := by
  have vp : 0<v₀ := by norm_num [v₀]
  have bp : 0≤ s.b := by linarith only [hs.win,hs.height]
  have ap : 0≤ s.A := by linarith only [hs.height]
  have sp : 0≤ s.α := by linarith only [hs.floorExp,hs.height]
  let η := v₀/8
  have ep : 0<η := by dsimp [η]; positivity
  let B := max (max ((2:ℝ)^(s.r+1)) 2) d⁻¹
  have b₂ : 2≤B := (le_max_right ..).trans (le_max_left ..)
  have bᵣ : (2:ℝ)^(s.r+1)≤B := (le_max_left ..).trans (le_max_left ..)
  obtain ⟨C,cp,line⟩ := rich_focus_at s.r hs.height hs.win hs.grid hs.floorExp hs.sep hs.slotGap
    (mul_nonneg sp (show 0≤ s.B by positivity)) (by norm_num : (0:ℝ)≤1) vp hs.rank hs.many hs.targets
  have veto := Short127.selected_veto B s.b s.A η ep ap b₂
  filter_upwards [log_grows.eventually line,log_grows.eventually veto,
    log_grows.eventually (Short127.focus_period ep cp.le),log_grows.eventually (dense_to_sparse dp),
    aperture_box cp.le,sparse_many cp.le vp,log_grows.eventually_ge_atTop 1,area_grows.eventually_ge_atTop 2] with z focus stop period convertDense box many hl big
  intro P O f F c hf cols
  let L := z.L; let N := z.N; let R := lift z; let H := ⌊F.W^4⌋₊
  have bn : 1≤(N:ℝ) := by linarith only [big]
  have np' := zero_lt_one.trans_le bn; have np := Nat.cast_pos.mp np'
  have lp : 0<L := zero_lt_one.trans_le hl
  have pp' := (rpow_pos_of_pos np' v₀).trans_le c.lower
  have pp := Nat.cast_pos.mp pp'
  have pl : v₀*L≤log P := (log_rpow np' v₀) ▸ log_le_log (rpow_pos_of_pos np' v₀) c.lower
  have hi : (P:ℝ)≤(N:ℝ)^w₀ := by linarith only [c.upper,Nat.cast_nonneg (α:=ℝ) P]
  have pu : log P≤L := log_le_log pp' (hi.trans ((rpow_le_rpow_of_exponent_le bn (show w₀≤1 by norm_num [w₀])).trans_eq (rpow_one _)))
  have dense := convertDense P O c.count
  have ne : O.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos pp' (exp_pos _)).trans_le dense))
  have rows {p : ℕ} (hp : p ∈ O) := c.rows p hp
  have pc {p : ℕ} (hp : p ∈ O) : p≤z.x := by
    have two := (c.upper.trans (rpow_le_rpow_of_exponent_le bn (show w₀≤1/2 by norm_num [w₀])))
    rw [←sqrt_eq_rpow,show sqrt (z.N:ℝ)=(z.x:ℝ) by simp [Square.N,sqrt_sq]] at two
    exact_mod_cast (show (p:ℝ)≤z.x from (show (p:ℝ)≤2*P by exact_mod_cast (rows hp).2.1.le).trans two)
  have rowLift {p : ℕ} (hp : p ∈ O) : (R:ZMod p)=z.digit p := lift_digit z (rows hp).2.2.1.1 (pc hp)
  have targ {q : ℕ} (hq : q ∈ F.Q) : (R:ZMod q)=z.digit q := lift_digit z (fullBank_prime (cols.targets hq)) (cols.qhit q hq).1
  have cut : (H:ℝ)≤F.W^4 := Nat.floor_le (pow_nonneg (zero_le_one.trans F.hW) _)
  obtain ⟨g,I,sel,mp,foc⟩ := focus F N P R K O z.digit cols.rank rfl cols.X cols.W cols.Z np pp kp pl pu
    (by simpa only [neg_one_mul] using dense) cols.targets cols.slots cols.defect (fun p hp => by
      obtain ⟨lo,hi',sh,_⟩ := rows hp; obtain ⟨ab,sep,r⟩ := cols.rich p hp
      exact ⟨sh.1,ab,lo,hi',sep,r⟩) (fun _ => rowLift) (fun _ hj _ hq =>
      lift_digit z (Nat.prime_of_mem_primeFactors hq) (((Nat.le_of_mem_primeFactors hq).trans (F.le_cap hj)).trans cols.cap))
  have qr := (group_ranges F sel.group cols.targets cols.slots).1
  obtain ⟨l,E,_,sub,j2,ct,span,bd,fd,abs,hit,_⟩ := foc.readout z.digit (fun _ hp => rowLift (sel.sub hp)) (fun _ hp => targ (mem_inter.mp hp).2)
  let f' := l.physical g.m (R%g.m:ℕ)
  obtain ⟨_,bet,hgt⟩ := aperture hl cp.le pp j2 ct span bd abs mp
  have den : (f'.den:ℝ)≤l.beta.den := Nat.cast_le.mpr (Nat.le_of_dvd l.beta.den_pos fd)
  have hf' := box f' (by linarith only [den,bet,exp_pos (C*scaleLoss L)]) hgt
  have eqn : f=f' := identify big hf hf' z.digit ((many P c.lower).trans_le ct) (fun p hp => by
    obtain ⟨_,_,sh,matchF⟩ := rows (sel.sub (sub hp)); exact ⟨sh.1,matchF,(hit p hp).2⟩)
  have per := period l N P g.m R E.card g.h np pp j2 ct span bd abs mp
  have chart : f=(R%g.m:ℕ)+g.m*l.beta := eqn.trans (by simp only [f',Line.physical,Int.cast_natCast])
  have oc : (0:ℝ)<O.card := Nat.cast_pos.mpr ne.card_pos
  have pop : (P:ℝ)/O.card≤B*L := by
    have mass := (div_le_iff₀ lp).mp c.count
    have base : (P:ℝ)≤d⁻¹*(O.card*L) := by simpa only [←mul_assoc,inv_mul_cancel₀ dp.ne',one_mul] using mul_le_mul_of_nonneg_left mass (inv_nonneg.mpr dp.le)
    apply (div_le_iff₀ oc).mpr; calc (P:ℝ) ≤ _ := base
                                    _ ≤ B*(O.card*L) := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
                                    _ = _ := by ring
  have rank : (2:ℝ)^(F.r+1)≤B := cols.rank ▸ bᵣ
  have qlo : L^(20*s.e)≤(g.Q:ℝ) := (by rw [←rpow_natCast]; exact rpow_le_rpow_of_exponent_le hl hs.price : L^(20*s.e)≤L^s.M).trans qr.1
  have run := stop F g N H P R O I f l.beta np rfl (by simpa only [η,show 8*(v₀/8)=v₀ by ring] using pl) pp cols.mode cols.X cols.W cut rank qlo pop chart per.1 (eqn ▸ per.2) (fun p hp =>
    ⟨(rows hp).2.2.1.1,(cols.rich p hp).1,(rows hp).1,(rows hp).2.1,rowLift hp ▸ (rows hp).2.2.2⟩)
    (fun q hq => targ hq ▸ (cols.qhit q hq).2) (fun q hq => (lift_digit z (fullBank_prime (cols.slots hq)) (cols.shit q hq).1) ▸ (cols.shit q hq).2) sel
  obtain ⟨D,fr,fb,_,_⟩ := run
  obtain ⟨ht,tm⟩ := group_pole F sel.group
  refine ⟨fb,fr.trans (pow_le_pow_right₀ hl (show 20*s.e≤21*s.e by omega)),g.t,ht,?_⟩
  rcases cols.poles _ ht with sent | ⟨pr,installed⟩
  · exact Or.inl sent
  right; by_cases hitT : Hit z f g.t
  · exact Or.inl hitT
  right; by_contra! gt
  have price : L^(20*s.e)≤L^(2*s.M) := by rw [←rpow_natCast]; exact rpow_le_rpow_of_exponent_le hl (by linarith only [hs.price,hs.sep,sp])
  have mode : (H:ℝ)≤L^(2*s.M) := calc
    _ ≤ F.W^4 := cut
    _ = L^(s.A*4) := by rw [cols.W,←rpow_natCast (L^s.A) 4,←rpow_mul lp.le]; norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le hl (by linarith only [hs.grid,bp,hs.sep,sp])
  have strict : g.h.natAbs < g.t := Nat.cast_lt.mp ((Nat.cast_le (α:=ℝ).mpr (group_mode F sel.group).2).trans_lt (mode.trans_lt gt))
  have miss : ¬(g.t:ℤ) ∣ f.num-f.den*(R%g.m:ℕ) := by
    intro dv; apply hitT; change Matches f g.t (z.digit g.t)
    rw [←lift_digit z pr installed]; exact hit_of_dvd pr tm dv
  exact (Short127.planted (group_mode F sel.group).1 chart pr tm strict miss).2 _ D (price.trans_lt gt)

end
end Erdos970.Research.Coherent128
