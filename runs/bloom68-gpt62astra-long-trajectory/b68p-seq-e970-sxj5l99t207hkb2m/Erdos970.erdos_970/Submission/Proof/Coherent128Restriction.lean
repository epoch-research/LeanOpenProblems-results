import Submission.Proof.Coherent128Fixed

/-! # Owners128 restricted focusing, with the representative pinned on *every* run

Use the actual family supplied by `Owners128.restricted_family` and the
same rich-focus components as `Owners128.restricted_focus`. Here the full
dyad endpoint suffices to install all abscissas in the fixed prefix lift;
we also retain the actual physical line formula in `Readout`. -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126 Group127 LinePack125
open scoped Classical Topology
noncomputable section

def Readout (z : Square) (P : ℕ) (O Q : Finset ℕ) (M C : ℝ) : Prop :=
  ∃ (f : ℚ) (Y : ℕ) (E U : Finset ℕ), boxed z.N f ∧ E ⊆ O ∧ P*exp (-C*scaleLoss z.L) ≤ E.card ∧
    (∀ p ∈ E, Hit z f p) ∧ z.L^M ≤ (Y:ℝ) ∧ U ⊆ Q ∧ sqrt Y < (U.card:ℝ) ∧
    (∀ q ∈ U, q.Prime ∧ q ∈ z.n.primeFactors ∧ Hit z f q) ∧
    ∃ (l : Line) (m : ℕ), f=l.physical m (lift z % m:ℕ) ∧ ∀ p ∈ E, l.On (ordinate m (lift z)) p

/-- Restricted-target theorem at the same explicit `lift z`. Unlike an
application of the word-level interface, there is not even an existential
intermediate CRT representative depending on the rerun. -/
theorem restricted_at_prefix {K ε : ℝ} (kp : 0≤K) (ep : 0<ε) :
    ∃ M₀ > (0:ℝ), ∀ M ≥ M₀, ∀ {v w c : ℝ}, (1:ℝ)/3<v → w<1/2 → 0≤c →
      ∃ C > (0:ℝ), ∀ᶠ z in large, ∀ (P : ℕ) (O Q : Finset ℕ), (z.N:ℝ)^v ≤ P → 2*(P:ℝ)≤(z.N:ℝ)^w →
        P*exp (-c*scaleLoss z.L) ≤ O.card → (∀ p ∈ O, P≤p ∧ p<2*P ∧ SharpRow z.x z.n z.a K p) →
        Q ⊆ fullBank z.L M (2*M) → ε ≤ recip Q → Readout z P O Q M C := by
  obtain ⟨A,b,α,B,r,M₀,m₀,ha,amp,win,size,slot,bp,width,rp,many,gaps⟩ := Owners128.schedule kp ep
  refine ⟨M₀,m₀,?_⟩; intro M hm v w c hv hw hc
  have vp : 0<v := by linarith only [hv]
  have ap : 0<α := by linarith only [ha,size]
  obtain ⟨grid,sep,banks,scale⟩ := gaps M hm
  obtain ⟨D,dp,focus⟩ := rich_focus_at r ha win grid size sep slot (mul_pos ap bp).le hc vp rp many scale
  have fam := restricted_family (by linarith only [ha] : 0<A) (m₀.trans_le hm) ap width bp rp banks hv hw amp
  refine ⟨D,dp,?_⟩
  filter_upwards [side_grows.eventually fam,log_grows.eventually focus,log_grows.eventually_ge_atTop 1,
    area_grows.eventually_gt_atTop 1,aperture_box dp.le,area_grows.eventually (log_power_gap (2*M) (by norm_num : (0:ℝ)<1/2))] with z family run hl big box below
  intro P O Q lo hi ct owners sub mass
  let N := z.N; let L := z.L; let R := lift z
  have np := zero_lt_one.trans big; have pp' := (rpow_pos_of_pos np v).trans_le lo
  have upper : (P:ℝ)≤(N:ℝ)^w := by linarith only [hi,Nat.cast_nonneg (α:=ℝ) P]
  have pl : v*L≤log P := (log_rpow np v) ▸ log_le_log (rpow_pos_of_pos np v) lo
  have pu : log P≤L := log_le_log pp' (upper.trans ((rpow_le_rpow_of_exponent_le big.le (show w≤1 by linarith only [hw])).trans_eq (rpow_one _)))
  obtain ⟨F,rank,hX,hW,hZ,qeq,seq,deq,_,inst,rich⟩ := family z.n z.a z.full P O Q lo upper owners sub mass
  have qt : F.Q ⊆ fullBank L M (2*M) := qeq ▸ sub
  have st := seq.subset
  have sq : (z.N:ℝ)^(1/2:ℝ)=(z.x:ℝ) := by rw [←sqrt_eq_rpow]; simp [sqrt_sq]
  have no : O.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos pp' (exp_pos _)).trans_le ct))
  have small (p) (hp : p ∈ O) : p≤z.x := Nat.cast_le.mp ((show (p:ℝ)≤2*P by exact_mod_cast (owners p hp).2.1.le).trans ((hi.trans (rpow_le_rpow_of_exponent_le big.le hw.le)).trans_eq sq))
  obtain ⟨p₀,h₀⟩ := no
  have cap := (rich p₀ h₀).2.1.le.trans (small _ h₀)
  change 2*L^(2*M)<(z.N:ℝ)^(1/2:ℝ) at below; rw [sq] at below
  have targ (q) (hq : q ∈ F.Q) : (R:ZMod q)=z.digit q := by
    obtain ⟨pr,_,up⟩ := mem_band.mp (mem_filter.mp (qt hq)).1
    exact lift_digit z pr (Nat.cast_le.mp (by linarith only [up,below,Nat.cast_nonneg (α:=ℝ) q] : (q:ℝ)≤z.x))
  have rows (p) (hp : p ∈ O) := lift_digit z (rich p hp).1 (small _ hp)
  obtain ⟨g,I,sel,vol,foc⟩ := run F N P R K O z.digit rank rfl hX hW hZ (Nat.cast_pos.mp np) (Nat.cast_pos.mp pp') kp pl pu ct qt st (by simp [deq]) rich rows (fun _ hj _ hq =>
    lift_digit z (Nat.prime_of_mem_primeFactors hq) (((Nat.le_of_mem_primeFactors hq).trans (F.le_cap hj)).trans cap))
  obtain ⟨l,E,U,ei,two,count,span,bd,fd,abs,hit,high,uq,us⟩ := foc.readout z.digit (fun p hp => rows p (sel.sub hp)) (fun q hq => targ q (mem_inter.mp hq).2)
  let f := l.physical g.m (R%g.m:ℕ)
  obtain ⟨_,bet,height⟩ := aperture hl dp.le (Nat.cast_pos.mp pp') two count span bd abs vol
  have den : (f.den:ℝ)≤l.beta.den := Nat.cast_le.mpr (Nat.le_of_dvd l.beta.den_pos fd)
  refine ⟨f,g.Q,E,U,box f (by linarith only [den,bet,exp_pos (D*scaleLoss L)]) height,ei.trans sel.sub,count,fun p hp => (hit p hp).2,
    (group_ranges F sel.group qt st).1.1,uq.trans qeq.subset,high,fun q hq => ⟨(us q hq).1,inst q (qeq.subset (uq hq)),(us q hq).2.2.2⟩,
    l,g.m,rfl,fun p hp => (hit p hp).1⟩

/-- Launch from *any* prescribed positive mass of owners, at the same lift. -/
theorem dense_at_prefix {v w η ε : ℝ} (hv : (1:ℝ)/3<v) (vw : v<w) (hw : w<1/2) (hp : 0<η) (ep : 0<ε) :
    ∃ K > (0:ℝ), ∃ M₀ > (0:ℝ), ∀ M ≥ M₀, ∃ C > (0:ℝ), ∀ᶠ z in large, ∀ S Q,
      S ⊆ band z.N v w → η ≤ recip S → Q ⊆ fullBank z.L M (2*M) → ε ≤ recip Q →
      ∃ (P : ℕ) (O : Finset ℕ), (z.N:ℝ)^v ≤ (P:ℝ) ∧ 2*(P:ℝ) ≤ (z.N:ℝ)^w ∧ O ⊆ S ∧
        (∀ p ∈ O, P≤p ∧ p<2*P ∧ SharpRow z.x z.n z.a K p) ∧ Readout z P O Q M C := by
  obtain ⟨K,kp,d,dp,own⟩ := dense_owners hv vw hw hp
  obtain ⟨M₀,mp,next⟩ := restricted_at_prefix kp.le ep
  refine ⟨K,kp,M₀,mp,?_⟩; intro M hm
  obtain ⟨C,cp,choose⟩ := next M hm hv hw (by norm_num : (0:ℝ)≤1)
  refine ⟨C,cp,?_⟩
  filter_upwards [side_grows.eventually own,choose,log_grows.eventually (dense_to_sparse dp)] with z rows focus convertCount
  intro S Q sub mass qt qm
  obtain ⟨P,O,_,lo,hi,os,count,sharp⟩ := rows z.n z.a z.full S sub mass
  exact ⟨P,O,lo,hi,os,sharp,focus P O Q lo hi (by simpa only [neg_one_mul] using convertCount P O count) sharp qt qm⟩

end
end Erdos970.Research.Coherent128
