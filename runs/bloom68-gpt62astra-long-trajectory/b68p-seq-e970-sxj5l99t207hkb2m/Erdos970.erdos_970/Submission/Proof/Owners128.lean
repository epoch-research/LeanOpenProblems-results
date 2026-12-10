import Submission.Proof.Owners128Launch
import Submission.Proof.Owners128Supply
import Submission.Proof.Focus127

/-! # Official square → a secondary-rich cohort and one restricted physical focus

`exists_full` keeps the actual official witness. `dense_owners` starts with a
prescribed set of owners of positive reciprocal mass. For reruns, use
`restricted_focus` on *any* previous secondary-sharp subcohort of the
specified density; it never chooses another word, translate or owner dyad.
See `Owners128-interface.md` for the consumer signatures and quantifier order. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126 Focus127 LinePack125
open scoped Topology
noncomputable section

/-- Extract one rational on actual installed offset digits at both the requested
owners and the requested targets. `M₀` depends only on the secondary tariff
and requested target mass; fix any `M≥M₀` before taking the square large. -/
theorem restricted_focus {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ M₀ > (0:ℝ), ∀ M ≥ M₀, ∀ {v w c : ℝ}, (1:ℝ)/3 < v → v ≤ w → w < 1/2 → 0 ≤ c →
      ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
        let N := ((x^2 : ℕ) : ℝ); let L := log N
        ∀ (n : ℕ) (a : ℤ), Full x n a → ∀ (P : ℕ) (O Q : Finset ℕ),
          N^v ≤ (P:ℝ) → (P:ℝ) ≤ N^w → (P:ℝ)*exp (-c*scaleLoss L) ≤ O.card →
          (∀ p ∈ O, P ≤ p ∧ p < 2*P ∧ SharpRow x n a K p) →
          Q ⊆ fullBank L M (2*M) → ε ≤ recip Q →
          ∃ (f : ℚ) (Y : ℕ) (E U : Finset ℕ),
            (f.den:ℝ) ≤ exp (C*scaleLoss L) ∧ |(f:ℝ)| ≤ N*exp (C*scaleLoss L) ∧
            E ⊆ O ∧ (P:ℝ)*exp (-C*scaleLoss L) ≤ E.card ∧
            (∀ p ∈ E, Matches f p (-(a:ZMod p))) ∧
            (∃ j : ℕ, Y = 2^j) ∧ L^M ≤ (Y:ℝ) ∧ 2*(Y:ℝ) ≤ L^(2*M) ∧
            U ⊆ Q ∧ sqrt Y < (U.card:ℝ) ∧
            ∀ q ∈ U, q.Prime ∧ q ∈ n.primeFactors ∧ Y ≤ q ∧ q < 2*Y ∧ Matches f q (-(a:ZMod q)) := by
  obtain ⟨A,b,α,B,r,M₀,m₀,ha,amp,win,small,slot,bp,width,rp,many,gaps⟩ := schedule hK hε
  refine ⟨M₀,m₀,?_⟩; intro M hm v w c hv _ hw hc
  have vp : 0<v := by linarith only [hv]
  have ap : 0<α := by linarith only [ha,small]
  obtain ⟨grid,sep,banks,scale⟩ := gaps M hm
  obtain ⟨D,dp,focus⟩ := rich_focus r ha win grid small sep slot (mul_pos ap bp).le hc vp rp many scale
  have fam := restricted_family (by linarith only [ha] : 0<A) (m₀.trans_le hm) ap width bp rp banks hv hw amp
  have grow := tendsto_log_atTop.comp square_tendsto
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [fam,grow.eventually focus,grow.eventually_ge_atTop 1,(tendsto_log_atTop.comp grow).eventually_ge_atTop 11,
    square_tendsto.eventually_gt_atTop 1] with x family choose hl ell big
  dsimp only; intro n a full P O Q lo hi dense owners mask mass
  let N := x^2; let L := log (N:ℝ); let z := scaleLoss L
  change 1≤L at hl; change 11≤log L at ell; change 1<(N:ℝ) at big
  have np := zero_lt_one.trans big
  have pp' := (rpow_pos_of_pos np v).trans_le lo
  have pp := Nat.cast_pos.mp pp'
  have pl : v*L≤log P := (log_rpow np v) ▸ log_le_log (rpow_pos_of_pos np v) lo
  have pu : log P ≤ L := log_le_log pp' (hi.trans ((rpow_le_rpow_of_exponent_le big.le (show w≤1 by linarith only [hw])).trans_eq (rpow_one _)))
  obtain ⟨F,hr,XX,WW,ZZ,qeq,seq,deq,_,installed,rich⟩ := family n a full P O Q lo hi owners mask mass
  have qt : F.Q ⊆ fullBank L M (2*M) := qeq ▸ mask
  have st : F.S ⊆ fullBank L α (α*B) := seq.subset
  let ρ := fun s : ℕ => -(a:ZMod s)
  obtain ⟨R,rows,targets,_,g,I,sel,modu,foc⟩ := choose F N P K O ρ hr rfl XX WW ZZ (Nat.cast_pos.mp np) pp hK
    pl pu dense qt st (by simp [deq]) rich
  obtain ⟨l,E,U,sub,rich₂,ct,sp,bd,fd,ab,hit,high,us,target⟩ := foc.readout ρ
    (fun _ h => rows _ (sel.sub h)) (fun _ h => targets _ (mem_inter.mp h).2)
  let f := l.physical g.m (R%g.m:ℕ)
  obtain ⟨_,db,fb⟩ := aperture hl dp.le pp rich₂ ct sp bd ab modu
  have den : (f.den:ℝ) ≤ l.beta.den := Nat.cast_le.mpr (Nat.le_of_dvd l.beta.den_pos fd)
  have zbig : 11≤z := ell.trans (le_mul_of_one_le_left (by linarith only [ell]) (Real.one_le_sqrt.mpr hl))
  have znn : 0≤z := by linarith only [zbig]
  have absorb : 11*exp (D*z) ≤ exp ((D+1)*z) := by
    rw [add_mul,one_mul,exp_add]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (by linarith only [zbig,add_one_le_exp z] : 11≤exp z) (exp_pos _).le)
  have ranges := (Group127.group_ranges F sel.group qt st).1
  obtain ⟨q,_,eq⟩ := mem_image.mp (mem_product.mp (Group127.group_box F sel.group)).1
  refine ⟨f,g.Q,E,U,?_,?_,sub.trans sel.sub,?_,fun p hp => (hit p hp).2,⟨q.log2,eq.symm⟩,ranges.1,ranges.2,
    us.trans qeq.subset,high,?_⟩
  · exact (den.trans db.le).trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤11) (exp_pos _).le).trans absorb)
  · have h := mul_le_mul_of_nonneg_left absorb np.le
    change |(f:ℝ)|≤11*(N:ℝ)*exp (D*z) at fb
    change |(f:ℝ)|≤(N:ℝ)*exp ((D+1)*z); linarith only [fb,h]
  · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [znn] : -(D+1)*z ≤ -D*z)) pp'.le).trans ct
  · intro q hq; obtain ⟨pr,ql,qu,matchQ⟩ := target q hq
    exact ⟨pr,installed q (qeq ▸ us hq),ql,qu,matchQ⟩

/-- First run starting at a prescribed positive mass of official owners. Unlike
`restricted_focus`, no previous dyad, count or sharpness certificate is an
input. It returns the large original cohort as well as the line support. -/
theorem dense_focus {v w η ε : ℝ} (hv : (1:ℝ)/3 < v) (hvw : v < w) (hw : w < 1/2)
    (hη : 0<η) (hε : 0<ε) :
    ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∃ M₀ > (0:ℝ), ∀ M ≥ M₀, ∃ C > (0:ℝ), ∀ᶠ x : ℕ in atTop,
      let N := ((x^2:ℕ):ℝ); let L := log N
      ∀ (n : ℕ) (a : ℤ), Full x n a → ∀ (S Q : Finset ℕ),
        S ⊆ band N v w → η ≤ recip S → Q ⊆ fullBank L M (2*M) → ε ≤ recip Q →
        ∃ (P : ℕ) (O : Finset ℕ) (f : ℚ) (Y : ℕ) (E U : Finset ℕ),
          (∃ j : ℕ, P=2^j) ∧ N^v ≤ (P:ℝ) ∧ 2*(P:ℝ) ≤ N^w ∧ O ⊆ S ∧ d*P/L ≤ O.card ∧
          (∀ p ∈ O, P≤p ∧ p<2*P ∧ SharpRow x n a K p) ∧
          (f.den:ℝ) ≤ exp (C*scaleLoss L) ∧ |(f:ℝ)| ≤ N*exp (C*scaleLoss L) ∧
          E ⊆ O ∧ (P:ℝ)*exp (-C*scaleLoss L) ≤ E.card ∧ (∀ p ∈ E, Matches f p (-(a:ZMod p))) ∧
          (∃ j : ℕ, Y=2^j) ∧ L^M ≤ (Y:ℝ) ∧ 2*(Y:ℝ) ≤ L^(2*M) ∧ U ⊆ Q ∧ sqrt Y < (U.card:ℝ) ∧
          ∀ q ∈ U, q.Prime ∧ q ∈ n.primeFactors ∧ Y≤q ∧ q<2*Y ∧ Matches f q (-(a:ZMod q)) := by
  obtain ⟨K,kp,d,dp,owners⟩ := dense_owners hv hvw hw hη
  obtain ⟨M₀,mp,rerun⟩ := restricted_focus kp.le hε
  refine ⟨K,kp,d,dp,M₀,mp,?_⟩; intro M hm
  obtain ⟨C,cp,focus⟩ := rerun M hm hv hvw.le hw (by norm_num : (0:ℝ)≤1)
  refine ⟨C,cp,?_⟩
  filter_upwards [owners,focus,(tendsto_log_atTop.comp square_tendsto).eventually (dense_to_sparse dp)] with x choose run launch
  dsimp only; intro n a full S Q sub smask qt qm
  obtain ⟨P,O,dy,lo,hi,os,ct,sharp⟩ := choose n a full S sub smask
  obtain ⟨f,Y,E,U,line⟩ := run n a full P O Q lo (by linarith only [hi,Nat.cast_nonneg (α:=ℝ) P])
    (by simpa only [Function.comp_apply,neg_one_mul] using launch P O ct) sharp qt qm
  exact ⟨P,O,f,Y,E,U,dy,lo,hi,os,ct,sharp,line⟩

end
end Erdos970.Research.Owners128
