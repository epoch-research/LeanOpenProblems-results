import Submission.Proof.VerticalCutOuter
import Submission.Proof.VerticalCutSweep

/-! Add the three finite budgets, including BOTH kinds of discarded marks.
Only the last tape receives the explicitly conditional price. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack
open scoped Classical

def price (D K : ℕ) := 10+offPrice D+4*basePrice D+2*K

/-- Quantitative finite stage at a padded size `n=t*(l*s)^2`. The only
additive term outside the displayed density is LINEAR in `n`, with scale
and catalog fixed. All three rejection/visit coefficients precede `t`. -/
theorem padded {T : Table} {D t l s A K H B : ℕ} {η : ℝ} (C : Chart T D) (reg : C.regular)
    (tp : 0<t) (lp : 0<l) (sp : 0<s) (hp : 0<H) (size : T.pins.card≤t*(l*s)^2)
    (openCap : l^4≤B) (sweepCap : A≤B) (large : ready B H t)
    (sweep : ∀ F : BaseData C t, F.q.totalDegree≤16*(l*s) → F.Costs (l*s) → Nonempty (Swept F (t*(l*s)^2) ((l*s)^2) A K η)) :
    let n : ℝ := (t:ℝ)*(l*s)^2
    (T.sites.card:ℝ) ≤ (η + price D K/(l:ℝ) + price D K/(t:ℝ) + price D K/(H:ℝ))*n^2 +
      fee B H t * price D K*n := by
  let R := l*s; let r := R^2; let n := t*r; let P := price D K
  obtain ⟨q,m,nq,qd,op,loss⟩ := outer_profile C reg tp lp sp size
  obtain ⟨F,fe,mass⟩ := prepare C q nq tp; change F.q=q at fe
  have gd : F.q.totalDegree≤16*R := fe ▸ qd
  have costs := F.costs (Nat.mul_pos lp sp) tp size gd
  obtain ⟨Z⟩ := sweep F gd costs
  have sw := pay_bins Z.bins tp Z.cap (fun j ↦ (card_le_card (Z.catalog j)).trans (F.catalog_width j)) Z.visits costs.lists
  have swb := sw B sweepCap H hp large
  have out := op B openCap H hp large
  have b : 1≤B := (Nat.pow_pos (n := 4) lp).trans_le openCap
  have rel := sum_le_sum (s := univ) (fun i _ ↦ F.price_open tp i B b H hp large)
  have factor (i) : (t:ℝ)/H * ((2*T.pins.card*F.V i:ℕ):ℝ) = ((t:ℝ)/H*(2*T.pins.card))*(F.V i:ℝ) := by push_cast; ring
  simp only [factor,sum_add_distrib,←mul_sum,←Nat.cast_sum] at rel
  have re := sum_le_sum (s := univ) fun i _ ↦ F.cover i
  simp only [sum_add_distrib] at re
  have cover : T.sites.card ≤ (outerSites C q).card + ((∑ i,(F.O i).card)+(∑ i,(F.req i).card)+T.pins.card*(basePrice D*r)) := by
    have h := costs.losses; rw [sum_add_distrib] at h
    change _ ≤ T.pins.card*(basePrice D*r) at h
    omega
  have cov := (Nat.cast_le (α := ℝ)).mpr cover; push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at cov
  change l*(outerSites C q).card ≤ l*m+offPrice D*n^2 at loss
  have lo : ((outerSites C q).card:ℝ) ≤ m+offPrice D/(l:ℝ)*(n:ℝ)^2 := by
    have a := (Nat.cast_le (α := ℝ)).mpr loss; push_cast at a
    field_simp [show (l:ℝ)≠0 by positivity]; linarith only [a]
  have hv : ((∑ i,F.V i):ℝ)≤basePrice D*(r:ℝ) := by exact_mod_cast costs.words
  have hw : ((∑ i,F.W i):ℝ)≤basePrice D*(r:ℝ) := by exact_mod_cast F.window_card ▸ costs.lists
  have np : T.pins.card≤n := size
  have reV := mul_le_mul_of_nonneg_left hv (show 0≤(t:ℝ)/H*(2*T.pins.card) by positivity)
  have reW := mul_le_mul_of_nonneg_left hw (show 0≤fee B H t by dsimp [fee]; positivity)
  have rest := Z.mass
  change (∑ i,((F.req i).card:ℝ))≤(∑ i,((Z.bins.part i).card:ℝ))+η*(n:ℝ)^2+K*(n:ℝ)*r at rest
  change ((∑ i,(Z.bins.part i).card : ℕ):ℝ)≤(t:ℝ)/H*((K*n*r:ℕ):ℝ)+fee B H t*((basePrice D*r:ℕ):ℝ) at swb
  change (m:ℝ)≤(t:ℝ)/H*((offPrice D*n*r:ℕ):ℝ)+fee B H t*((5*r:ℕ):ℝ) at out
  push_cast only [Nat.cast_sum] at rel; push_cast at swb out
  have replace₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr np : (T.pins.card:ℝ)≤n) (show 0≤basePrice D*(r:ℝ) by positivity)
  have replace₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr np : (T.pins.card:ℝ)≤n) (show 0≤(t:ℝ)/H*2*(basePrice D*r) by positivity)
  have combined : (T.sites.card:ℝ)≤η*(n:ℝ)^2+offPrice D/(l:ℝ)*(n:ℝ)^2+(basePrice D+K:ℝ)*n*r +
      (t:ℝ)/H*(offPrice D+2*basePrice D+K)*(n:ℝ)*r + fee B H t*(5+2*basePrice D)*(r:ℝ) := by
    nlinarith only [cov,lo,out,rel,reW,reV,rest,swb,replace₁,replace₂]
  have nt : (n:ℝ) = (t:ℝ)*r := by exact_mod_cast (rfl : n=t*r)
  have rn : (r:ℝ)≤n := by exact_mod_cast Nat.le_mul_of_pos_left r tp
  have Pl : offPrice D ≤ P := by dsimp [P,price]; omega
  have Pt : basePrice D+K≤P := by dsimp [P,price]; omega
  have Ph : offPrice D+2*basePrice D+K≤P := by dsimp [P,price]; omega
  have Pw : 5+2*basePrice D≤P := by dsimp [P,price]; omega
  have fin : (T.sites.card:ℝ) ≤ (η+P/(l:ℝ)+P/(t:ℝ)+P/(H:ℝ))*(n:ℝ)^2+fee B H t*P*n := by
    apply combined.trans
    have tpos : (0:ℝ)<t := by exact_mod_cast tp
    have hpos : (0:ℝ)<H := by exact_mod_cast hp
    have lpos : (0:ℝ)<l := by exact_mod_cast lp
    calc
      _ = η*(n:ℝ)^2+(offPrice D:ℝ)/l*(n:ℝ)^2+((basePrice D+K:ℕ):ℝ)/t*(n:ℝ)^2+((offPrice D+2*basePrice D+K:ℕ):ℝ)/H*(n:ℝ)^2 + fee B H t*((5+2*basePrice D:ℕ):ℝ)*r := by push_cast; rw [nt]; field_simp
      _ ≤ η*(n:ℝ)^2+(P:ℝ)/l*(n:ℝ)^2+(P:ℝ)/t*(n:ℝ)^2+(P:ℝ)/H*(n:ℝ)^2 + fee B H t*P*n := by
        gcongr <;> first | exact_mod_cast Pl | exact_mod_cast Pt | exact_mod_cast Ph | exact_mod_cast Pw | exact rn | dsimp [fee]; positivity
      _ = _ := by ring
  simpa only [P,n,r,R,Nat.cast_mul,Nat.cast_pow] using fin

end
end Research104.VerticalCut
