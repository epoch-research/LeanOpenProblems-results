import Submission.Erdos713.ScaleStats
import Submission.Erdos713.LinkProfile
import Submission.Erdos713.TwinClasses

/-! Integer-scale cluster extraction, with an explicit reciprocal precision parameter. -/
open Finset SimpleGraph
open scoped BigOperators symmDiff
namespace Lac713.Stability
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}

theorem failMass_eq (P : Profile G L) (t s : ℕ) :
    failMass P t s = ((∑ y, TwinBalls.failures G P.tube t s y : ℕ):ℝ) := by
  classical
  simp only [failMass, TwinBalls.failures, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    TwinBalls.fails, decide_eq_true_eq, fail]
  apply Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

/-- Close-to-extremal volume and link matching bounds give regular blocks. The block index
is a subtype of the original vertex set; disjointness and almost covering are both explicit. -/
theorem clusters_of_links (G : SimpleGraph V) [DecidableRel G.Adj] {M q u t b L : ℕ}
    (e : ℝ) (heq : e=(M:ℝ)⁻¹) (hM : 100≤M) (hq : M≤q) (hu : 0<u)
    (ht : t=M^20*u) (hn : Fintype.card V=t*q^2)
    (hL : 2*(b+1)+2≤L) (hq' : 2*L≤t*q)
    (hbook : ∀ x y, G.Adj x y → ¬∃ B : LinkBook G x y (b+1), B.Strict)
    (hbudget : (b:ℝ)+2≤2*(1+e^200)*t)
    (htail : (b:ℝ)/L ≤ e^200/2)
    (hlight : 1+2*(b:ℝ)+(2*b+2*b*L)*L ≤ e^200/2*Real.sqrt ((t:ℝ)*q))
    (hden : (1-e^200/2)*Fintype.card V*((t:ℝ)*q) ≤ degSum G) :
    ∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H≤G ∧
      (∀ y, (H.degree y:ℝ) ≤ (1+e^12)*((t:ℝ)*q)) ∧
      (1-e^12)*Fintype.card V*((t:ℝ)*q) ≤ degSum H ∧ pairDev H t ≤ e*(Fintype.card V:ℝ)^2*t ∧
      ∃ I : Finset V, ∃ B : I→Finset V,
        (Pairwise fun i j => Disjoint (B i) (B j)) ∧
        (1-4*e)*(Fintype.card V:ℝ) ≤ ((univ.biUnion B).card:ℝ) ∧
        (∀ i, (1-16*e)*(t:ℝ) ≤ (B i).card) ∧ (∀ i, ((B i).card:ℝ) ≤ (1+64*e)*t) ∧
        ∀ i, ∀ x ∈ B i, ∀ z ∈ B i,
          (((H.neighborFinset x) ∆ (H.neighborFinset z)).card:ℝ) ≤ 16*e^2*((t:ℝ)*q) := by
  classical
  let D := t*q
  let v := u*q
  let n : ℝ := Fintype.card V
  have hn0 : 0≤n := by dsimp [n]; positivity
  have hmp : 0<M := by omega
  have hqp : 0<q := by omega
  have htp : 0<t := by rw [ht]; positivity
  have hD : D=M^20*v := by dsimp [D,v]; rw [ht]; ring
  have hDp : 0<D := by dsimp [D]; positivity
  have hD1 : 1≤(D:ℝ) := by exact_mod_cast hDp
  have hDreal : (D:ℝ)=(t:ℝ)*q := by simp [D]
  have hsc : (D:ℝ)^2=Fintype.card V*(t:ℝ) := by simp only [hn, hDreal, Nat.cast_mul, Nat.cast_pow]; ring
  have hMR : (100:ℝ) ≤ M := by exact_mod_cast hM
  have hMRp : 0<(M:ℝ) := by exact_mod_cast hmp
  have he : 0<e := by rw [heq]; positivity
  have he' : e≤1/100 := by rw [heq, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hMR
  have hes : 0≤e^200 := by positivity
  have he1 : e^200≤1 := pow_le_one₀ he.le (by linarith)
  have hrec (k j : ℕ) {z : ℕ} (hkj : k+j=20) {a : ℕ} (haz : z=M^20*a) :
      e^k*(z:ℝ)=((M^j*a:ℕ):ℝ) := by
    rw [heq,haz,← hkj]
    push_cast
    rw [pow_add, inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hMRp.ne')]
    ring
  obtain ⟨J,instJ,P,hJG,hdel,hbad,hb⟩ := exists_linkProfile G hL hbook
  have hb' (y x : V) (h : J.Adj y x) : (P.tube y x).card+((P.tube x y).card:ℝ) ≤ 2*((1+e^200)*t) :=
    (hb y x h).trans (by linarith only [hbudget])
  have hJ0 : 0≤degSum J := by unfold degSum; positivity
  have hG0 : 0≤degSum G := by unfold degSum; positivity
  have hbad' : badMass J P.clean ≤ e^200/2*Real.sqrt (D:ℝ)*degSum J := hbad.trans <| by
    rw [hDreal]; linarith only [mul_le_mul_of_nonneg_left hlight hJ0]
  have hden' : (1-e^200)*Fintype.card V*(D:ℝ) ≤ degSum J := by
    change (1-e^200/2)*n*((t:ℝ)*q) ≤ degSum G at hden
    change (1-e^200)*n*(D:ℝ) ≤ degSum J
    rw [← hDreal] at hden
    have hhalf : 0≤1-e^200/2 := by linarith
    have hh := mul_le_mul_of_nonneg_left hden hhalf
    linarith only [hh, hdel, mul_le_mul_of_nonneg_right htail hG0,
      (show 0≤e^400*n*(D:ℝ) by positivity)]
  obtain ⟨H,instH,P',hHJ,hcap,hvol,hfail,hpair⟩ := profile_stats P (t := t) (s := M^12*u) (D:ℝ) e
    hD1 he he' (by positivity) (hrec 8 12 (by decide) ht).symm hsc hb' hbad' hden'
  have hhalf := hrec 12 8 (by decide) hD
  have hnear := hrec 2 18 (by decide) hD
  have hcapN (x : V) : H.degree x ≤ D+M^8*v := by
    exact_mod_cast (show (H.degree x:ℝ) ≤ (D:ℝ)+(M^8*v:ℕ) by linarith only [hcap x,hhalf])
  have hvolN : Fintype.card V*D ≤ (∑ y, H.degree y)+Fintype.card V*(M^8*v) := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_add, Nat.cast_mul (Fintype.card V), Nat.cast_sum, ← hhalf]
    unfold degSum at hvol; linarith only [hvol]
  have hfailN : (∑ y, TwinBalls.failures H P'.tube t (M^12*u) y) ≤ Fintype.card V*D*(M^8*v) := by
    rw [← Nat.cast_le (α := ℝ), ← failMass_eq, Nat.cast_mul, Nat.cast_mul, ← hhalf]
    linarith only [hfail]
  obtain ⟨I,A,hcover,hdis,hA⟩ := TwinClasses.scaled_classes H P'.tube hM hu (show 0<v by dsimp [v]; positivity)
    ht hD hcapN hvolN hfailN hq' fun y x _ z hv h => P'.high _ _ _ hv h
  let B (i : I) := A i
  have hB : univ.biUnion B = I.biUnion A := by ext x; simp [B]
  have heM : e*(M:ℝ)=1 := by rw [heq,inv_mul_cancel₀ hMRp.ne']
  refine ⟨H,instH,hHJ.trans hJG,?_,?_,hpair,I,B,fun i j h => hdis _ i.prop _ j.prop
    (Subtype.coe_injective.ne h), ?_, ?_, ?_, ?_⟩
  · intro y; rw [← hDreal]; exact hcap y
  · rw [← hDreal]; exact hvol
  · rw [hB]
    have hcc : (I.biUnion A).card ≤ Fintype.card V := card_le_univ _
    have hcc' : (M:ℝ)*((Fintype.card V:ℝ)-((I.biUnion A).card:ℝ)) ≤ 4*Fintype.card V := by
      simpa only [Nat.cast_mul,Nat.cast_sub hcc,Nat.cast_ofNat] using
        (show ((M*(Fintype.card V-(I.biUnion A).card):ℕ):ℝ) ≤ ((4*Fintype.card V:ℕ):ℝ) by exact_mod_cast hcover)
    have hh := mul_le_mul_of_nonneg_left hcc' he.le
    nlinarith only [hh, congrArg (fun r:ℝ => r*Fintype.card V) heM,
      congrArg (fun r:ℝ => r*(I.biUnion A).card) heM]
  · intro i
    have hh := (hA i i.prop).1
    have hcast : ((M:ℝ)-16)*t ≤ (M:ℝ)*(B i).card := by
      have h' : (((M-16)*t:ℕ):ℝ) ≤ ((M*(B i).card:ℕ):ℝ) := by exact_mod_cast hh
      simpa only [Nat.cast_mul, Nat.cast_sub (by omega : 16≤M), Nat.cast_ofNat] using h'
    linarith only [mul_le_mul_of_nonneg_left hcast he.le, congrArg (fun r:ℝ => r*(B i).card) heM,
      congrArg (fun r:ℝ => r*t) heM]
  · intro i
    have hh : (M:ℝ)*(B i).card ≤ ((M:ℝ)+64)*t := by exact_mod_cast (hA i i.prop).2.1
    linarith only [mul_le_mul_of_nonneg_left hh he.le, congrArg (fun r:ℝ => r*(B i).card) heM,
      congrArg (fun r:ℝ => r*t) heM]
  · intro i x hx z hz
    have hh : (TwinBalls.dist H x z:ℝ) ≤ 16*((M^18*v:ℕ):ℝ) := by exact_mod_cast (hA i i.prop).2.2 _ hx _ hz
    have hd : ((H.neighborFinset x) ∆ (H.neighborFinset z)).card = TwinBalls.dist H x z :=
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff
    rw [hd, ← hDreal]; linarith only [hh,hnear]

end Lac713.Stability
