import Submission.Proof.CoreTerminal

/-! Width and retained-partner reservoirs of the ACTUAL masked packing.
There is no channel refilling or current product assumption. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def currentRoots {G : SimpleGraph V} (v : SquareWeight G) (p : Sym2 V) : Finset V :=
  univ.filter (fun u => 0 < v.q p u)

def currentAtom {G : SimpleGraph V} (t : Sym2 V → ℝ) (v : SquareWeight G) (p : Sym2 V) (u : V) : ℝ :=
  if 0 < v.q p u then atom G t p u else 0

def currentWidth {G : SimpleGraph V} (t : Sym2 V → ℝ) (v : SquareWeight G) (p : Sym2 V) : ℝ :=
  ∑ u, currentAtom t v p u

def retainedPartners {G : SimpleGraph V} (v : SquareWeight G) (p : Sym2 V) (u : V) : Finset V :=
  univ.filter (fun z => 0 < v.matrix p s(u,z))

def partnerWeight {G : SimpleGraph V} (t : Sym2 V → ℝ) (v : SquareWeight G) (p : Sym2 V) (u : V) : ℝ :=
  ∑ z ∈ retainedPartners v p u, atom G t p z

theorem mask_matrix {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (p r : Sym2 V) :
    (w.restrict A).matrix p r = if s(p,r) ∈ A then w.matrix p r else 0 := by
  simp only [SquareWeight.matrix, SquareWeight.restrict]
  split_ifs <;> rfl

theorem matrix_mask_le {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (p r : Sym2 V) :
    (w.restrict A).matrix p r ≤ w.matrix p r := by
  rw [mask_matrix]
  split_ifs <;> first | exact le_rfl | exact w.matrix_nonneg p r

namespace CompleteProduct
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ} {b : ℝ}
    (P : CompleteProduct G B b t w)
include P

theorem matrix_upper {p : Sym2 V} (hp : ¬p.IsDiag) (hB : p ∉ B.edgeFinset) (u z : V) :
    w.matrix p s(u,z) ≤ b * atom G t p u * atom G t p z := by
  induction p using Sym2.inductionOn with
  | _ a c =>
    have hac : a ≠ c := by simpa only [Sym2.mk_isDiag_iff] using hp
    have hB' : ¬B.Adj a c := by simpa using hB
    rw [P.matrix_product a c u z hac hB']
    by_cases hh : z ∉ holes B u
    · rw [if_pos hh]
    · rw [if_neg hh]
      exact mul_nonneg (mul_nonneg P.b_pos.le (P.atom_nonneg _ _)) (P.atom_nonneg _ _)

theorem currentAtom_nonneg (v : SquareWeight G) (p : Sym2 V) (u : V) : 0 ≤ currentAtom t v p u := by
  unfold currentAtom
  split_ifs <;> first | exact P.atom_nonneg p u | exact le_rfl

theorem currentWidth_nonneg (v : SquareWeight G) (p : Sym2 V) : 0 ≤ currentWidth t v p :=
  sum_nonneg (fun u _ => P.currentAtom_nonneg v p u)

theorem currentWidth_le_old (v : SquareWeight G) (p : Sym2 V) : currentWidth t v p ≤ width G t p := by
  apply sum_le_sum
  intro u _
  unfold currentAtom
  split_ifs <;> first | exact le_rfl | exact P.atom_nonneg p u

theorem currentWidth_le_card (v : SquareWeight G) (p : Sym2 V) :
    currentWidth t v p ≤ (currentRoots v p).card := by
  have he : currentWidth t v p = ∑ u ∈ currentRoots v p, atom G t p u := by
    simp only [currentWidth,currentAtom,currentRoots,sum_filter]
  rw [he]
  calc
    _ ≤ ∑ _u ∈ currentRoots v p, (1:ℝ) := sum_le_sum (fun u _ => P.atom_le_one p u)
    _ = _ := by simp

theorem masked_twoDemand_upper (A : Finset (SquareKey V)) {p : Sym2 V}
    (hp : ¬p.IsDiag) (hB : p ∉ B.edgeFinset) :
    2 * (w.restrict A).demand p ≤ b * (currentWidth t (w.restrict A) p)^2 := by
  let v := w.restrict A
  let c := currentAtom t v p
  have hpoint (u z : V) : v.matrix p s(u,z) ≤ b*c u*c z := by
    by_cases hm : 0 < v.matrix p s(u,z)
    · have hu := Actual.matrix_pos_q_left v hm
      have hz := Actual.matrix_pos_q_right v hm
      simp only [c,currentAtom,if_pos hu,if_pos hz]
      exact (matrix_mask_le w A p s(u,z)).trans (P.matrix_upper hp hB u z)
    · have hzero : v.matrix p s(u,z) = 0 := le_antisymm (le_of_not_gt hm) (v.matrix_nonneg _ _)
      rw [hzero]
      exact mul_nonneg (mul_nonneg P.b_pos.le (P.currentAtom_nonneg v p u)) (P.currentAtom_nonneg v p z)
  calc
    _ = ∑ u, ∑ z, v.matrix p s(u,z) := (v.total_q p).symm
    _ ≤ ∑ u, ∑ z, b*c u*c z := sum_le_sum (fun u _ => sum_le_sum (fun z _ => hpoint u z))
    _ = ∑ u, (b*c u)*(∑ z,c z) := sum_congr rfl (fun u _ => (mul_sum _ _ _).symm)
    _ = (∑ u,b*c u)*(∑ z,c z) := (sum_mul ..).symm
    _ = _ := by rw [← mul_sum]; change b * (∑ u,c u) * (∑ z,c z) = b*(∑ u,c u)^2; ring

theorem masked_matrix_product {A : Finset (SquareKey V)} {p : Sym2 V}
    (hp : ¬p.IsDiag) (hB : p ∉ B.edgeFinset) {u z : V}
    (hm : 0 < (w.restrict A).matrix p s(u,z)) :
    (w.restrict A).matrix p s(u,z) = b*atom G t p u*atom G t p z := by
  have hA := (mask_matrix_pos w A hm).1
  rw [mask_matrix,if_pos hA]
  have hold : 0 < w.matrix p s(u,z) := hm.trans_le (matrix_mask_le w A p s(u,z))
  induction p using Sym2.inductionOn with
  | _ a c =>
    have hac : a ≠ c := by simpa only [Sym2.mk_isDiag_iff] using hp
    have hB' : ¬B.Adj a c := by simpa using hB
    rw [P.matrix_product a c u z hac hB'] at hold ⊢
    by_cases hh : z ∉ holes B u
    · rw [if_pos hh]
    · rw [if_neg hh] at hold
      exact (lt_irrefl (0:ℝ) hold).elim

/-- EXACT retained-partner identity, not a product formula for the current channel. -/
theorem retained_partner_identity (A : Finset (SquareKey V)) {p : Sym2 V}
    (hp : ¬p.IsDiag) (hB : p ∉ B.edgeFinset) (u : V) :
    (w.restrict A).q p u = b*atom G t p u * partnerWeight t (w.restrict A) p u := by
  unfold partnerWeight retainedPartners
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro z _
  by_cases hm : 0 < (w.restrict A).matrix p s(u,z)
  · rw [if_pos hm]
    exact P.masked_matrix_product hp hB hm
  · rw [if_neg hm,mul_zero]
    exact le_antisymm (le_of_not_gt hm) ((w.restrict A).matrix_nonneg _ _)
end CompleteProduct

namespace NumericalTerminal
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R H : ℝ} {a0 : Sym2 V → ℝ} {A : Finset (SquareKey V)}
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R)
    (hA : A ⊆ midMask G B t R H) (term : NumericalTerminal w alpha A)
include I hR hA term

/-- Square-root-alpha width from the masked channel, plus the strict Z/9 floor. -/
theorem current_width_floor {p : Sym2 V} (hp : 0 < (w.restrict A).demand p) :
    Real.sqrt (alpha*delta R) * width G t p < currentWidth t (w.restrict A) p ∧
    width G t p / 9 < currentWidth t (w.restrict A) p ∧
    currentWidth t (w.restrict A) p ≤ (currentRoots (w.restrict A) p).card := by
  have hm := positive_demand_mid w t R H hA hp
  have hl := I.relative_demand hR hm
  have hu := I.product.masked_twoDemand_upper A hm.1 hm.2.1
  have ht := term.pair_floor hp
  have hmul := mul_le_mul_of_nonneg_left hl alpha_pos.le
  have hb := I.product.b_pos
  have hz : 0 < width G t p := lt_trans (by linarith) hm.2.2.1
  have hcur := I.product.currentWidth_nonneg (w.restrict A) p
  have hsquare : alpha*delta R*(width G t p)^2 < (currentWidth t (w.restrict A) p)^2 := by
    refine lt_of_mul_lt_mul_left ?_ hb.le
    nlinarith only [hmul,hu,ht]
  have hnonneg : 0 ≤ alpha*delta R := mul_nonneg alpha_pos.le (delta_pos hR).le
  have hsq := Real.sq_sqrt hnonneg
  have hrad : 0 ≤ Real.sqrt (alpha*delta R) := Real.sqrt_nonneg _
  have hfloor : Real.sqrt (alpha*delta R)*width G t p < currentWidth t (w.restrict A) p := by
    have he : (Real.sqrt (alpha*delta R)*width G t p)^2 = alpha*delta R*(width G t p)^2 := by
      rw [mul_pow,hsq]
    have h0 := mul_nonneg hrad hz.le
    nlinarith only [hsquare,he,h0,hcur]
  have hnine : (1/9:ℝ) < Real.sqrt (alpha*delta R) := by
    have hdelta := delta_lower hR
    norm_num only [alpha] at hsq ⊢
    have hrad' : 0 ≤ Real.sqrt ((1/64:ℝ)*delta R) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨hfloor,?_,I.product.currentWidth_le_card _ _⟩
  have h := mul_lt_mul_of_pos_right hnine hz
  linarith

/-- Every positive triple has genuinely retained partner root weight > Z/67. -/
theorem retained_partner_floor {p : Sym2 V} {u : V} (hp : 0 < (w.restrict A).q p u) :
    width G t p / 67 < partnerWeight t (w.restrict A) p u := by
  have hm := positive_q_mid w t R H hA hp
  have hw := Actual.positive_q_actual _ hp
  have hpos := I.product.atom_pos hw
  have ht := term.triple_floor hp
  have hret := I.product.retained_partner_identity A hm.1 hm.2.1 u
  induction p using Sym2.inductionOn with
  | _ a c =>
    have hac : a ≠ c := by simpa only [Sym2.mk_isDiag_iff] using hm.1
    have hB : ¬B.Adj a c := by simpa using hm.2.1
    have hau := ((isWedge_mk G a c u).mp hw).2.1
    have hh := I.product.local_hole_le_ten I.local_nine a c u hau
    rw [I.product.root_formula a c u hac hB,hret] at ht
    have hba : 0 < (k/sqrtOrder V)*atom G t s(a,c) u := mul_pos I.product.b_pos hpos
    have hx : alpha*(width G t s(a,c)-holeMass G B t s(a,c) u) <
        partnerWeight t (w.restrict A) s(a,c) u := by
      refine lt_of_mul_lt_mul_left ?_ hba.le
      calc
        _ = alpha*((k/sqrtOrder V)*atom G t s(a,c) u *
          (width G t s(a,c)-holeMass G B t s(a,c) u)) := by ring
        _ < _ := ht
    have hZ : 320 < width G t s(a,c) := hR.trans_lt hm.2.2.1
    norm_num only [alpha] at hx
    linarith
end NumericalTerminal

end
end SquareCore
