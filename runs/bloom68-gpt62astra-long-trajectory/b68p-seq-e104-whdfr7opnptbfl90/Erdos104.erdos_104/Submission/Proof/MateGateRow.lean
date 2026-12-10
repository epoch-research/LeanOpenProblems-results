import Submission.Proof.PacketBlockVelocity
import Submission.Proof.PacketChoices

/-! The two continuum fibers for the arbitrary sibling-mate test. Only the
position of a chord center is quantified; the unused lifted coordinates of
`present` are dummy variables. All cutoffs are exact equalities/disequalities. -/
namespace MateGate
noncomputable section
open Finset Audit104.PairRoots Audit104.VelocityReflect Audit104.VelocityReflect.Format
open scoped Classical

def Sibling (a b h : ℂ) := a+b-h

def RowRel (c u a b : ℂ) := (a ≠ c ∧ b ≠ c ∧ a ≠ u ∧ b ≠ u) ∧
  ∃ h, ‖c-h‖=1 ∧ ‖a-h‖=1 ∧ ‖b-h‖=1 ∧ ‖u-Sibling a b h‖=1

theorem row_swap {c u a b : ℂ} (h : RowRel c u a b) : RowRel c u b a := by
  obtain ⟨⟨a1,b1,a2,b2⟩,s,hc,ha,hb,hh⟩ := h
  exact ⟨⟨b1,a1,b2,a2⟩,s,hc,hb,ha,by simpa only [Sibling,add_comm b a] using hh⟩

/-- At fixed `a`, both the actual center and its sibling are picked from
intersections of TWO DISTINCT unit circles. `b` is then forced. -/
theorem row_cover (c u a : ℂ) : Cover 4 (RowRel c u a) := by
  let H := choices a c; let G := choices a u
  refine ⟨(H ×ˢ G).image (fun t => t.1+t.2-a),card_image_le.trans ?_,?_⟩
  · exact (card_product ..).le.trans (Nat.mul_le_mul (card_choices_le ..) (card_choices_le ..))
  rintro b ⟨⟨hac,_,hau,_⟩,h,hc,ha,hb,hu⟩
  have hg : ‖a-Sibling a b h‖=1 := by rw [show a-Sibling a b h = -(b-h) by unfold Sibling; ring,norm_neg,hb]
  exact mem_image.mpr ⟨(h,Sibling a b h),mem_product.mpr ⟨mem_choices_of_unit hac ha hc,
    mem_choices_of_unit hau hg hu⟩,by dsimp [Sibling]; ring⟩

theorem row_both (c u : ℂ) : Both 4 (RowRel c u) :=
  ⟨fun a => (row_cover c u a).finite_card,fun b => ((row_cover c u b).mono fun _ => row_swap).finite_card⟩

private theorem unitTest {x y : Row → ℂ} (a : CDeg 1 x) (b : CDeg 1 y) : Presents 1 2 (fun r => ‖x r-y r‖=1) := by
  let h := a.sub b
  apply (Presents.real_eq (h.mul h.conj').re (.const 1 2)).congr
  intro r; simp only [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  constructor
  · intro he; nlinarith only [he,norm_nonneg (x r-y r)]
  · intro he; rw [he]; norm_num

/-- Twelve degree-at-most-two zero-test occurrences, on lifted Cartesian
coordinates. Coefficients may depend arbitrarily on this row's `c,u`. -/
theorem row_format (c u : ℂ) : ∃ f : Formula, f.atoms ≤ 12 ∧ f.deg ≤ 2 ∧ ∀ a b,
    RowRel c u a b ↔ ∃ h x y z : ℂ, f.Holds ![a,b,h,x,y,z] := by
  let ne (i : Fin 6) (v : ℂ) := (Presents.complex_eq ((CDeg.var i).weaken (by decide : 1≤2)) (.const v 2)).neg
  have n := (ne 0 c).both ((ne 1 c).both ((ne 0 u).both (ne 1 u)))
  have t := (unitTest (.const c 1) (.var 2)).both ((unitTest (.var 0) (.var 2)).both
    ((unitTest (.var 1) (.var 2)).both (unitTest (.const u 1) (((CDeg.var 0).add (.var 1)).sub (.var 2)))))
  obtain ⟨f,hn,hd,he⟩ := n.both t
  refine ⟨f,hn,hd,?_⟩
  intro a b; constructor
  · rintro ⟨h,s,ht⟩; exact ⟨s,0,0,0,(he _).mpr ⟨h,ht⟩⟩
  · rintro ⟨s,x,y,z,hr⟩; obtain ⟨h,ht⟩ := (he _).mp hr; exact ⟨h,s,ht⟩
end
end MateGate
