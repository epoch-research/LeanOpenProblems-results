import Submission.Erdos213LacunaryCover
import Submission.Erdos213CircleCharacteristic
import Submission.Erdos213IncircleConverse

/-!
# General-position lacunary distance graphs

This module turns the two-circle covering lemma into a scale-independent
common-neighbour bound.  It does not require the other distances to be
integral: the bound eight is a purely real Euclidean statement.
-/
namespace Erdos213LacunaryGeometry
open EuclideanGeometry Erdos213ParityResearch Erdos213CharacteristicGap
  Erdos213NoKite Erdos213GaussianSplit Erdos213CircleCharacteristic
  Erdos213IncircleConverse Erdos213Seven Erdos213Lacunary Erdos213LacunaryCover
open scoped EuclideanGeometry

/-- Distinct members of a nontrilinear set satisfy every strict triangle
inequality. -/
lemma strict_triangle {S : Set ℝ²} (htri : NonTrilinear S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    dist a b < dist a c + dist c b := by
  apply dist_lt_dist_add_dist_iff.mpr
  intro hh
  apply htri ha hb hc hab hbc hac
  have he : ({a,c,b} : Set ℝ²) = {a,b,c} := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  rw [←he]
  exact hh.collinear

/-- Three points of the perpendicular bisector of a nonzero segment are
collinear. -/
lemma equidistant_triple_collinear {a b x y z : ℝ²} (hab : a ≠ b)
    (hx : dist a x = dist b x) (hy : dist a y = dist b y)
    (hz : dist a z = dist b z) : Collinear ℝ ({x,y,z} : Set ℝ²) := by
  have hx2 := congrArg (fun q : ℝ => q^2) hx
  have hy2 := congrArg (fun q : ℝ => q^2) hy
  have hz2 := congrArg (fun q : ℝ => q^2) hz
  simp only [plane_dist_sq] at hx2 hy2 hz2
  have h1 : (b 0-a 0)*(y 0-x 0)+(b 1-a 1)*(y 1-x 1)=0 := by
    nlinarith [hx2,hy2]
  have h2 : (b 0-a 0)*(z 0-x 0)+(b 1-a 1)*(z 1-x 1)=0 := by
    nlinarith [hx2,hz2]
  have h0 : (b 0-a 0)*realArea2 x y z = 0 := by
    simp only [realArea2]
    linear_combination (z 1-x 1)*h1 - (y 1-x 1)*h2
  have h1' : (b 1-a 1)*realArea2 x y z = 0 := by
    simp only [realArea2]
    linear_combination (y 0-x 0)*h2 - (z 0-x 0)*h1
  have hcoord : b 0-a 0 ≠ 0 ∨ b 1-a 1 ≠ 0 := by
    by_contra hn
    push_neg at hn
    have he : b = a := point_eq_of_coordinates b a (by linarith [hn.1]) (by linarith [hn.2])
    exact hab he.symm
  apply area_zero_collinear
  rcases hcoord with hcoord | hcoord
  · exact (mul_eq_zero.mp h0).resolve_left hcoord
  · exact (mul_eq_zero.mp h1').resolve_left hcoord

/-- At most two points of a nontrilinear set can be equidistant from two
specified distinct points. -/
lemma equal_leg_filter_card_le_two {S : Set ℝ²} (htri : NonTrilinear S)
    (F : Finset S) (a b : S) (hab : a ≠ b) :
    (F.filter (fun x => dist a.1 x.1 = dist b.1 x.1)).card ≤ 2 := by
  classical
  by_contra hn
  have hn' : 2 < (F.filter (fun x => dist a.1 x.1 = dist b.1 x.1)).card := by omega
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hn'
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hz' := (Finset.mem_filter.mp hz).2
  have hab' : (a : ℝ²) ≠ b := fun he => hab (Subtype.ext he)
  have hxy' : (x : ℝ²) ≠ y := fun he => hxy (Subtype.ext he)
  have hxz' : (x : ℝ²) ≠ z := fun he => hxz (Subtype.ext he)
  have hyz' : (y : ℝ²) ≠ z := fun he => hyz (Subtype.ext he)
  exact htri x.property y.property z.property hxy' hyz' hxz'
    (equidistant_triple_collinear hab' hx' hy' hz')

/-- At most three members of a no-four-concyclic set have any given
distance from a given center (which need not be in the set). -/
lemma fixed_radius_filter_card_le_three {S : Set ℝ²}
    (hcirc : ∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q)
    (F : Finset S) (o : ℝ²) (r : ℝ) :
    (F.filter (fun x => dist o x.1 = r)).card ≤ 3 := by
  classical
  by_contra hn
  have hn' : 3 < (F.filter (fun x => dist o x.1 = r)).card := by omega
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ :=
    Finset.three_lt_card_iff.mp hn'
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  have hd' := (Finset.mem_filter.mp hd).2
  have hab' : (a : ℝ²) ≠ b := fun he => hab (Subtype.ext he)
  have hac' : (a : ℝ²) ≠ c := fun he => hac (Subtype.ext he)
  have had' : (a : ℝ²) ≠ d := fun he => had (Subtype.ext he)
  have hbc' : (b : ℝ²) ≠ c := fun he => hbc (Subtype.ext he)
  have hbd' : (b : ℝ²) ≠ d := fun he => hbd (Subtype.ext he)
  have hcd' : (c : ℝ²) ≠ d := fun he => hcd (Subtype.ext he)
  let Q : Set ℝ² := {a.1,b.1,c.1,d.1}
  have hsub : Q ⊆ S := by
    intro x hx
    simp only [Q,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      first | exact a.property | exact b.property | exact c.property | exact d.property
  have hcard : Q.ncard = 4 :=
    Set.ncard_eq_four.mpr ⟨a.1,b.1,c.1,d.1,hab',hac',had',hbc',hbd',hcd',rfl⟩
  apply hcirc Q ⟨hsub,hcard⟩
  refine ⟨o,r,?_⟩
  intro x hx
  simp only [Q,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp_all only [dist_comm]

/-- In an integral set of non-unit characteristic, at most two other
members have the same distance from a member of the set. -/
lemma fixed_radius_card_le_two_of_noncharacteristic_one {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S) (hchar : ¬ CharacteristicOne S)
    (F : Finset S) (o : S) (hno : ∀ x ∈ F, o ≠ x) (r : ℝ) :
    (F.filter (fun x => dist o.1 x.1 = r)).card ≤ 2 := by
  classical
  by_contra hn
  have hn' : 2 < (F.filter (fun x => dist o.1 x.1 = r)).card := by omega
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hn'
  have haF := (Finset.mem_filter.mp ha).1
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  have hoa' : (o : ℝ²) ≠ a := fun he => hno a haF (Subtype.ext he)
  have hab' : (a : ℝ²) ≠ b := fun he => hab (Subtype.ext he)
  have hac' : (a : ℝ²) ≠ c := fun he => hac (Subtype.ext he)
  have hbc' : (b : ℝ²) ≠ c := fun he => hbc (Subtype.ext he)
  apply hchar
  exact three_equal_radii_characteristic_one h htri o.property a.property b.property c.property
    hoa' hab' hac' hbc' (hb'.trans ha'.symm) (hc'.trans ha'.symm)

/-- Without characteristic one, a perpendicular bisector contains at most
one further member of the integral set. -/
lemma equal_leg_card_le_one_of_noncharacteristic_one {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S) (hchar : ¬ CharacteristicOne S)
    (F : Finset S) (a b : S) (hab : a ≠ b)
    (hnoA : ∀ x ∈ F, a ≠ x) (hnoB : ∀ x ∈ F, b ≠ x) :
    (F.filter (fun x => dist a.1 x.1 = dist b.1 x.1)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  have hxF := (Finset.mem_filter.mp hx).1
  have hyF := (Finset.mem_filter.mp hy).1
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hab' : (a : ℝ²) ≠ b := fun he => hab (Subtype.ext he)
  have hax' : (a : ℝ²) ≠ x := fun he => hnoA x hxF (Subtype.ext he)
  have hbx' : (b : ℝ²) ≠ x := fun he => hnoB x hxF (Subtype.ext he)
  have hxy' : (x : ℝ²) ≠ y := fun he => hxy (Subtype.ext he)
  apply hchar
  exact kite_characteristic_one h htri a.property b.property x.property y.property
    hab' hax' hbx' hxy' hx' hy'

#print axioms strict_triangle
#print axioms equidistant_triple_collinear
#print axioms fixed_radius_card_le_two_of_noncharacteristic_one
#print axioms equal_leg_card_le_one_of_noncharacteristic_one
#print axioms equal_leg_filter_card_le_two
#print axioms fixed_radius_filter_card_le_three
end Erdos213LacunaryGeometry
