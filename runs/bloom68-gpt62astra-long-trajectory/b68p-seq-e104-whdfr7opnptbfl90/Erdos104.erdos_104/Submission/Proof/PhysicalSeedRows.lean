import Submission.Proof.PhysicalSeedCoordinates

/-! A finite MatchedSlice input. Include **every** unit incidence between a
surviving site and a surviving pin (so certainly every gate witness and every
nomination). The other rows identify every scalar seed with its own pin
chart. Equality of values at the special tuple alone would not suffice. -/
namespace Audit104.PhysicalSeed
noncomputable section
open Finset HeightCalibrate Physical Reading MatchedSlice MvPolynomial
open scoped Classical ComplexConjugate Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine

variable {U : MesoPack.Table} {A : Slotted U} {C : Finset U.sites} {S : Finset ℂ} {o : U.sites} {B : ℕ}
namespace Programs
variable (P : Programs A C o S B)

abbrev tuple := ordinary (scalars S (pose A o))

abbrev Edge (A : Slotted U) (C : Finset U.sites) (p : ℂ) (e : U.sites) : Prop :=
  p ∈ used A.slots C ∧ e ∈ C ∧ dist p (e:ℂ) = 1
abbrev BarIndex (A : Slotted U) (C : Finset U.sites) :=
  {v : (used A.slots C) × C // dist (v.1 : ℂ) (v.2.val : ℂ) = 1}
abbrev Index (A : Slotted U) (C : Finset U.sites) (S : Finset ℂ) := BarIndex A C ⊕ Fin (arity S)

/-- The Cartesian coordinate of the actual purchased label, not an abstract
parameter with the same residue. -/
def projection (j : Fin (arity S)) := extendFrac (P.pin (labels S j).1 (labels S j).2)
abbrev variableFrac {b : ℕ} (j : Fin b) : Fraction b Gaussian := .poly (X j)

def rows : Index A C S → Row (arity S) Gaussian
  | .inl v => Split.barRow (split (P.pin v.val.1)) (split (P.site v.val.2.val))
  | .inr j => ((P.projection j).diff (variableFrac j)).num

/-- Bars are literal rows, without any Nullstellensatz search. -/
theorem row_of_unit {p : ℂ} {e : U.sites} (h : Edge A C p e) :
    ∃ j, P.rows j = Split.barRow (split (P.pin p)) (split (P.site e)) :=
  ⟨.inl ⟨(⟨p,h.1⟩,⟨e,h.2.1⟩),h.2.2⟩,rfl⟩

theorem nominated {e : U.sites} (he : e ∈ C) (a : Fin 3) : Edge A C (marks A.slots e a) e :=
  ⟨marks_used he _,he,by rw [marks_eq,dist_comm]; exact U.incident _ e.property a⟩

def chart : Chart (tuple (S := S) (A := A) (o := o)) P.rows (placedPin A C o) (placedSite A C o) (Edge A C) where
  pin p := split (P.pin p)
  site e := split (P.site e)
  pin_fits p := split_fits (P.pin_fit p)
  site_fits e := split_fits (P.site_fit e)
  bar_mem _ _ h := Chart.row_mem _ (P.row_of_unit h)

theorem projection_fits (j : Fin (arity S)) :
    (P.projection j).regular (tuple (S := S) (A := A) (o := o)) ∧
    (P.projection j).atSeed (tuple (S := S) (A := A) (o := o)) = tuple (S := S) (A := A) (o := o) j := by
  let t := labels S j
  have fit := P.pin_fit t.1 t.2
  have hp : (t.1:ℂ) ∈ used A.slots C := P.survive t.1.property
  change aeval _ (extend _) ≠ 0 ∧ aeval _ (extend _) / aeval _ (extend _) = _
  simp only [read_extend]; refine ⟨fit.1,?_⟩
  change (P.pin t.1 t.2).atSeed (ordinary (scalars S (pose A o))) = (SeedAmplify.xy ((pose A o) t.1) t.2 : ℂ)
  simpa only [placedPin,if_pos hp] using fit.2

theorem solves : ∀ j, aeval (tuple (S := S) (A := A) (o := o)) (P.rows j) = 0 := by
  let s := tuple (S := S) (A := A) (o := o)
  rintro (⟨⟨p,e⟩,unit⟩|j)
  · have hp := P.chart.pin_fits p; have he := P.chart.site_fits e
    apply (Split.bar_iff _ _ (aeval s).toRingHom hp.xden hp.yden he.xden he.yden).mpr
    change ((P.chart.pin p).x.atSeed s - (P.chart.site e).x.atSeed s)*
      ((P.chart.pin p).y.atSeed s - (P.chart.site e).y.atSeed s) = 1
    rw [hp.xval,hp.yval,he.xval,he.yval,Full.split_dist,placedPin,placedSite,if_pos p.property,if_pos e.property,
      (pose A o).dist_eq,unit,one_pow,Complex.ofReal_one]
  · obtain ⟨nz,v⟩ := P.projection_fits j
    change aeval s (P.projection j).num / aeval s (P.projection j).den = s j at v
    change aeval s ((P.projection j).num*1-X j*(P.projection j).den) = 0
    simp only [mul_one,map_sub,map_mul,aeval_X,sub_eq_zero]; exact (div_eq_iff nz).mp v

/-- Uniform in the number of seed variables, labels and rows. -/
def rowCost (B : ℕ) := 8*(B+1)
theorem degree (j : Index A C S) : (P.rows j).totalDegree ≤ rowCost B := by
  cases j with
  | inl v =>
    have p := split_bound (P.pin_deg v.val.1); have e := split_bound (P.site_deg v.val.2.val)
    exact (bar_degree p.1 p.2 e.1 e.2).trans (by dsimp [rowCost]; omega)
  | inr j =>
    have h := extend_bound (P.pin_deg (labels S j).1 (labels S j).2)
    change ((P.projection j).num*1-X j*(P.projection j).den).totalDegree ≤ _
    rw [mul_one]; apply (totalDegree_sub ..).trans (max_le (h.1.trans ?_) ((totalDegree_mul ..).trans ?_))
    · dsimp [rowCost]; omega
    · rw [totalDegree_X]; have d : (P.projection j).den.totalDegree ≤ B := h.2; dsimp [rowCost]; omega

end Programs
end
end Audit104.PhysicalSeed
