import FormalConjecturesUtil
import Submission.A.Band
 
/-! The Euclidean counting problem in coordinates, including the possible
diameters of witnessing circles. -/
noncomputable section
namespace Erdos104.Count
open Erdos104 Cu A D Filter Topology Finset
open scoped Classical EuclideanGeometry
variable {P Q : Finset Pt} {a b c p x y : Pt}

def Rich (P : Finset Pt) (p : Pt) := ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
    eqOne a p ∧ eqOne b p ∧ eqOne c p ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a

def Transverse (P : Finset Pt) (p : Pt) := ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, Regular p a b c

def Diam (P : Finset Pt) (p : Pt) := ∃ a ∈ P, ∃ b ∈ P, A.sq (a-b) = 4 ∧ a+b = (2:ℝ) • p

def side (p a b : Pt) : Bool := decide (0 ≤ det (b-a) (p-a))

/-- Two distances and a choice of side determine a point. -/
lemma fixed (h : a ≠ b) (ha : A.sq (x-a) = A.sq (y-a)) (hb : A.sq (x-b) = A.sq (y-b))
    (hs : side x a b = side y a b) : x = y := by
  have he : dot (b-a) (x-a) = dot (b-a) (y-a) := by
    simp only [A.sq,Prod.fst_sub,Prod.snd_sub,dot] at ha hb ⊢
    linear_combination ha/2 - hb/2
  have hd : det (b-a) (x-a) = det (b-a) (y-a) := by
    have hx := det_dot (b-a) (x-a)
    have hy := det_dot (b-a) (y-a)
    rw [he,sq_len (x-a),ha,← sq_len] at hx
    have hd := sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel (hx.trans hy.symm))
    rcases hd with hh|hh
    · exact hh
    have hc : 0 ≤ det (b-a) (x-a) ↔ 0 ≤ det (b-a) (y-a) := by simpa [side] using hs
    rcases le_or_gt 0 (det (b-a) (x-a)) with h1|h1
    · linarith [hc.mp h1]
    · linarith [mt hc.mpr h1.not_ge]
  have ht := det_dot (b-a) (x-y)
  have ho : dot (b-a) (x-y) = 0 ∧ det (b-a) (x-y) = 0 := by
    simp only [dot,det,Prod.fst_sub,Prod.snd_sub] at he hd ⊢
    constructor <;> linarith
  rw [ho.1,ho.2] at ht
  have hn : len (b-a) ≠ 0 := mt len_eq_zero.mp (sub_ne_zero.mpr h.symm)
  have hh : len (b-a)^2 * len (x-y)^2 = 0 := by simpa using ht.symm
  exact sub_eq_zero.mp (len_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
    (pow_ne_zero 2 hn))))

lemma transverse_ne (ht : tr p a b) : a ≠ b := by
  rintro rfl
  apply ht;ring

lemma fixed_unit (ha : eqOne a x) (hb : eqOne b x) (ha' : eqOne a y) (hb' : eqOne b y)
    (ht : tr x a b) (hs : side x a b = side y a b) : x = y :=
  fixed (transverse_ne ht) (ha.trans ha'.symm) (hb.trans hb'.symm) hs

lemma diam_of_parallel (ha : a ∈ P) (hb : b ∈ P) (hx : eqOne a p) (hy : eqOne b p)
    (hn : a ≠ b) (ht : ¬tr p a b) : Diam P p := by
  have hg : ang p a b = 0 := abs_eq_zero.mpr (not_ne_iff.mp ht)
  have hm := ang_prod hx hy
  rw [hg,mul_zero] at hm
  have ha' : len (a-b) ≠ 0 := mt len_eq_zero.mp (sub_ne_zero.mpr hn)
  have hv := (mul_eq_zero.mp hm.symm).resolve_left ha'
  have hc := A.chord hx hy
  rw [hv,sq_len] at hc
  refine ⟨a,ha,b,hb,by linarith,?_⟩
  rw [two_smul]
  simpa only [two_smul] using sub_eq_zero.mp (len_eq_zero.mp hv)

lemma cases_of_rich (hp : Rich P p) : Transverse P p ∨ Diam P p := by
  obtain ⟨a,ha,b,hb,c,hc,hx,hy,hz,hab,hbc,hca⟩ := hp
  by_cases h₁ : tr p a b
  · by_cases h₂ : tr p b c
    · by_cases h₃ : tr p c a
      · exact Or.inl ⟨a,ha,b,hb,c,hc,hx,hy,hz,h₁,h₂,h₃⟩
      · exact Or.inr (diam_of_parallel hc ha hz hx hca h₃)
    · exact Or.inr (diam_of_parallel hb hc hy hz hbc h₂)
  exact Or.inr (diam_of_parallel ha hb hx hy hab h₁)

open EuclideanGeometry in
def circles (P : Finset ℝ²) := {s : Sphere ℝ² | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

end Erdos104.Count
