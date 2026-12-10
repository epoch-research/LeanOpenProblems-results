import Submission.Proof.Work.DualSShatter10

/-!
# The blue certificate for a weighted dual simplex cut

The index type `I` consists of occurrences, not distinct affine equations. A published
vertex tuple can be degenerate: its actual finset of vertices has at most `D+1`
elements. Groups are inhabited, and assignment (not hull disjointness) is unique.
-/

namespace Erdos1083.DualSimplex10

noncomputable section

open Finset

abbrev Point (D : ℕ) := Fin D → ℝ
abbrev Form (D : ℕ) := Point D →ᵃ[ℝ] ℝ
abbrev Row := Upstream.Cut20.AffineRow
abbrev Vertices (D : ℕ) := Fin (D+1) → Point D

variable {D U C : ℕ} {I : Type*}


def rowOf (f : Form D) : Row D := (fun j => f.linear (Pi.single j 1), f 0)











@[simp] theorem rowOf_eval (f : Form D) (x : Point D) : Upstream.Cut20.straddleEval (rowOf f) x = f x := by
  have h : (∑ i, x i • (Pi.single i 1 : Point D)) = x := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (univ_sum_single x)
  have he := congrArg f.linear h
  simp only [map_sum, map_smul, smul_eq_mul] at he
  have hfix := f.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at hfix
  rw [hfix, ← he]
  simp [Upstream.Cut20.straddleEval, rowOf, dotProduct, mul_comm]





def hull (v : Vertices D) : Set (Point D) := convexHull ℝ (Set.range v)


def published (v : Vertices D) : Finset (Point D) := univ.image v




theorem card_published_le (v : Vertices D) : (published v).card ≤ D+1 := by
  simpa only [published, card_univ, Fintype.card_fin] using (card_image_le (s := univ) (f := v))


def Straddles (f : Form D) (v : Vertices D) : Prop :=
  (∃ j, 0 < f (v j)) ∧ ∃ k, f (v k) < 0
























def conflicts [Fintype I] (L : I → Form D) (v : Vertices D) : Finset I := by
  classical exact univ.filter fun i => Straddles (L i) v

@[simp] theorem mem_conflicts [Fintype I] (L : I → Form D) (v : Vertices D) (i : I) :
    i ∈ conflicts L v ↔ Straddles (L i) v := by classical simp [conflicts]


structure BlueCut [Fintype I] (Y : Finset (Point D)) (L : I → Form D) (U : ℕ) where
  M : ℕ
  vertices : Fin M → Vertices D
  assign : Y → Fin M
  used : Function.Surjective assign
  contains : ∀ y : Y, y.val ∈ hull (vertices (assign y))
  load : ∀ g, U * (conflicts L (vertices g)).card ≤ Fintype.card I

variable [Fintype I] {Y : Finset (Point D)} {L : I → Form D}

namespace BlueCut



def group (c : BlueCut Y L U) (g : Fin c.M) : Finset Y := univ.filter fun y => c.assign y = g

@[simp] theorem mem_group (c : BlueCut Y L U) (g : Fin c.M) (y : Y) :
    y ∈ c.group g ↔ c.assign y = g := by simp [group]












theorem of_assignment (v : Y → Vertices D) (hcard : (univ.image v).card ≤ C)
    (hmem : ∀ y : Y, y.val ∈ hull (v y))
    (hcost : ∀ y, U * (conflicts L (v y)).card ≤ Fintype.card I) :
    ∃ c : BlueCut Y L U, c.M ≤ C := by
  classical
  let T := univ.image v
  let e := Fintype.equivFin T
  let pick (y : Y) : T := ⟨v y, mem_image_of_mem v (mem_univ y)⟩
  have surj : Function.Surjective pick := by
    rintro ⟨w, hw⟩
    obtain ⟨y, _, rfl⟩ := mem_image.mp hw
    exact ⟨y, rfl⟩
  refine ⟨{ M := Fintype.card T, vertices := fun j => (e.symm j).val,
            assign := fun y => e (pick y), used := e.surjective.comp surj,
            contains := fun y => ?_, load := fun j => ?_ }, ?_⟩
  · simpa only [Equiv.symm_apply_apply] using hmem y
  · obtain ⟨y, hy⟩ := surj (e.symm j)
    rw [← hy]
    exact hcost y
  · simpa only [Fintype.card_coe] using hcard



theorem of_cover (T : Finset (Vertices D)) (hc : ∀ y : Y, ∃ v ∈ T, y.val ∈ hull v)
    (hcost : ∀ v ∈ T, U * (conflicts L v).card ≤ Fintype.card I) :
    ∃ c : BlueCut Y L U, c.M ≤ T.card := by
  classical
  choose v hv hm using hc
  apply of_assignment v _ hm (fun y => hcost _ (hv y))
  exact Finset.card_le_card (image_subset_iff.mpr fun y _ => hv y)


def badPairs (c : BlueCut Y L U) : Finset (Y × I) := by
  classical exact univ.filter fun e => e.2 ∈ conflicts L (c.vertices (c.assign e.1))






theorem double_count (c : BlueCut Y L U) :
    U * c.badPairs.card ≤ Y.card * Fintype.card I := by
  classical
  have he : c.badPairs.card = ∑ y : Y, (conflicts L (c.vertices (c.assign y))).card := by
    rw [badPairs, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  rw [he, Finset.mul_sum]
  calc
    _ ≤ ∑ _y : Y, Fintype.card I := sum_le_sum fun y _ => c.load _
    _ = _ := by simp





end BlueCut























end
end Erdos1083.DualSimplex10
