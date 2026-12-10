import Submission.Local4Dual4
import Submission.Local4Dual30

/-! # The rank-four local coefficient theorem

All sets use `Fin 19`, with four consecutive ordinary blocks and the hole last. The
all-ones conclusion holds from `s=4`; the other certificate holds from `s=30` and
requires the independent leading inequality on transversal rows. Neither certificate
uses a finite-range global theorem or a solver in the trusted proof.
-/
namespace Erdos1020.Local4
open Finset

/-- The all-ones branch needs no leading inequality. -/
theorem local_oneArm {A R : Fam} (h : Admissible A R) (hc : OneArm A R) (s : ℕ) (hs : 4 ≤ s) :
    Goal s A R := goal_of_degrees h true (Canon.coefficients h hc) s hs

/-- No all-ones or distinguished-extra-arm assumption is made in this version.
The leading inequality is the separate local numerical input. -/
theorem local_of_leading {A R : Fam} (h : Admissible A R) (hl : Leading A R) (s : ℕ) (hs : 30 ≤ s) :
    Goal s A R := goal_of_degrees h false (General.coefficients h hl) s hs

/-- The combined local result, with the sharper threshold on the all-ones alternative. -/
theorem local_bound {A R : Fam} (h : Admissible A R) (s : ℕ)
    (alt : (OneArm A R ∧ 4 ≤ s) ∨ (Leading A R ∧ 30 ≤ s)) :
    (3*s+3).choose 4 * (∑ e ∈ A, Width.weight s 4 (width e)) ≤
      ((4*s+3).choose 3 - (3*s+3).choose 3) *
        ∑ e ∈ (univ : Edge).powersetCard 4 \ R, Width.weight s 4 (width e) := by
  rcases alt with ⟨hc,hs⟩ | ⟨hl,hs⟩
  · exact local_oneArm h hc s hs
  · exact local_of_leading h hl s hs

/-- If 'away' was given only for ordinary full rows it need not be supplied separately:
the arm witness and the upper shadow imply the exclusion in both layers. -/
theorem oneArm_of_priority {A R : Fam} (h : Admissible A R) (hA : Shifts A Priority)
    (hR : Shifts R Priority) (hn : ∀ x ∉ hole ∪ centers, insert x hole ∉ R) : OneArm A R := by
  have full (e : Edge) (he : e ∈ R) (dh : Disjoint e hole) (dc : Disjoint e centers) : False := by
    obtain ⟨x,hx,ha⟩ := h.edgeArm _ he dh
    exact hn x (by simp only [mem_union,not_or]; exact ⟨disjoint_left.mp dh hx,disjoint_left.mp dc hx⟩) ha
  refine ⟨hA,hR,?_,hn⟩
  intro e he dh dc; rcases mem_union.mp he with he|he
  · let t : Edge := {1,2,3,5}
    have hns : ¬t ⊆ e := by intro ht; have hh := card_le_card ht; rw [h.short _ he] at hh; exact (by decide : ¬t.card ≤ 3) hh
    obtain ⟨x,hx,hxe⟩ := not_subset.mp hns
    have ht : Disjoint t (hole ∪ centers) := by decide
    obtain ⟨hy,hz⟩ := disjoint_union_right.mp ht
    exact full _ (h.shadow _ he x hxe) (disjoint_insert_left.mpr ⟨disjoint_left.mp hy hx,dh⟩)
      (disjoint_insert_left.mpr ⟨disjoint_left.mp hz hx,dc⟩)
  · exact full e he dh dc

/-- Convenient equivalent external row in intersection/difference notation. -/
def widthLayer (k : ℕ) : Fam := (layer k).filter (fun e ↦ width e = k)

theorem leading_iff_widthLayer {A R : Fam} (h : Admissible A R) : Leading A R ↔
    67 * (A ∩ widthLayer 3).card ≤ 108 * (widthLayer 4 \ R).card := by
  have ha : A.filter (fun e ↦ width e = 3) = A ∩ widthLayer 3 := by
    ext e; simp only [mem_filter,mem_inter,widthLayer,mem_powersetCard_univ]
    constructor
    · rintro ⟨he,hw⟩; exact ⟨he,h.short _ he,hw⟩
    · tauto
  have hr : (layer 4 \ R).filter (fun e ↦ width e = 4) = widthLayer 4 \ R := by
    ext; simp only [mem_filter,mem_sdiff,widthLayer]; tauto
  simp only [Leading,a3,h4,ha,hr]

/-- Direct consumer for the existing minimum-gap `Four.Panel` API. -/
theorem panel_local {A R : Fam} (p : FrameLabels.Four.Panel A R) (s : ℕ)
    (alt : (FrameLabels.Four.Canonical R ∧ 4 ≤ s) ∨ (Leading A R ∧ 30 ≤ s)) :
    FrameLabels.Four.Goal s A R := by
  apply (FrameLabels.Four.goal_iff ..).mpr
  exact local_bound (ofPanel p) s (alt.imp_left (fun ⟨hc,hs⟩ ↦ ⟨oneArm_ofPanel p hc,hs⟩))

end Erdos1020.Local4
