import Submission.CompressPullFamily

/-! Bounds on charged endpoint occurrences in the original residual graph. -/

namespace Erdos184.Local.Pull
open Finset
variable {V I : Type*}

/-- Counting the two endpoint lists agrees with counting incident edges for
loopless arcs. This statement is about occurrences, not distinct arc records. -/
private theorem arcIncidence [DecidableEq V] (rs : List (Arc V I)) (v : V)
    (loop : ∀ a ∈ rs, a.src ≠ a.dst) :
    (rs.map Arc.src).count v + (rs.map Arc.dst).count v =
      ((rs.map Arc.edge).filter (fun e => decide (v ∈ e))).length := by
  classical
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    have tail := ih (fun b h => loop b (.tail _ h))
    have ne := loop a (.head _)
    simp only [List.map_cons, List.count_cons, List.filter_cons, Sym2.mem_iff, beq_iff_eq,
      decide_eq_true_eq]
    split_ifs <;> grind [List.length_cons]

/-- `neighbors` measures the incident edge count exactly; the support assumption
allows both endpoints of an incident edge to be recovered inside `S`. -/
private theorem cardIncident [DecidableEq V] {E : Edges V} {S : Finset V} (supp : Supported E S) (v : V) :
    (E.filter (fun e => v ∈ e)).card = (neighbors E S v).card := by
  classical
  have eq : E.filter (fun e => v ∈ e) = (neighbors E S v).image (fun w => s(v,w)) := by
    ext e
    constructor
    · intro h
      obtain ⟨he,hv⟩ := mem_filter.mp h
      obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact mem_image.mpr ⟨w,by simp [neighbors,(supp _ _ he).2,he],rfl⟩
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      simp only [neighbors, mem_filter] at hw
      exact mem_filter.mpr ⟨hw.2,Sym2.mem_mk_left ..⟩
  rw [eq]
  exact card_image_of_injective _ fun _ _ eq => Sym2.congr_right.mp eq

/-- The real endpoint incidences cannot exceed the original degree: edge
multiplicities are bounded in `sub`, not merely the set of edge labels. -/
theorem real_incidence_le [DecidableEq V] {E : Edges V} {S : Finset V} (loop : Loopless E) (supp : Supported E S)
    (rs : List (Arc V I)) (sub : (rs.map Arc.edge : Multiset _) ≤ E.val) (v : V) :
    (rs.map Arc.src).count v + (rs.map Arc.dst).count v ≤ (neighbors E S v).card := by
  classical
  have nonloop (a : Arc V I) (ha : a ∈ rs) (eq : a.src = a.dst) : False := by
    have h : a.edge ∈ E := Multiset.mem_of_le sub (Multiset.mem_coe.mpr (List.mem_map_of_mem ha))
    exact loop a.src (by simpa [Arc.edge,← eq] using h)
  rw [arcIncidence rs v nonloop, ← cardIncident supp v]
  exact (by simpa [Finset.card_def, filter_val, Multiset.filter_coe] using
    Multiset.card_le_card (Multiset.filter_le_filter (fun e => v ∈ e) sub))

end Erdos184.Local.Pull
