import FormalConjecturesUtil
import Submission.Rotation.Path

/-!
# Ends reachable by Pósa rotations

The original path neighborhoods of the reachable ends control *every* rotated path:
a new edge joins the old end to a pivot whose old successor is itself a reachable end.
-/

namespace ErdosGallaiRotation.Path

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Reachability from `P` by zero or more rotations at the last vertex. -/
inductive Reach (P : Path G n) : Path G n → Prop where
  | base : Reach P P
  | step {Q : Path G n} (hr : Reach P Q) (j : ℕ) (hj : j < n) (hc : G.Adj (Q.v j) (Q.v n)) :
      Reach P (Q.rotate j hj hc)

lemma Reach.same_vertices {P Q : Path G n} (hr : Reach P Q) (x : V) :
    Q.HasVertex x ↔ P.HasVertex x := by
  induction hr with
  | base => rfl
  | step hr j hj hc ih => exact (hasVertex_rotate _ j hj hc x).trans ih

section Finite
variable [Fintype V]

/-- The set of all reachable last vertices, including the original end. -/
noncomputable def ends (P : Path G n) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ Q, Reach P Q ∧ Q.v n = x

lemma mem_ends {P : Path G n} {x : V} : x ∈ P.ends ↔ ∃ Q, Reach P Q ∧ Q.v n = x := by
  classical
  simp [ends]

lemma Reach.end_mem {P Q : Path G n} (hr : Reach P Q) : Q.v n ∈ P.ends :=
  mem_ends.mpr ⟨Q, hr, rfl⟩

lemma ends_nonempty (P : Path G n) : P.ends.Nonempty := ⟨_, (Reach.base (P := P)).end_mem⟩

lemma Reach.successor_mem {P Q : Path G n} (hr : Reach P Q) {j : ℕ} (hj : j < n)
    (hc : G.Adj (Q.v j) (Q.v n)) : Q.v (j+1) ∈ P.ends := by
  rw [← rotate_end Q j hj hc]
  exact (hr.step j hj hc).end_mem

end Finite

/-- Inverse to the vertex enumeration on its image (arbitrary off the path). -/
noncomputable def position (P : Path G n) (x : V) : ℕ := by
  classical
  exact if h : P.HasVertex x then h.choose else 0

lemma position_at (P : Path G n) {i : ℕ} (hi : i ≤ n) : P.position (P.v i) = i := by
  have h := P.hasVertex_at hi
  rw [position, dif_pos h]
  exact P.inj h.choose_spec.1 hi h.choose_spec.2

variable [DecidableEq V]

/-- Cover by `B` and two images of `B`, obtained by shifting original positions.
An out-of-range shift is harmless: this set need only be an upper bound. -/
noncomputable def envelope (P : Path G n) (B : Finset V) : Finset V :=
  B ∪ B.image (fun x ↦ P.v (P.position x - 1)) ∪ B.image (fun x ↦ P.v (P.position x + 1))

lemma subset_envelope (P : Path G n) (B : Finset V) : B ⊆ P.envelope B :=
  fun _ hx ↦ Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hx)))

/-- A consecutive pair is guarded if each endpoint in `B` has its partner in `S`. -/
private def Guarded (B S : Finset V) (x y : V) : Prop :=
  (x ∈ B → y ∈ S) ∧ (y ∈ B → x ∈ S)

private lemma original_guarded (P : Path G n) (B : Finset V) (i : ℕ) (hi : i < n) :
    Guarded B (P.envelope B) (P.v i) (P.v (i+1)) := by
  constructor
  · intro h
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨P.v i, h, by simp only [P.position_at hi.le]⟩))
  · intro h
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨P.v (i+1), h, by simp [P.position_at (show i+1 ≤ n by omega)]⟩))))

variable [Fintype V]

/-- All consecutive pairs on every reachable path are guarded by the same envelope. -/
private lemma Reach.guarded {P Q : Path G n} (hr : Reach P Q) :
    ∀ i, i < n → Guarded P.ends (P.envelope P.ends) (Q.v i) (Q.v (i+1)) := by
  induction hr with
  | base => exact original_guarded P P.ends
  | @step Q hr j hj hc ih =>
    have hpivot := (ih j hj).2 (hr.successor_mem hj hc)
    have hend := P.subset_envelope P.ends hr.end_mem
    exact along_flip (R := Guarded P.ends (P.envelope P.ends)) (fun h ↦ ⟨h.2, h.1⟩) hj ih
      ⟨fun _ ↦ hend, fun _ ↦ hpivot⟩

/-- A graph neighbor of any reachable end lies in the original three-set cover. -/
lemma neighbor_mem_envelope (P : Path G n) (hm : MaxLength G n) {b x : V} (hb : b ∈ P.ends)
    (hbx : G.Adj b x) : x ∈ P.envelope P.ends := by
  obtain ⟨Q, hr, rfl⟩ := mem_ends.mp hb
  obtain ⟨j, hj, rfl⟩ := Q.neighbor_position hm hbx
  exact (hr.guarded j hj).2 (hr.successor_mem hj hbx.symm)

end ErdosGallaiRotation.Path
