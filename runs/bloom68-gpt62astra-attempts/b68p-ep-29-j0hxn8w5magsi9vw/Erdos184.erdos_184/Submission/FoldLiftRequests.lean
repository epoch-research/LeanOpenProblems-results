import Submission.FoldLiftPiece

/-! # Grouped requests and their physical incidence budget

Only router positions of circles are requests. The piece index is the group;
there is no assumption that the child packing is optimal or that its size is
linear in the number of vertices.
-/
namespace EG184.FoldLift
open Finset SimpleGraph Routing

universe u w t
variable {V : Type u} {W : Type w} {I : Type t} {J G : SimpleGraph V} {f : V → W}
    {D : Finset V} {m : ℕ}

/-- Positions needing the common router, including coincident-port positions. -/
def Piece.Slot (p : Piece J f) (D : Finset V) : Type :=
  match p with
  | .edge .. => Fin 0
  | .circle c => {j : Fin (c.n+1) // c.enter j ∈ D}

noncomputable instance (p : Piece J f) (D : Finset V) : Fintype (p.Slot D) := by
  classical
  cases p <;> unfold Piece.Slot <;> infer_instance

def Piece.src : (p : Piece J f) → p.Slot D → V
  | .edge .., j => Fin.elim0 j
  | .circle c, j => c.enter j.val

def Piece.dst : (p : Piece J f) → p.Slot D → V
  | .edge .., j => Fin.elim0 j
  | .circle c, j => c.leave j.val

theorem Piece.ends [Fintype V] (model : FoldModel J D f m) (p : Piece J f) (j : p.Slot D) :
    p.src j ∈ D ∧ p.dst j ∈ D := by
  cases p with
  | edge => exact Fin.elim0 j
  | circle c => exact ⟨j.2, ((c.ports model _).1.mp j.2)⟩

theorem Piece.separate [DecidableEq V] (p : Piece J f) {i j : p.Slot D} (hne : i ≠ j) :
    Disjoint ({p.src i, p.dst i} : Finset V) {p.src j, p.dst j} := by
  cases p with
  | edge => exact Fin.elim0 i
  | circle c => exact c.ports_disjoint (fun h => hne (Subtype.ext h))

theorem Piece.card_slot [Fintype V] (model : FoldModel J D f m) (p : Piece J f) :
    Fintype.card (p.Slot D) ≤ m := by
  classical
  cases p with
  | edge x y adj => exact (show Fintype.card (Fin 0) ≤ m by simp)
  | circle c =>
    let g : (Piece.circle c).Slot D → D.image f := fun j =>
      ⟨c.vertex j.1, mem_image.mpr ⟨c.enter j.1, j.2, c.enter_eq j.1⟩⟩
    have hinj : Function.Injective g := fun i j h => Subtype.ext (c.distinct (congrArg Subtype.val h))
    exact (Fintype.card_le_of_injective g hinj).trans (by rw [Fintype.card_coe]; exact model.slots)

open scoped Classical in
/-- Restrict the full incidence identity to the active positions. A singleton
uses no terminal budget. -/
theorem Piece.slot_charge (p : Piece J f) (v : V) :
    ∑ j : p.Slot D, endsAt (p.src j) (p.dst j) v ≤ p.payload.countP (v ∈ ·) := by
  classical
  cases p with
  | edge x y adj =>
    change ∑ j : Fin 0, _ ≤ _
    simp
  | circle c =>
    rw [Piece.payload, ← c.incidences]
    have h := Fintype.sum_subtype_add_sum_subtype (fun j => c.enter j ∈ D)
      (fun j => endsAt (c.enter j) (c.leave j) v)
    exact (Nat.le_add_right ..).trans h.le

/-- All visits have distinct indices, even if their ordered ports coincide. -/
abbrev Visit (D : Finset V) (p : I → Piece J f) := (i : I) × (p i).Slot D

def requests (D : Finset V) (p : I → Piece J f) (z : Visit D p) : Request V I :=
  ⟨(p z.1).src z.2, (p z.1).dst z.2, z.1, ∅⟩

variable [Fintype V] [Fintype I]

theorem group_card (model : FoldModel J D f m) (p : I → Piece J f) (z : Visit D p) :
    (groupMembers (requests D p) z).card ≤ m := by
  classical
  obtain ⟨i, j⟩ := z
  have he : groupMembers (requests D p) ⟨i,j⟩ = univ.map (Function.Embedding.sigmaMk i) := by
    ext ⟨k,l⟩
    constructor
    · intro h
      have e : k = i := (mem_filter.mp h).2
      subst k
      exact mem_map.mpr ⟨l, mem_univ _, rfl⟩
    · intro h
      obtain ⟨a, _, e⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _, (congrArg Sigma.fst e).symm⟩
  rw [he, card_map, card_univ]
  exact (p i).card_slot model

omit [Fintype V] in
/-- Pointwise terminal multiplicity is bounded by the *physical* degree, from
the exact partition of the payload. No bound on the number of circles is used. -/
theorem terminal_le_degree [Fintype J.edgeSet] (p : I → Piece J f) (hsum : ∑ i, (p i).payload = J.edgeFinset.val)
    (v : V) [Fintype (J.neighborSet v)] : terminalUses (requests D p) univ v ≤ J.degree v := by
  classical
  unfold terminalUses
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i, (p i).payload.countP (v ∈ ·) := sum_le_sum fun i _ => (p i).slot_charge v
    _ = J.edgeFinset.val.countP (v ∈ ·) := by rw [← hsum, countP_sum_bags]
    _ = J.degree v := by
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, Multiset.countP_eq_card_filter]
      rfl

open scoped Classical in
theorem terminal_bound [Fintype J.edgeSet] (model : FoldModel J D f m) (p : I → Piece J f)
    (hsum : ∑ i, (p i).payload = J.edgeFinset.val) (v : V) :
    terminalUses (requests D p) univ v ≤ m := by
  classical
  by_cases hv : v ∈ D
  · exact (terminal_le_degree p hsum v).trans (model.degree v hv)
  · suffices terminalUses (requests D p) univ v = 0 by omega
    apply sum_eq_zero
    intro z _
    have hz := (p z.1).ends model z.2
    simp [requests, endsAt, (ne_of_mem_of_not_mem hz.1 hv).symm,
      (ne_of_mem_of_not_mem hz.2 hv).symm]

private theorem card_le_of_terminal_bound {ι Γ : Type*} [Fintype ι] (r : ι → Request V Γ)
    (ht : ∀ v, terminalUses r univ v ≤ m) : Fintype.card ι ≤ Fintype.card V * m := by
  classical
  calc
    _ = ∑ _ : ι, 1 := by simp
    _ ≤ ∑ i, ∑ v, endsAt (r i).src (r i).dst v := by
      apply sum_le_sum
      intro i _
      simp [endsAt, sum_add_distrib]
    _ = ∑ v, terminalUses r univ v := by rw [sum_comm]; rfl
    _ ≤ ∑ _ : V, m := sum_le_sum fun v _ => ht v
    _ = _ := by simp

/-- Number of requests, charged to terminal occurrences rather than the piece budget. -/
theorem request_count [Fintype J.edgeSet] (model : FoldModel J D f m) (p : I → Piece J f)
    (hsum : ∑ i, (p i).payload = J.edgeFinset.val) : Fintype.card (Visit D p) ≤ Fintype.card V*m :=
  card_le_of_terminal_bound _ (terminal_bound model p hsum)

/-- The ordinary fold jobs fit the router at load `m` and group size `m`. -/
theorem route [Fintype J.edgeSet] (model : FoldModel J D f m) (p : I → Piece J f)
    (hsum : ∑ i, (p i).payload = J.edgeFinset.val) {h F Δ b : ℕ}
    (oracle : ShortPathOracle G D h F Δ) (hb : 0 < b) (hΔ : 2*b+m ≤ Δ)
    (hF : m*(h+2) + (Fintype.card V*m)*h/b ≤ F) :
    ∃ w : Routes G (requests D p), IsRouting (fun _ => D) (requests D p) h b m w := by
  have ht := terminal_bound model p hsum
  apply exists_routing (A := 0) oracle (fun z => (p z.1).ends model z.2) hb
    (request_count model p hsum) ht (group_card model p) (fun _ => le_rfl) hΔ
  simp only [zero_add]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _) hF

end EG184.FoldLift
