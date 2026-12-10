import Submission.StarWindowAtomClassification
import Submission.StarWindowAtomIncidence

/-!
# Actual atom occurrences from finite original-edge ownership

Every count is a literal filtered finite list. No independence of requests,
upper bound `2h` on center degrees, or ambient helper-degree bound is used.
A selected-center occurrence owns TWO original incident edges. A port
occurrence owns its actual selected-source edge. The normal-center bound is
charged to a CROSS spoke, including the reserved spokes of two-center atoms.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [DecidableEq H]
variable {G : SimpleGraph V} {S : Finset V}

namespace Shape
lemma mem_ports_iff (a : Shape V) (x : V) : x ∈ a.ports ↔ ∃ b, a.port b = x := by
  simp only [ports, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, hb⟩
    cases b <;> simp_all [port]

lemma mem_centers_iff (a : Shape V) (v : V) : v ∈ a.centers ↔ ∃ b, a.source b = v := by
  cases a with
  | one x z y => simp [centers, source, eq_comm]
  | two x z w y =>
    simp only [centers, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · rintro ⟨b, hb⟩
      cases b <;> simp_all [source]

lemma vertices_toFinset (a : Shape V) : a.vertices.toFinset = a.centers ∪ a.ports := by
  cases a <;> ext v <;> simp [vertices, centers, ports, left, right] <;> tauto
end Shape

namespace Partition
variable (P : Partition G S) (atoms : I → P.atoms)

def centerCount (D : Finset I) (v : V) : ℕ := (D.filter fun i => v ∈ (atoms i).val.centers).card

def portCount (D : Finset I) (v : V) : ℕ := (D.filter fun i => v ∈ (atoms i).val.ports).card

lemma indexedRequest_injective (hinj : Function.Injective atoms) : Function.Injective (fun j : I × Bool =>
    P.requestEdge (atoms j.1, j.2)) := by
  intro j k he
  have h := P.requestEdge_injective he
  exact Prod.ext (hinj (congrArg Prod.fst h)) (congrArg (fun e : P.Request => e.2) h)

/-- TWO original edges at every selected-center occurrence. -/
lemma centerCount_twice_le_degree (hinj : Function.Injective atoms) (D : Finset I) (v : V) :
    2 * P.centerCount atoms D v ≤ G.degree v := by
  by_cases hv : v ∈ S
  · let E := D.biUnion fun i => (atoms i).val.edges
    have hd : (↑D : Set I).PairwiseDisjoint (fun i => (atoms i).val.edges) := by
      intro i _ j _ hij
      exact P.disjoint (atoms i).property (atoms j).property (fun h => hij (hinj (Subtype.ext h)))
    have he : StarWindow.incidence E v = 2 * P.centerCount atoms D v := by
      rw [incidence_biUnion D _ hd]
      simp_rw [Shape.selected_incidence _ (P.valid _ (atoms _).property) hv]
      rw [← Finset.sum_filter]
      simp [centerCount, Nat.mul_comm]
    have hsub : E ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact G.mem_edgeFinset.mpr ((atoms i).val.edge_original (P.valid _ (atoms i).property) hi)
    rw [← he, ← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  · have hz : D.filter (fun i => v ∈ (atoms i).val.centers) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hv ((atoms i).val.centers_selected (P.valid _ (atoms i).property) (Finset.mem_filter.mp hi).2)
    simp [centerCount, hz]

/-- Every port occurrence charges its actual selected source. Distinct atoms
cannot share that original edge. -/
lemma portCount_le_selected (hinj : Function.Injective atoms) (D : Finset I) (rows : V → Finset V)
    (hrow : ∀ i ∈ D, ∀ b, (atoms i).val.source b ∈ rows ((atoms i).val.port b)) (x : V) :
    P.portCount atoms D x ≤ (rows x ∩ S).card := by
  let T := D.filter fun i => x ∈ (atoms i).val.ports
  have hb : ∀ i : T, ∃ b, (atoms i.val).val.port b = x :=
    fun i => (Shape.mem_ports_iff _ _).mp (Finset.mem_filter.mp i.property).2
  choose b hb using hb
  let f : T → (rows x ∩ S : Finset V) := fun i =>
    ⟨(atoms i.val).val.source (b i), Finset.mem_inter.mpr
      ⟨by simpa only [hb i] using hrow i.val (Finset.mem_filter.mp i.property).1 (b i),
       ((atoms i.val).val.request_geometry (P.valid _ (atoms i.val).property) (b i)).2.2.1⟩⟩
  have hf : Function.Injective f := by
    intro i j he
    have hsrc := congrArg Subtype.val he
    have hedge : P.requestEdge (atoms i.val, b i) = P.requestEdge (atoms j.val, b j) := by
      change s((atoms i.val).val.port (b i), (atoms i.val).val.source (b i)) =
        s((atoms j.val).val.port (b j), (atoms j.val).val.source (b j))
      rw [hb i, hb j]
      exact congrArg (fun y => s(x, y)) hsrc
    exact Subtype.ext (hinj (congrArg Prod.fst (P.requestEdge_injective hedge)))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hc
  convert hc using 1 <;> congr!

/-- A center can instead be charged to one chosen original port in a specified
row. Normal atoms use this with the center's external-neighbor row. -/
lemma centerCount_le_row (hinj : Function.Injective atoms) (D : Finset I) (v : V) (row : Finset V)
    (hrow : ∀ i ∈ D, v ∈ (atoms i).val.centers →
      ∃ b, (atoms i).val.source b = v ∧ (atoms i).val.port b ∈ row) :
    P.centerCount atoms D v ≤ row.card := by
  let T := D.filter fun i => v ∈ (atoms i).val.centers
  have hb : ∀ i : T, ∃ b, (atoms i.val).val.source b = v ∧ (atoms i.val).val.port b ∈ row :=
    fun i => hrow i.val (Finset.mem_filter.mp i.property).1 (Finset.mem_filter.mp i.property).2
  choose b hb using hb
  let f : T → row := fun i => ⟨(atoms i.val).val.port (b i), (hb i).2⟩
  have hf : Function.Injective f := by
    intro i j he
    have hp := congrArg Subtype.val he
    have hedge : P.requestEdge (atoms i.val, b i) = P.requestEdge (atoms j.val, b j) := by
      change s((atoms i.val).val.port (b i), (atoms i.val).val.source (b i)) =
        s((atoms j.val).val.port (b j), (atoms j.val).val.source (b j))
      rw [(hb i).1, (hb j).1]
      exact congrArg (fun x => s(x, v)) hp
    exact Subtype.ext (hinj (congrArg Prod.fst (P.requestEdge_injective hedge)))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe] at hc
  convert hc using 1 <;> congr!

/-- Actual atom-count bound for M6: center occurrences give a quadratic, NOT a
false linear, private-list bound. -/
lemma card_le_sum_centers (D : Finset I) (U : Finset V)
    (hcenter : ∀ i ∈ D, ∃ v ∈ U, v ∈ (atoms i).val.centers) :
    D.card ≤ ∑ v ∈ U, P.centerCount atoms D v := by
  have hs : D ⊆ U.biUnion (fun v => D.filter fun i => v ∈ (atoms i).val.centers) := by
    intro i hi
    obtain ⟨v, hv, hvi⟩ := hcenter i hi
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hi, hvi⟩⟩
  exact (Finset.card_le_card hs).trans Finset.card_biUnion_le

lemma card_le_order_sq (D : Finset I) (U : Finset V)
    (hcenter : ∀ i ∈ D, ∃ v ∈ U, v ∈ (atoms i).val.centers)
    (hcount : ∀ v ∈ U, P.centerCount atoms D v ≤ U.card) : D.card ≤ U.card ^ 2 := by
  calc
    _ ≤ ∑ v ∈ U, P.centerCount atoms D v := P.card_le_sum_centers atoms D U hcenter
    _ ≤ ∑ _v ∈ U, U.card := Finset.sum_le_sum hcount
    _ = _ := by simp [pow_two]
end Partition

/-- Entire ambient degree at a hosted center: actual core order plus its
complete external exposure, with no fictitious upper bound `2h`. -/
lemma degree_le_host_order_add_external (G : SimpleGraph V) (home : V → Option H)
    (i : H) {v : V} (hv : home v = some i) :
    G.degree v + 1 ≤ (Finset.univ.filter fun x => home x = some i).card + (externalRow G home v).card := by
  have hs : internalRow G home v ⊆ (Finset.univ.filter fun x => home x = some i).erase v := by
    intro x hx
    obtain ⟨ha, hh⟩ := (mem_internalRow G home v x).mp hx
    exact Finset.mem_erase.mpr ⟨ha.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.trans hv⟩⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (by simp [hv])] at hc
  have hh : 0 < (Finset.univ.filter fun x => home x = some i).card :=
    Finset.card_pos.mpr ⟨v, by simp [hv]⟩
  have hd := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (internalRow G home v)
  have hsub : internalRow G home v ⊆ G.neighborFinset v := Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsub, G.card_neighborFinset_eq_degree v] at hd
  change (externalRow G home v).card + (internalRow G home v).card = G.degree v at hd
  omega

variable (G : SimpleGraph V) (S X : Finset V) (home : V → Option H)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))

/-- The normal center occurrence bound is obtained from literal cross spokes. -/
lemma normal_centers_le_external (atoms : I → B.partition.atoms) (hinj : Function.Injective atoms)
    (D : Finset I) (hD : ∀ i ∈ D, kind G S X home (atoms i).val = .normal) (v : V) :
    B.partition.centerCount atoms D v ≤ (externalRow G home v).card := by
  apply B.partition.centerCount_le_row atoms hinj D v
  intro i hi hv
  obtain ⟨b, hb⟩ := (Shape.mem_centers_iff _ _).mp hv
  have hg := (atoms i).val.request_geometry (B.partition.valid _ (atoms i).property) b
  have hx := constructed_normal_ports G S X home B (atoms i).property (hD i hi) b
  refine ⟨b, hb, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact (G.mem_neighborFinset _ _).mpr (hb ▸ hg.1.symm)
  · intro hh
    have hh' := (mem_internalRow G home v _).mp hh
    exact hx.2 (hh'.2.trans (congrArg home hb).symm)

/-- Internal two-center atoms use internal reservations and all their original
labels have their source's host. This is NOT true of wholly deferred atoms. -/
lemma constructed_internal_home {a : Shape V} (ha : a ∈ B.partition.atoms)
    (hk : kind G S X home a = .internal) :
    (∀ v ∈ a.vertices, home v = home (a.source false)) := by
  change a ∈ B.reservations.longAtoms ∪ B.reservations.shortAtoms B.pairs at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    have hh : home d.1 = home d.2 := by
      by_contra hn
      simp only [Reservations.longAtom, kind, if_neg hn] at hk
      split_ifs at hk <;> cases hk
    have hc : retainedCross G S X home d.1 d.2 = false := by simp [retainedCross, hh]
    obtain ⟨hv, hw, hadj⟩ := oriented_mem hd
    have hl := failed_reservation_is_internal G S X home B.reservations hv
      ((mem_selectedNeighbors G S _ _).mpr ⟨hadj, hw⟩) hc
    have hc' : retainedCross G S X home d.2 d.1 = false := by rw [retainedCross_symm]; exact hc
    have hr := failed_reservation_is_internal G S X home B.reservations hw
      ((mem_selectedNeighbors G S _ _).mpr ⟨hadj.symm, hv⟩) hc'
    intro v hvm
    simp only [Reservations.longAtom, Shape.vertices, List.mem_cons, List.not_mem_nil, or_false] at hvm
    rcases hvm with rfl | rfl | rfl | rfl
    · exact hl
    · rfl
    · exact hh.symm
    · exact hr.trans hh.symm
  · obtain ⟨v, p, hp, rfl⟩ := (B.reservations.mem_shortAtoms B.pairs a).mp ha
    have hk' := (one_kind_internal G S X home p.1 v.val p.2).mp hk
    intro x hx
    simp only [Shape.vertices, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hk'.1
    · rfl
    · exact hk'.2
end StarWindowAtom
