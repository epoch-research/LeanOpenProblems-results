import Submission.EGCore

/-!
# Partition cost and bank bookkeeping

Every edge set admits its singleton partition. Hence the infimum defining `cost`
is attained, and disjoint unions can be charged to their parts independently.
None of these bounds require the vertex type to be finite or the edges to be loopless.
-/

namespace Erdos184.EG

variable {V : Type*}

/- Partitions and admissible budgets. -/

@[simp] theorem isPiece_singleton (e : Sym2 V) : IsPiece {e} :=
  Or.inl (Finset.card_singleton e)

theorem isPiece_cycleEdges {p : List V} (hp : p.Nodup) (hlen : 3 ≤ p.length) :
    IsPiece (cycleEdges p) := Or.inr ⟨p, hp, hlen, rfl⟩

@[simp] theorem partitions_empty : Partitions (∅ : Finset (Edges V)) ∅ := by
  simp [Partitions]

@[simp] theorem partitions_singleton (E : Edges V) : Partitions {E} E := by
  simp [Partitions]

theorem Partitions.part_subset {D : Finset (Edges V)} {E A : Edges V}
    (h : Partitions D E) (hA : A ∈ D) : A ⊆ E := by
  classical
  exact h.2 ▸ Finset.subset_biUnion_of_mem id hA

theorem Partitions.mem_iff {D : Finset (Edges V)} {E : Edges V} (h : Partitions D E)
    {e : Sym2 V} : e ∈ E ↔ ∃ A ∈ D, e ∈ A := by
  classical
  rw [← h.2]
  exact Finset.mem_biUnion

theorem Partitions.card_eq_sum {D : Finset (Edges V)} {E : Edges V} (h : Partitions D E) :
    E.card = ∑ A ∈ D, A.card := by
  classical
  rw [← h.2]
  exact Finset.card_biUnion h.1

/-- The component partitions need only be edge-disjoint across the two ambient sets. -/
theorem Partitions.union [DecidableEq (Sym2 V)] [DecidableEq (Edges V)]
    {D D' : Finset (Edges V)} {E F : Edges V} (h : Partitions D E) (h' : Partitions D' F) (hd : Disjoint E F) :
    Partitions (D ∪ D') (E ∪ F) := by
  constructor
  · rw [Finset.coe_union]
    exact h.1.union h'.1 fun _ hA _ hB _ ↦ hd.mono (h.part_subset hA) (h'.part_subset hB)
  · ext e
    rw [Finset.mem_union, h.mem_iff, h'.mem_iff]
    simp [or_and_right, exists_or]

theorem Admits.mono {E : Edges V} {k l : ℕ} (h : Admits E k) (hkl : k ≤ l) :
    Admits E l := by
  obtain ⟨D, hpiece, hpart, hcard⟩ := h
  exact ⟨D, hpiece, hpart, hcard.trans hkl⟩

theorem IsPiece.admits_one {E : Edges V} (h : IsPiece E) : Admits E 1 :=
  ⟨{E}, by simpa using h, partitions_singleton E, by simp⟩

/-- Use one singleton piece per edge, including the case of an empty edge set. -/
theorem admits_card (E : Edges V) : Admits E E.card := by
  classical
  refine ⟨E.image (fun e ↦ {e}), ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro A hA
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hA
    exact isPiece_singleton e
  · intro A hA B hB hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg singleton h)
  · rw [Finset.image_biUnion]
    exact Finset.biUnion_singleton_eq_self

theorem Admits.union [DecidableEq (Sym2 V)] {E F : Edges V} {k l : ℕ}
    (h : Admits E k) (h' : Admits F l) (hd : Disjoint E F) : Admits (E ∪ F) (k + l) := by
  obtain ⟨D, hD, hDE, hk⟩ := h
  obtain ⟨D', hD', hDF, hl⟩ := h'
  refine ⟨D ∪ D', ?_, hDE.union hDF hd, (Finset.card_union_le _ _).trans (Nat.add_le_add hk hl)⟩
  intro A hA
  exact (Finset.mem_union.mp hA).elim (hD A) (hD' A)

/- The minimum cost. -/

theorem cost_admits (E : Edges V) : Admits E (cost E) :=
  Nat.sInf_mem (s := {k | Admits E k}) ⟨E.card, admits_card E⟩

theorem cost_le_of_admits {E : Edges V} {k : ℕ} (h : Admits E k) : cost E ≤ k :=
  Nat.sInf_le (s := {k | Admits E k}) h

theorem admits_iff_cost_le {E : Edges V} {k : ℕ} : Admits E k ↔ cost E ≤ k :=
  ⟨cost_le_of_admits, (cost_admits E).mono⟩

theorem cost_le_card (E : Edges V) : cost E ≤ E.card := cost_le_of_admits (admits_card E)

@[simp] theorem cost_empty : cost (∅ : Edges V) = 0 :=
  Nat.eq_zero_of_le_zero (cost_le_card ∅)

theorem cost_le_one_of_piece {E : Edges V} (h : IsPiece E) : cost E ≤ 1 :=
  cost_le_of_admits h.admits_one

theorem cost_union_le [DecidableEq (Sym2 V)] {E F : Edges V} (hd : Disjoint E F) :
    cost (E ∪ F) ≤ cost E + cost F :=
  cost_le_of_admits ((cost_admits E).union (cost_admits F) hd)

/-- Charge the cost of the peeled subset `R` and recurse on its complement in `E`. -/
theorem cost_in_context [DecidableEq (Sym2 V)] {E R : Edges V} (hR : R ⊆ E) :
    cost E ≤ cost (E \ R) + cost R := by
  simpa only [Finset.sdiff_union_of_subset hR] using
    (cost_union_le (E := E \ R) (F := R) Finset.sdiff_disjoint)

/- Supports and domains. -/

theorem Loopless.mono {E F : Edges V} (h : Loopless E) (hF : F ⊆ E) : Loopless F :=
  fun v hv ↦ h v (hF hv)

theorem Supported.mono {E F : Edges V} {S T : Finset V}
    (h : Supported E S) (hF : F ⊆ E) (hT : S ⊆ T) : Supported F T :=
  fun e he v hv ↦ hT (h e (hF he) v hv)

theorem Supported.mono_edges {E F : Edges V} {S : Finset V} (h : Supported E S) (hF : F ⊆ E) :
    Supported F S := h.mono hF Finset.Subset.rfl

theorem Supported.mono_verts {E : Edges V} {S T : Finset V} (h : Supported E S) (hT : S ⊆ T) :
    Supported E T := h.mono Finset.Subset.rfl hT

@[simp] theorem loopless_empty : Loopless (∅ : Edges V) := by simp [Loopless]

@[simp] theorem supported_empty (S : Finset V) : Supported ∅ S := by simp [Supported]

theorem Loopless.union [DecidableEq (Sym2 V)] {E F : Edges V} (hE : Loopless E) (hF : Loopless F) :
    Loopless (E ∪ F) :=
  fun v hv ↦ (Finset.mem_union.mp hv).elim (hE v) (hF v)

theorem Supported.union [DecidableEq (Sym2 V)] {E F : Edges V} {S : Finset V}
    (hE : Supported E S) (hF : Supported F S) : Supported (E ∪ F) S :=
  fun e he ↦ (Finset.mem_union.mp he).elim (hE e) (hF e)

/-- Trivial ambient edge bound, without a `Fintype V` assumption. -/
theorem Supported.card_le_sq {E : Edges V} {S : Finset V} (h : Supported E S) : E.card ≤ S.card^2 := by
  classical
  let P := (S ×ˢ S).image (fun p ↦ s(p.1, p.2))
  have hsub : E ⊆ P := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
        ⟨h _ he x (Sym2.mem_mk_left x y), h _ he y (Sym2.mem_mk_right x y)⟩, rfl⟩
  calc
    E.card ≤ P.card := Finset.card_le_card hsub
    _ ≤ (S ×ˢ S).card := Finset.card_image_le
    _ = S.card^2 := by simp [pow_two]

/- Folding the edges, domains and masses of lists of banks. -/

@[simp] theorem bankUnion_nil : bankUnion ([] : List (Bank V)) = ∅ := rfl
@[simp] theorem bankEdges_nil : bankEdges ([] : List (Bank V)) = ∅ := rfl
@[simp] theorem bankMass_nil : bankMass ([] : List (Bank V)) = 0 := rfl

@[simp] theorem bankUnion_cons [DecidableEq V] (b : Bank V) (B : List (Bank V)) :
    bankUnion (b :: B) = b.verts ∪ bankUnion B := by
  ext v
  simp [bankUnion]

@[simp] theorem bankEdges_cons [DecidableEq (Sym2 V)] (b : Bank V) (B : List (Bank V)) :
    bankEdges (b :: B) = b.edges ∪ bankEdges B := by
  ext e
  simp [bankEdges]

@[simp] theorem bankMass_cons (b : Bank V) (B : List (Bank V)) :
    bankMass (b :: B) = b.verts.card + bankMass B := by simp [bankMass]

@[simp] theorem bankUnion_append [DecidableEq V] (A B : List (Bank V)) :
    bankUnion (A ++ B) = bankUnion A ∪ bankUnion B := by
  induction A with
  | nil => simp
  | cons b A ih => simp [ih, Finset.union_assoc]

@[simp] theorem bankEdges_append [DecidableEq (Sym2 V)] (A B : List (Bank V)) :
    bankEdges (A ++ B) = bankEdges A ∪ bankEdges B := by
  induction A with
  | nil => simp
  | cons b A ih => simp [ih, Finset.union_assoc]

@[simp] theorem bankMass_append (A B : List (Bank V)) : bankMass (A ++ B) = bankMass A + bankMass B := by
  simp [bankMass]

theorem mem_bankUnion {v : V} {B : List (Bank V)} :
    v ∈ bankUnion B ↔ ∃ b ∈ B, v ∈ b.verts := by
  classical
  induction B with
  | nil => simp
  | cons b B ih => simp [ih, List.mem_cons, or_and_right, exists_or]

theorem mem_bankEdges {e : Sym2 V} {B : List (Bank V)} :
    e ∈ bankEdges B ↔ ∃ b ∈ B, e ∈ b.edges := by
  classical
  induction B with
  | nil => simp
  | cons b B ih => simp [ih, List.mem_cons, or_and_right, exists_or]

theorem verts_subset_bankUnion {b : Bank V} {B : List (Bank V)} (hb : b ∈ B) : b.verts ⊆ bankUnion B :=
  fun _ hv ↦ mem_bankUnion.mpr ⟨b, hb, hv⟩

theorem edges_subset_bankEdges {b : Bank V} {B : List (Bank V)} (hb : b ∈ B) : b.edges ⊆ bankEdges B :=
  fun _ he ↦ mem_bankEdges.mpr ⟨b, hb, he⟩

theorem bankUnion_subset_iff {B : List (Bank V)} {S : Finset V} :
    bankUnion B ⊆ S ↔ ∀ b ∈ B, b.verts ⊆ S := by
  refine ⟨fun h _ hb ↦ (verts_subset_bankUnion hb).trans h, ?_⟩
  intro h v hv
  obtain ⟨b, hb, hvb⟩ := mem_bankUnion.mp hv
  exact h b hb hvb

theorem bankEdges_subset_iff {B : List (Bank V)} {E : Edges V} :
    bankEdges B ⊆ E ↔ ∀ b ∈ B, b.edges ⊆ E := by
  refine ⟨fun h _ hb ↦ (edges_subset_bankEdges hb).trans h, ?_⟩
  intro h e he
  obtain ⟨b, hb, heb⟩ := mem_bankEdges.mp he
  exact h b hb heb

theorem bankUnion_mono {A B : List (Bank V)} (h : A ⊆ B) : bankUnion A ⊆ bankUnion B :=
  bankUnion_subset_iff.mpr fun _ hb ↦ verts_subset_bankUnion (h hb)

theorem bankEdges_mono {A B : List (Bank V)} (h : A ⊆ B) : bankEdges A ⊆ bankEdges B :=
  bankEdges_subset_iff.mpr fun _ hb ↦ edges_subset_bankEdges (h hb)

/-- For masses a sublist, not mere inclusion of members, controls multiplicities. -/
theorem bankMass_mono {A B : List (Bank V)} (h : A.Sublist B) : bankMass A ≤ bankMass B :=
  (List.Sublist.map (fun b : Bank V ↦ b.verts.card) h).sum_le_sum (fun n _ ↦ Nat.zero_le n)

theorem card_bankUnion_le_mass (B : List (Bank V)) : (bankUnion B).card ≤ bankMass B := by
  classical
  induction B with
  | nil => simp
  | cons b B ih =>
    exact (Finset.card_union_le b.verts (bankUnion B)).trans (Nat.add_le_add_left ih _)

theorem supported_bankEdges {B : List (Bank V)} (h : ∀ b ∈ B, Supported b.edges b.verts) :
    Supported (bankEdges B) (bankUnion B) := by
  intro e he v hv
  obtain ⟨b, hb, heb⟩ := mem_bankEdges.mp he
  exact verts_subset_bankUnion hb (h b hb e heb v hv)

/- Disjoint banks and their cost. -/

theorem disjoint_bankEdges_right {E : Edges V} {B : List (Bank V)} :
    Disjoint E (bankEdges B) ↔ ∀ b ∈ B, Disjoint E b.edges := by
  refine ⟨fun h _ hb ↦ h.mono_right (edges_subset_bankEdges hb), ?_⟩
  intro h
  apply Finset.disjoint_left.mpr
  intro e he heB
  obtain ⟨b, hb, heb⟩ := mem_bankEdges.mp heB
  exact Finset.disjoint_left.mp (h b hb) he heb

theorem disjoint_bankEdges_left {E : Edges V} {B : List (Bank V)} :
    Disjoint (bankEdges B) E ↔ ∀ b ∈ B, Disjoint b.edges E :=
  ⟨fun h _ hb ↦ h.mono_left (edges_subset_bankEdges hb), fun h ↦
    (disjoint_bankEdges_right.mpr fun b hb ↦ (h b hb).symm).symm⟩

@[simp] theorem banksDisjoint_nil : BanksDisjoint ([] : List (Bank V)) := .nil

@[simp] theorem banksDisjoint_cons {b : Bank V} {B : List (Bank V)} :
    BanksDisjoint (b :: B) ↔ Disjoint b.edges (bankEdges B) ∧ BanksDisjoint B := by
  simp only [BanksDisjoint, List.pairwise_cons, disjoint_bankEdges_right]

@[simp] theorem banksDisjoint_append {A B : List (Bank V)} :
    BanksDisjoint (A ++ B) ↔
      BanksDisjoint A ∧ BanksDisjoint B ∧ Disjoint (bankEdges A) (bankEdges B) := by
  rw [disjoint_bankEdges_left]
  simp only [BanksDisjoint, List.pairwise_append, disjoint_bankEdges_right]

theorem BanksDisjoint.sublist {A B : List (Bank V)} (h : BanksDisjoint B) (hAB : A.Sublist B) :
    BanksDisjoint A := List.Pairwise.sublist hAB h

theorem card_bankEdges {B : List (Bank V)} (h : BanksDisjoint B) :
    (bankEdges B).card = (B.map (fun b ↦ b.edges.card)).sum := by
  classical
  induction B with
  | nil => simp
  | cons b B ih =>
    obtain ⟨hd, ht⟩ := banksDisjoint_cons.mp h
    simp [Finset.card_union_of_disjoint hd, ih ht]

theorem cost_bankEdges_le {B : List (Bank V)} (h : BanksDisjoint B) :
    cost (bankEdges B) ≤ (B.map (fun b ↦ cost b.edges)).sum := by
  classical
  induction B with
  | nil => simp
  | cons b B ih =>
    obtain ⟨hd, ht⟩ := banksDisjoint_cons.mp h
    exact (cost_union_le hd).trans (Nat.add_le_add_left (ih ht) _)

/-- Sum per-vertex cost bounds on the banks even when their vertex sets overlap. -/
theorem cost_bankEdges_le_mass {B : List (Bank V)} {C : ℕ} (h : BanksDisjoint B)
    (hc : ∀ b ∈ B, cost b.edges ≤ C * b.verts.card) : cost (bankEdges B) ≤ C * bankMass B := by
  apply (cost_bankEdges_le h).trans
  clear h
  induction B with
  | nil => simp
  | cons b B ih =>
    rw [bankMass_cons, Nat.mul_add, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hc b List.mem_cons_self) (ih fun a ha ↦ hc a (List.mem_cons_of_mem b ha))

end Erdos184.EG
