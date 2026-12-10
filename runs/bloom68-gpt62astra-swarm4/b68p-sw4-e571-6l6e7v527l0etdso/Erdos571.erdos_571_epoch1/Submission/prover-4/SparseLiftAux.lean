import Submission.SparseTypes

/-! The two endpoint images of a private family, with one auxiliary edge per word. -/

namespace Erdos571.Sparse.Lift

open Function SimpleGraph Finset
open scoped Classical

noncomputable section

variable {V : Type} {G : SimpleGraph V} {l : ℕ} (P : Private G l)

/-- The positions of the two base vertices, just inside the anchors. -/
def baseIx (l : ℕ) : Bool → Fin (l+4)
  | false => ixA l
  | true => ixB l

def root : Bool → V
  | false => P.u
  | true => P.v

def part (b : Bool) : Finset V := P.paths.image (fun p => p (baseIx l b))

/-- Tagging the endpoints also gives the auxiliary graph its canonical coloring. -/
abbrev Vertex := ↥(part P false) ⊕ ↥(part P true)

def value : Vertex P → V := Sum.elim Subtype.val Subtype.val

def tag : Vertex P → Bool := Sum.elim (fun _ => false) (fun _ => true)

def tip (p : ↥P.paths) : Bool → Vertex P
  | false => .inl ⟨_, mem_image_of_mem _ p.2⟩
  | true => .inr ⟨_, mem_image_of_mem _ p.2⟩

@[simp] lemma value_tip (p : ↥P.paths) (b : Bool) :
    value P (tip P p b) = p.1 (baseIx l b) := by cases b <;> rfl

@[simp] lemma tag_tip (p : ↥P.paths) (b : Bool) : tag P (tip P p b) = b := by cases b <;> rfl

lemma represents (x : Vertex P) : ∃ p : ↥P.paths, p.1 (baseIx l (tag P x)) = value P x := by
  cases x with
  | inl a =>
    obtain ⟨p, hp, eq⟩ := mem_image.mp a.2
    exact ⟨⟨p, hp⟩, eq⟩
  | inr b =>
    obtain ⟨p, hp, eq⟩ := mem_image.mp b.2
    exact ⟨⟨p, hp⟩, eq⟩

lemma tip_adj_root (p : ↥P.paths) (b : Bool) : G.Adj (p.1 (baseIx l b)) (root P b) := by
  cases b with
  | false =>
    change G.Adj (p.1 (ixA l)) P.u
    rw [← P.src _ p.2]
    exact (P.steps _ p.2 0).symm
  | true =>
    change G.Adj (p.1 (ixB l)) P.v
    rw [← P.dst _ p.2]
    exact P.steps _ p.2 (Fin.last (l+2))

lemma value_adj_root (x : Vertex P) : G.Adj (value P x) (root P (tag P x)) := by
  obtain ⟨p, hp⟩ := represents P x
  rw [← hp]
  exact tip_adj_root P p _

lemma card_vertex_le [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (Vertex P) ≤ G.degree P.u + G.degree P.v := by
  have bound (b : Bool) : #(part P b) ≤ G.degree (root P b) := by
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (G.mem_neighborFinset _ _).mpr (tip_adj_root P ⟨p, hp⟩ b).symm
  simp only [Vertex, Fintype.card_sum, Fintype.card_coe]
  apply Nat.add_le_add
  · convert! bound false using 1
  · convert! bound true using 1

def encode (p : ↥P.paths) : Sym2 (Vertex P) := s(tip P p false, tip P p true)

def aux : SimpleGraph (Vertex P) := fromEdgeSet (Set.range (encode P))

lemma encode_injective : Injective (encode P) := by
  intro p q h
  change s(tip P p false, tip P p true) = s(tip P q false, tip P q true) at h
  rcases Sym2.rel_iff.mp (Sym2.exact h) with h | h
  · exact Subtype.ext (P.pairs _ p.2 _ q.2 (congrArg (value P) h.1) (congrArg (value P) h.2))
  · exact (Sum.inl_ne_inr h.1).elim

def asEdge (p : ↥P.paths) : (aux P).edgeSet :=
  ⟨encode P p, show (aux P).Adj (tip P p false) (tip P p true) from ⟨⟨p, rfl⟩, Sum.inl_ne_inr⟩⟩

lemma card_paths_le_edges : P.paths.card ≤ (aux P).edgeFinset.card := calc
  P.paths.card = Fintype.card (↥P.paths) := (Fintype.card_coe _).symm
  _ ≤ Fintype.card (aux P).edgeSet := Fintype.card_le_of_injective (asEdge P)
    (fun _ _ h => encode_injective P (congrArg Subtype.val h))
  _ = _ := (aux P).card_edgeSet

lemma edge_witness (e : (aux P).edgeSet) : ∃ p, encode P p = e.1 := by
  have h := e.2
  change e.1 ∈ (fromEdgeSet (Set.range (encode P))).edgeSet at h
  rw [edgeSet_fromEdgeSet] at h
  exact h.1

/-- A stored word for each unordered edge. -/
def stored (e : (aux P).edgeSet) : ↥P.paths := (edge_witness P e).choose

lemma encode_stored (e : (aux P).edgeSet) : encode P (stored P e) = e.1 :=
  (edge_witness P e).choose_spec

lemma stored_injective : Injective (stored P) := by
  intro e d h
  apply Subtype.ext
  rw [← encode_stored P e, ← encode_stored P d, h]

lemma tag_proper {x y : Vertex P} (h : (aux P).Adj x y) : tag P x ≠ tag P y := by
  obtain ⟨p, hp⟩ := h.1
  change s(tip P p false, tip P p true) = s(x,y) at hp
  rcases Sym2.rel_iff.mp (Sym2.exact hp) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- On a connected graph two proper Bool colorings differ by a single global flip. -/
lemma exists_flip {W : Type} {F : SimpleGraph W} (c d : W → Bool)
    (hc : ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w) (hd : ∀ ⦃v w⦄, F.Adj v w → d v ≠ d w)
    (hconn : F.Connected) : ∃ b : Bool, ∀ w, d w = (b ^^ c w) := by
  obtain ⟨a, ha⟩ := (connected_iff_exists_forall_reachable F).mp hconn
  have edge {v w} (h : F.Adj v w) : (d v ^^ c v) = (d w ^^ c w) := by
    have h₁ := hc h
    have h₂ := hd h
    revert h₁ h₂
    cases c v <;> cases c w <;> cases d v <;> cases d w <;> decide
  have along {v w} (h : F.Reachable v w) : (d v ^^ c v) = (d w ^^ c w) := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih => exact (edge h).trans ih
  refine ⟨d a ^^ c a, fun w => ?_⟩
  rw [along (ha w)]
  cases d w <;> cases c w <;> rfl

end
end Erdos571.Sparse.Lift
