import Submission.Upper.BatchClassify
import Submission.Upper.BatchGlue

/-! # A finite batch round

The cut is represented by a typed drawing, a bin key and a `Layout` for each
possible newly marked component. A layout is vertex/edge accounting data, not
a packing or a progress assumption. Only individual old component packings
are inputs. The output is a family of *originals* all certifying an actual
clean power of the joined template at their indicated tuples.
-/

namespace Erdos571.Batch

open Finset SimpleGraph

variable {R V I B L : Type*} {J : SimpleGraph R} {G : SimpleGraph V} {k : ℕ}

/-- Slot bookkeeping for a join: the base slots have distinct *original
roles*, whereas old interiors are drawn afresh and intentionally have no
such roles. The piece can include isolated slots for protected cap labels. -/
structure Layout (D : Shape J L k) (C : Finset R) where
  Root : Type
  New : Type
  Old : Type
  graft : Graft Root New Old
  [finRoot : Fintype Root]
  [finNew : Fintype New]
  [finOld : Fintype Old]
  [finInside : ∀ i, Fintype (graft.Inside i)]
  coord : (Root ⊕ New) ↪ R
  piece : SimpleGraph (Root ⊕ New)
  whole : SimpleGraph graft.Whole
  cover : graft.Covers piece whole
  physical : ∀ ⦃a b⦄, piece.Adj a b → J.Adj (coord a) (coord b)
  privateRole : ∀ u, D.Private C (coord (.inr u))

attribute [instance] Layout.finRoot Layout.finNew Layout.finOld Layout.finInside

namespace Layout

variable {D : Shape J L k} {C : Finset R} (X : Layout D C)

/-- The indicated new tuple for the *original row* `val i`, not for the
reconstructed witnesses. -/
def Certified (val : I → R → V) (G : SimpleGraph V) (t : ℕ) (i : I) : Prop :=
  Ample X.whole G t (fun a ↦ val i (X.coord (.inl a)))

/-- Tuple of the old attachment in a given original row (includes its own
possibly variable entrance hub). -/
def OldAmple (val : I → R → V) (G : SimpleGraph V) (M : ℕ) (i : I) (z : X.Old) : Prop :=
  Ample (X.graft.old z) G M (fun r ↦ val i (X.coord (X.graft.atRoot z r)))

/-- The roots of the join are either the classified boundary labels of the
piece, or already frozen in this bin (including all retained cap labels). -/
def RootControl (bin : Finset I) (val : I → R → V) : Prop :=
  ∀ a, D.Boundary C (X.coord (.inl a)) ∨ Pinned bin val (X.coord (.inl a))

/-- A through-witness really does give `t` clean copies after gluing *all*
the attachments represented by `X`. Only the original petals need be typed,
light or in the bin. There is no simultaneous old-packing hypothesis. -/
theorem certify {bin : Finset I} {val : I → R → V} {P t M : ℕ} {i₀ : I}
    (w : D.Witness bin val P i₀ C) (typed : TypedOn bin val)
    (hom : ∀ i ∈ bin, ∀ ⦃x y⦄, J.Adj x y → G.Adj (val i x) (val i y))
    (root : X.RootControl bin val) (old : ∀ i ∈ bin, ∀ z, X.OldAmple val G M i z)
    (ht : t ≤ P) (room : X.graft.budget t < M) : X.Certified val G t i₀ := by
  classical
  obtain ⟨S,hS,hi₀,hP,hf,res⟩ := w
  obtain ⟨rows : Fin t ↪ I, hrs⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin t) (s := S)
    (by simpa using ht.trans hP)
  have memR (j : Fin t) : rows j ∈ S := hrs ⟨j,rfl⟩
  have ty : TypedOn S val := fun _ ha _ hb _ _ he ↦ typed (hS ha) (hS hb) he
  let f : X.Root ⊕ (Fin t × X.New) → V := Sum.elim (fun a ↦ val i₀ (X.coord (.inl a)))
    (fun ju ↦ val (rows ju.1) (X.coord (.inr ju.2)))
  have inj : Function.Injective f := by
    rintro (a | ⟨j,u⟩) (b | ⟨l,v⟩) he
    · exact X.coord.injective (ty hi₀ hi₀ he) |> Sum.inl.inj |> congrArg Sum.inl
    · cases X.coord.injective (ty hi₀ (memR l) he)
    · cases X.coord.injective (ty (memR j) hi₀ he)
    · obtain rfl : u = v := Sum.inr.inj (X.coord.injective (ty (memR j) (memR l) he))
      have hp := X.privateRole u
      have priv := (pinned_or_injOn ty hf (D.private_role res.hubs hp)).resolve_left (res.private_free _ hp)
      obtain rfl : j = l := rows.injective (priv (memR j) (memR l) he)
      rfl
  let base : (X.Root ⊕ (Fin t × X.New)) ↪ V := ⟨f,inj⟩
  have agree (j : Fin t) (a : X.Root ⊕ X.New) : base (sheet j a) = val (rows j) (X.coord a) := by
    cases a with
    | inr _ => rfl
    | inl a =>
      rcases root a with h | h
      · exact res.boundary_fixed _ h _ hi₀ _ (memR j)
      · exact h _ (hS hi₀) _ (hS (memR j))
  apply X.graft.assemble X.cover base _ _ room
  · intro j a b hab
    rw [agree,agree]
    exact hom _ (hS (memR j)) (X.physical hab)
  · intro j z
    simpa only [agree, OldAmple] using old (rows j) (hS (memR j)) z

end Layout

open Classical in
/-- One quantitative mark-and-merge round. Every retained original certifies
the same new component, in addition to any untouched old certificates inherited
by restriction. Hypotheses on layouts and fibres are the cut-specific interface;
neither a large clean fibre nor a compatible set of attachment choices is an input. -/
theorem advance {D : Shape J L k} (A : Finset I) (key : I → B) (val : I → R → V)
    (s P E q t M : ℕ) (typed : TypedOn A val)
    (hom : ∀ i ∈ A, ∀ ⦃x y⦄, J.Adj x y → G.Adj (val i x) (val i y))
    (root : ∀ b r, r ∈ D.roots → Pinned (binAt A key b) val r)
    (light : ∀ i ∈ A, Light J G k s (val i)) (hs : s ≤ P) (htwo : 2 ≤ P) (ht : t ≤ P)
    (mult : ∀ b img, ((binAt A key b).filter fun i ↦ support D.roles val i = img).card ≤ E)
    (large : (A.image key).card * (flowerCost P D.roles.card * E) + 2 ^ D.hubs.card * q < A.card)
    (layout : ∀ C, D.Eligible C → Layout D C)
    (freeze : ∀ C hc b, (layout C hc).RootControl (binAt A key b) val)
    (old : ∀ C hc i, i ∈ A → ∀ z, (layout C hc).OldAmple val G M i z)
    (room : ∀ C hc, (layout C hc).graft.budget t < M) :
    ∃ C, ∃ hc : D.Eligible C, ∃ A' ⊆ A, q < A'.card ∧
      ∀ i ∈ A', (layout C hc).Certified val G t i := by
  classical
  obtain ⟨C,-,-,hq⟩ := D.uniform_resolved A key val s P E q typed hom root light hs htwo mult large
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le q |>.trans_lt hq)
  obtain ⟨_,_,_,_,_,res⟩ := (mem_filter.mp hi).2
  have hc := res.eligible D
  refine ⟨C,hc,_,filter_subset ..,hq,?_⟩
  intro i hi
  have memBin {j} (hj : j ∈ binAt A key (key i)) : j ∈ A := (mem_filter.mp hj).1
  exact (layout C hc).certify (mem_filter.mp hi).2
    (fun _ ha _ hb _ _ he ↦ typed (memBin ha) (memBin hb) he)
    (fun j hj ↦ hom j (memBin hj)) (freeze C hc _) (fun j hj ↦ old C hc j (memBin hj)) ht
    (room C hc)

end Erdos571.Batch
