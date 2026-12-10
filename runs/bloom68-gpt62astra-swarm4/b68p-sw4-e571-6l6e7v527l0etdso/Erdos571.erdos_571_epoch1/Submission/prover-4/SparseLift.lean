import Submission.FlowerEar
import Submission.SparseTypes
import Submission.SparseLiftAux

/-! A copy in the endpoint graph lifts, word by word, to a copy of the ear graph. -/

namespace Erdos571.Sparse

open Function SimpleGraph Finset
open Erdos571.Flower
open scoped Classical

noncomputable section

namespace Lift

variable {V : Type} {G : SimpleGraph V} {l : ℕ} (P : Private G l)

/-! First separate the three sorts of vertices in the target. Every label is realized
at a known position of some word. The `role` field therefore forces equal realizations
to have the same sort, and even the same index within that sort. -/

abbrev Site (l : ℕ) := Bool ⊕ Bool ⊕ Fin l

def rootIx (l : ℕ) : Bool → Fin (l+4)
  | false => ixU l
  | true => ixV l

def siteIx (l : ℕ) : Site l → Fin (l+4) := Sum.elim (rootIx l) (Sum.elim (baseIx l) ixI)

lemma siteIx_injective : Injective (siteIx l) := by
  intro x y h
  rcases x with b | b | i <;> (try cases b) <;>
    rcases y with d | d | j <;> (try cases d) <;>
    simp_all [siteIx, rootIx, baseIx, ixU, ixV, ixA, ixB, ixI, Fin.ext_iff] <;> omega

abbrev Label := Bool ⊕ Vertex P ⊕ (↥P.paths × Fin l)

def site : Label P → Site l := Sum.map id (Sum.map (tag P) Prod.snd)

def read : Label P → V := Sum.elim (root P)
  (Sum.elim (value P) (fun r => r.1.1 (ixI r.2)))

lemma read_at (hn : P.paths.Nonempty) (x : Label P) :
    ∃ p : ↥P.paths, p.1 (siteIx l (site P x)) = read P x := by
  rcases x with b | a | ⟨p, i⟩
  · obtain ⟨p, hp⟩ := hn
    refine ⟨⟨p, hp⟩, ?_⟩
    cases b
    · exact P.src p hp
    · exact P.dst p hp
  · exact represents P a
  · exact ⟨p, rfl⟩

lemma vertex_ext {x y : Vertex P} (ht : tag P x = tag P y) (hv : value P x = value P y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl (Subtype.ext hv)
  · exact (Bool.false_ne_true ht).elim
  · exact (Bool.false_ne_true ht.symm).elim
  · exact congrArg Sum.inr (Subtype.ext hv)

lemma read_injective (hn : P.paths.Nonempty) : Injective (read P) := by
  intro x y eq
  obtain ⟨p, hp⟩ := read_at P hn x
  obtain ⟨q, hq⟩ := read_at P hn y
  have hs : site P x = site P y :=
    siteIx_injective (P.role _ p.2 _ q.2 _ _ (hp.trans (eq.trans hq.symm)))
  rcases x with b | a | ⟨s, i⟩ <;> rcases y with d | a' | ⟨t, j⟩ <;>
    simp [site] at hs ⊢
  · exact hs
  · exact vertex_ext P hs eq
  · subst j
    exact ⟨Subtype.ext (P.middle _ s.2 _ t.2 i eq), rfl⟩

/-! Read the part of a word between the base vertices, possibly in reverse order. -/

def turn {n : ℕ} : Bool → Fin n → Fin n
  | false => id
  | true => Fin.rev

lemma turn_injective {n : ℕ} (b : Bool) : Injective (turn (n := n) b) := by
  cases b
  · exact injective_id
  · exact Fin.rev_injective

def routeIx (k : Fin (l+2)) : Fin (l+4) := ⟨k.val+1, by omega⟩

lemma routeIx_zero (b : Bool) : routeIx (turn b (0 : Fin (l+2))) = baseIx l b := by
  cases b <;> simp [routeIx, turn, baseIx, ixA, ixB]

lemma routeIx_last (b : Bool) : routeIx (turn b (Fin.last (l+1))) = baseIx l (!b) := by
  cases b <;> simp [routeIx, turn, baseIx, ixA, ixB]

lemma routeIx_inner (b : Bool) (j : Fin l) :
    routeIx (turn b j.castSucc.succ) = ixI (turn b j) := by
  cases b with
  | false => rfl
  | true =>
    apply Fin.ext
    simp [routeIx, turn, Fin.rev_succ, Fin.rev_castSucc]

lemma route_step (p : ↥P.paths) (b : Bool) (k : Fin (l+1)) :
    G.Adj (p.1 (routeIx (turn b k.castSucc))) (p.1 (routeIx (turn b k.succ))) := by
  have forward (j : Fin (l+1)) : G.Adj (p.1 (routeIx j.castSucc)) (p.1 (routeIx j.succ)) :=
    P.steps _ p.2 ⟨j.val+1, by omega⟩
  cases b with
  | false => exact forward k
  | true => simpa only [turn, Fin.rev_castSucc, Fin.rev_succ] using (forward k.rev).symm

/-! Transfer a copy to labels, with a common orientation for all its edges. -/

variable {W : Type} {F : SimpleGraph W} (φ : F.Copy (aux P)) (c : W → Bool)

def word (e : F.edgeSet) : ↥P.paths := stored P (φ.mapEdgeSet e)

lemma word_injective : Injective (word P φ) := (stored_injective P).comp φ.mapEdgeSet.injective

lemma word_endpoints (e : F.edgeSet) :
    s(tip P (word P φ e) false, tip P (word P φ e) true) =
      s(φ (Ear.ends F c e).1, φ (Ear.ends F c e).2) := calc
  _ = Sym2.map φ e.1 := encode_stored P (φ.mapEdgeSet e)
  _ = _ := congrArg (Sym2.map φ) (Ear.ends_spec F c e).symm

lemma oriented_ends (hc : ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w) {b : Bool}
    (hb : ∀ w, tag P (φ w) = (b ^^ c w)) (e : F.edgeSet) :
    φ (Ear.ends F c e).1 = tip P (word P φ e) b ∧
    φ (Ear.ends F c e).2 = tip P (word P φ e) (!b) := by
  have ht : tag P (φ (Ear.ends F c e).1) = b := by
    rw [hb, (Ear.ends_colors F c hc e).1, Bool.xor_false]
  rcases Sym2.rel_iff.mp (Sym2.exact (word_endpoints P φ c e)) with h | h
  · have : b = false := by rw [← ht, ← h.1, tag_tip]
    rw [this]
    exact ⟨h.1.symm, h.2.symm⟩
  · have : b = true := by rw [← ht, ← h.2, tag_tip]
    rw [this]
    exact ⟨h.2.symm, h.1.symm⟩

def earLabel (b : Bool) : EarVert F l → Label P :=
  Sum.map (b ^^ ·) (Sum.map φ (Prod.map (word P φ) (turn b)))

lemma earLabel_injective (b : Bool) : Injective (earLabel P φ b) :=
  Sum.map_injective.mpr ⟨fun _ _ h => Bool.xor_right_inj.mp h, Sum.map_injective.mpr
    ⟨φ.injective, (word_injective P φ).prodMap (turn_injective b)⟩⟩

lemma read_route (hc : ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w) {b : Bool}
    (hb : ∀ w, tag P (φ w) = (b ^^ c w)) (e : F.edgeSet) (i : Fin (l+2)) :
    read P (earLabel P φ b (Ear.route F c e i)) = (word P φ e).1 (routeIx (turn b i)) := by
  have ht := oriented_ends P φ c hc hb e
  cases i using Fin.cases with
  | zero =>
    rw [Ear.route_zero, routeIx_zero]
    change value P (φ (Ear.ends F c e).1) = _
    rw [ht.1, value_tip]
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Ear.route_last, routeIx_last]
      change value P (φ (Ear.ends F c e).2) = _
      rw [ht.2, value_tip]
    | cast j =>
      rw [Ear.route_inner, routeIx_inner]
      rfl

include P φ in
lemma lift_copy (hc : ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w) (hconn : F.Connected) :
    EarGraph F c l ⊑ G := by
  let d (w : W) := tag P (φ w)
  have hd : ∀ ⦃v w⦄, F.Adj v w → d v ≠ d w := fun {_ _} h => tag_proper P (φ.toHom.map_adj h)
  obtain ⟨b, hb⟩ := exists_flip c d hc hd hconn
  obtain ⟨a⟩ := hconn.nonempty
  obtain ⟨p, _⟩ := represents P (φ a)
  let f := read P ∘ earLabel P φ b
  apply earGraph_contained_of_lift F c G f ((read_injective P ⟨_, p.2⟩).comp (earLabel_injective P φ b))
  · intro w
    change G.Adj (value P (φ w)) (root P (b ^^ c w))
    rw [← hb w]
    exact value_adj_root P (φ w)
  · intro e j
    change G.Adj (read P (earLabel P φ b _)) (read P (earLabel P φ b _))
    rw [read_route P φ c hc hb, read_route P φ c hc hb]
    exact route_step P (word P φ e) b j

end Lift

/-- A private family in an ear-free graph has at most as many words as an extremal
`F`-free graph on the endpoint images. -/
theorem Private.extremal_bound {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] (F : SimpleGraph W) (c : W → Bool)
    (hc : ∀ ⦃v w⦄, F.Adj v w → c v ≠ c w) (hconn : F.Connected) {l : ℕ}
    (P : Private G l) (hfree : (Erdos571.Flower.EarGraph F c l).Free G) :
    ∃ n : ℕ, n ≤ G.degree P.u + G.degree P.v ∧ P.paths.card ≤ extremalNumber n F := by
  have haux : F.Free (Lift.aux P) := fun ⟨φ⟩ => hfree (Lift.lift_copy P φ c hc hconn)
  refine ⟨Fintype.card (Lift.Vertex P), Lift.card_vertex_le P, (Lift.card_paths_le_edges P).trans ?_⟩
  exact card_edgeFinset_le_extremalNumber haux

end
end Erdos571.Sparse
