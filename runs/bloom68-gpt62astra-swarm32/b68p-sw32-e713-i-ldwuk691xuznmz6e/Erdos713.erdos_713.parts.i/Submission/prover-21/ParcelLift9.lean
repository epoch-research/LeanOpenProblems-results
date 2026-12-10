import Submission.BundleExtraction
import Submission.PortGraph29
import Submission.WClosed
import Submission.WPattern

/-! # Lifting open/closed W-configurations through true common-neighbor parcels

Two point roles may represent the same root. In that case the `2*s` vertices of
its parcel supply two whole disjoint `s`-port bands. All anchor and marker
vertices can then be chosen from common neighborhoods, disjointly from all
ports and line labels.
-/

open SimpleGraph Function Finset Fintype
open scoped Classical

namespace Erdos713.ParcelLift

variable {V P L : Type*} [Fintype V] [Fintype P] [Fintype L] {m : ℕ}

/-- Finish an injective port/line placement when every port group has a large
common neighborhood and lies within each of the assigned line neighborhoods. -/
theorem complete (G : SimpleGraph V) (inc : P → L → Prop) (slot : P → L → Fin m)
    (S : P → Finset V) (e : (P × (Bool × Fin m) ⊕ L) ↪ V)
    (ports : ∀ p i, e (.inl (p,i)) ∈ S p)
    (lines : ∀ p l, inc p l → e (.inr l) ∈ Bundles.common G (S p))
    (room : ∀ p, Fintype.card (PortGraph.Vert P L m) ≤ (Bundles.common G (S p)).card) :
    PortGraph.graph inc slot ⊑ G := by
  classical
  let A := P × (Bool × Fin m) ⊕ L
  let B := P ⊕ P × (Fin m × Fin m × Fin 5)
  let own : B → P := Sum.elim id Prod.fst
  let occupied : Finset V := univ.map e
  let pool (b : B) := Bundles.common G (S (own b)) \ occupied
  have hcard : Fintype.card (PortGraph.Vert P L m) = Fintype.card A + Fintype.card B := by
    simp only [A, B, PortGraph.Vert, ClanLift.Labels, Fintype.card_sum]
    omega
  have hocc : occupied.card = Fintype.card A := by simp [occupied, A]
  obtain ⟨extra, hextra⟩ := ClanLift.choose_distinct pool (by
    intro b
    have hc := room (own b)
    rw [hcard] at hc
    have hsplit : (Bundles.common G (S (own b))).card ≤ (pool b).card + occupied.card :=
      card_le_card_sdiff_add_card
    omega)
  let g : (A ⊕ B) ↪ V := ⟨Sum.elim e extra, e.injective.sumElim extra.injective (by
    intro a b h
    exact (mem_sdiff.mp (hextra b)).2 (h ▸ mem_map_of_mem e (mem_univ a)))⟩
  let f : PortGraph.Vert P L m ↪ V :=
    (Equiv.sumAssoc (P × (Bool × Fin m)) L B).symm.toEmbedding.trans g
  have hAdj (b : B) (i : Bool × Fin m) : G.Adj (extra b) (e (.inl (own b,i))) :=
    (Bundles.mem_common.mp (mem_sdiff.mp (hextra b)).1 _ (ports _ _)).symm
  apply PortGraph.contained inc slot G f
  · exact fun p b i ↦ hAdj (.inl p) (b,i)
  · exact fun p l h ↦ (Bundles.mem_common.mp (lines p l h) _ (ports p (true,slot p l))).symm
  · exact fun p i j k ↦ hAdj (.inr (p,i,j,k)) (true,i)
  · exact fun p i j k ↦ hAdj (.inr (p,i,j,k)) (false,j)

variable {M : ℕ}

/-- Place two disjoint bands for terminal pairs which closed at their common root. -/
theorem pack_contained (G : SimpleGraph V) (inc : WClosed.Point M → WClosed.Line M → Prop)
    (slot : WClosed.Point M → WClosed.Line M → Fin m) {X : Type*} (D : X → V → Prop)
    (E : WClosed.Pack inc D) (S : X → Finset V)
    (cap : ∀ p, 2 * (2*m) ≤ (S (E.point p)).card)
    (sep : ∀ p q, E.point p ≠ E.point q → Disjoint (S (E.point p)) (S (E.point q)))
    (apart : ∀ p l, E.line l ∉ S (E.point p))
    (lineCov : ∀ p l, inc p l → E.line l ∈ Bundles.common G (S (E.point p)))
    (room : ∀ p, Fintype.card (PortGraph.Vert (WClosed.Point M) (WClosed.Line M) m) ≤
      (Bundles.common G (S (E.point p))).card) : PortGraph.graph inc slot ⊑ G := by
  obtain ⟨e, he, hl⟩ := E.exists_disjointRoles (2*m) S cap sep apart
  let b : (WClosed.Point M × (Bool × Fin m)) ↪ (WClosed.Point M × Fin (2*m)) :=
    (Function.Embedding.refl _).prodMap (WClosed.bandEmbedding m)
  let src := (b.sumMap (Function.Embedding.refl (WClosed.Line M))).trans e
  apply complete G inc slot (S ∘ E.point) src
  · exact fun p i ↦ he (p, WClosed.bandEmbedding m i)
  · intro p l h
    change e (.inr l) ∈ _
    rw [hl]
    exact lineCov p l h
  · exact room

/-- The concrete finite wrapper expected by `Packing.exists_clean_edges` and the
positive-density open/closed pack theorem. It doesn't need a minimum-degree
hypothesis, nor disjointness across the two original ambient vertex sorts. -/
theorem from_clean (G : SimpleGraph V) {T : V → Finset V} {t : ℕ}
    (P : Bundles.Packing T t) (R : Finset V) (D : Finset (V × V))
    (hm : 3 ≤ m) (ht : 2 * (2*m) ≤ t)
    (hD : ∀ ax ∈ D, ax ∈ P.edges G ∧ P.parcel ax.1 ⊆ R ∧ ax.2 ∉ R ∧
      Fintype.card (PortGraph.Vert (WPattern.Point M) (WPattern.Line M) m) ≤
        (Bundles.common G (P.parcel ax.1)).card)
    (E : WClosed.Pack (@WPattern.Inc M) (fun i x ↦ (i,x) ∈ D)) :
    PortGraph.graph (@WPattern.Inc M) (WPattern.slot hm) ⊑ G := by
  have support (p : WPattern.Point M) : ∃ l, (E.point p,E.line l) ∈ D := by
    obtain ⟨a,ha⟩ := WPattern.point_supported p
    exact ⟨.inl a,E.map_inc _ _ ha⟩
  have info (p : WPattern.Point M) : E.point p ∈ P.roots ∧ P.parcel (E.point p) ⊆ R ∧
      Fintype.card (PortGraph.Vert (WPattern.Point M) (WPattern.Line M) m) ≤
        (Bundles.common G (P.parcel (E.point p))).card := by
    obtain ⟨l,hl⟩ := support p
    obtain ⟨he,hR,_,hc⟩ := hD _ hl
    exact ⟨(P.mem_edges.mp he).1, hR, hc⟩
  apply pack_contained G _ _ _ E P.parcel
  · intro p
    exact ht.trans_eq (P.parcel_good (info p).1).2.2.symm
  · intro p q hpq
    exact P.parcel_pairwise (info p).1 (info q).1 hpq
  · intro p l h
    obtain ⟨q,hql⟩ := WPattern.line_supported l
    exact (hD _ (E.map_inc q l hql)).2.2.1 ((info p).2.1 h)
  · exact fun p l h ↦ (P.mem_edges.mp (hD _ (E.map_inc p l h)).1).2
  · exact fun p ↦ (info p).2.2

end Erdos713.ParcelLift

#print axioms Erdos713.ParcelLift.from_clean
