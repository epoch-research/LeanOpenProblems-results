import Submission.CkAux

/-! # The light-path proxy, on the two sets of ports -/

namespace Erdos571.CK

open SimpleGraph Finset
open scoped Classical

variable {P V : Type*} [DecidableEq V]

/-- Distinct surviving paths have distinct ordered pairs of ports. -/
def portPairEmb (Q : Finset P) (L R : P → V)
    (h : Set.InjOn (fun p => (L p, R p)) (Q : Set P)) :
    Q ↪ (↥(Q.image L) × ↥(Q.image R)) where
  toFun p := (⟨L p, mem_image_of_mem L p.prop⟩, ⟨R p, mem_image_of_mem R p.prop⟩)
  inj' p q hp := Subtype.ext (h p.prop q.prop
    (congrArg (fun (x : ↥(Q.image L) × ↥(Q.image R)) =>
      ((x.1 : V), (x.2 : V))) hp))

variable (Q : Finset P) (L R : P → V) (h : Set.InjOn (fun p => (L p, R p)) (Q : Set P))

@[simp] theorem portPairEmb_left_val (p : Q) : ((portPairEmb Q L R h p).1 : V) = L p := rfl
@[simp] theorem portPairEmb_right_val (p : Q) : ((portPairEmb Q L R h p).2 : V) = R p := rfl

/-- Keep the two tagged ports even when the ambient vertex type is the same. -/
def portProxy : SimpleGraph ((Q.image L : Finset V) ⊕ (Q.image R : Finset V)) :=
  CkAux.graph (portPairEmb Q L R h)

@[simp] theorem portProxy_adj_lr {a : Q.image L} {b : Q.image R} :
    (portProxy Q L R h).Adj (.inl a) (.inr b) ↔ ∃ p : Q, L p = a.val ∧ R p = b.val := by
  simp [portProxy, Prod.ext_iff, Subtype.ext_iff]

@[simp] theorem portProxy_adj_rl {a : Q.image L} {b : Q.image R} :
    (portProxy Q L R h).Adj (.inr b) (.inl a) ↔ ∃ p : Q, L p = a.val ∧ R p = b.val := by
  rw [adj_comm, portProxy_adj_lr]

/-- Each auxiliary edge has its canonical path label. -/
noncomputable def portProxy_edgeEquiv : (portProxy Q L R h).edgeSet ≃ Q :=
  (CkAux.edges (portPairEmb Q L R h)).symm

@[simp] theorem portProxy_edgeEquiv_ends (a : (portProxy Q L R h).edgeSet) :
    a.val = s(.inl (portPairEmb Q L R h (portProxy_edgeEquiv Q L R h a)).1,
      .inr (portPairEmb Q L R h (portProxy_edgeEquiv Q L R h a)).2) :=
  CkAux.edges_symm_eq _ a

@[simp] theorem portProxy_card_edges : (portProxy Q L R h).edgeFinset.card = Q.card := by
  rw [SimpleGraph.edgeFinset_card, Fintype.card_congr (portProxy_edgeEquiv Q L R h), Fintype.card_coe]

theorem portProxy_proper : ∀ {u v}, (portProxy Q L R h).Adj u v → u.isRight ≠ v.isRight := by
  rintro (a|a) (b|b) hab <;> simp_all [portProxy]

/-- If both ports are on anchor neighborhoods of size at most `D`, the proxy has
at most `2 * D` vertices regardless of the number of paths. -/
theorem portProxy_card_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} {D : ℕ} (hports : ∀ p ∈ Q, G.Adj x (L p) ∧ G.Adj y (R p))
    (hx : G.degree x ≤ D) (hy : G.degree y ≤ D) :
    Fintype.card ((Q.image L : Finset V) ⊕ (Q.image R : Finset V)) ≤ 2 * D := by
  have himg (f : P → V) (z : V) (hz : ∀ p ∈ Q, G.Adj z (f p)) :
      (Q.image f).card ≤ G.degree z := by
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr (hz p hp)
  have h₁ := himg L x (fun p hp ↦ (hports p hp).1)
  have h₂ := himg R y (fun p hp ↦ (hports p hp).2)
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

theorem portProxy_contains {W : Type*} (H : SimpleGraph W)
    (hQ : extremalNumber (Fintype.card (Q.image L : Finset V) +
      Fintype.card (Q.image R : Finset V)) H < Q.card) : H ⊑ portProxy Q L R h := by
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  simpa only [portProxy_card_edges, Fintype.card_sum] using hQ

end Erdos571.CK
