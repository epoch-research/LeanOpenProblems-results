import Submission.AlternatingReservoir8
import Submission.HeavyChainLift8

/-!
# Alternating reservoirs and a prescribed disjoint tail family

The tails are allowed to share their final branch vertices, but their other
vertices are injectively indexed. Fresh alternating junctions then give the
primitive certificate needed by `HeavyChainLift8`.
-/

namespace Erdos571.ReservoirTail8

open Function SimpleGraph
open PathConcatenation8 HeavyChainLift8

variable {U E V : Type*} {s r : ℕ}

lemma junction_cases (a : Junction (s+1) r) :
    (∃ i : Fin s, a.val = i.succ.castSucc) ∨
      (a.val = Fin.last (s+1) ∧ 0 < r) := by
  by_cases ha : a.val.val < s+1
  · left
    let i : Fin s := ⟨a.val.val - 1, by have hp := a.property.1; omega⟩
    refine ⟨i, Fin.ext ?_⟩
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hp := a.property.1
    dsimp [i]
    omega
  · right
    constructor
    · apply Fin.ext
      simp only [Fin.val_last]
      have hb := a.val.is_lt
      omega
    · exact a.property.2.resolve_left ha

lemma halfOpen_internal_injective (t : E → Sequence V r)
    (h : Injective (fun z : E × Fin r => t z.1 z.2.castSucc)) :
    Injective (fun z : E × Interior r => t z.1 z.2.val) := by
  rintro ⟨e,i⟩ ⟨d,l⟩ heq
  let i' : Fin r := ⟨i.val.val, i.property.2⟩
  let l' : Fin r := ⟨l.val.val, l.property.2⟩
  have h' : (e,i') = (d,l') := h heq
  obtain ⟨hed, hil⟩ := Prod.mk.inj h'
  refine Prod.ext hed (Subtype.ext (Fin.ext ?_))
  exact congrArg (fun z : Fin r => z.val) hil

/-- Middle junctions avoid a finite set containing the tails and old/anchor
vertices. This, together with injective half-open tails, is the full primitive
certificate, including the subtle last junction when the tail is nonempty. -/
theorem junctionTailCertificate_of_fresh_junctions
    [Fintype U] [DecidableEq V]
    (f : U ↪ V) (x y : V) (q : E → Fin (s+2) → V) (t : E → Sequence V r)
    (Z : Finset V)
    (hbranch : branchAnchors f x y ⊆ Z)
    (htZ : ∀ e i, t e i ∈ Z)
    (hqend : ∀ e, q e (Fin.last (s+1)) = t e 0)
    (hqinj : Injective (fun z : E × Fin s => q z.1 z.2.succ.castSucc))
    (hqZ : ∀ e (i : Fin s), q e i.succ.castSucc ∉ Z)
    (htinj : Injective (fun z : E × Fin r => t z.1 z.2.castSucc))
    (htavoid : ∀ e (i : Fin r), t e i.castSucc ∉ branchAnchors f x y) :
    JunctionTailCertificate f q t x y := by
  refine ⟨?_, halfOpen_internal_injective t htinj, ?_, ?_, ?_⟩
  · rintro ⟨e,a⟩ ⟨d,b⟩ heq
    change q e a.val = q d b.val at heq
    rcases junction_cases a with ⟨i,hi⟩ | ⟨ha,hr⟩ <;>
      rcases junction_cases b with ⟨l,hl⟩ | ⟨hb,hr'⟩
    · rw [hi,hl] at heq
      have h : (e,i) = (d,l) := hqinj heq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact Prod.ext rfl (Subtype.ext (hi.trans hl.symm))
    · rw [hi,hb,hqend] at heq
      exact False.elim (hqZ e i (heq.symm ▸ htZ d 0))
    · rw [ha,hl,hqend] at heq
      exact False.elim (hqZ d l (heq ▸ htZ e 0))
    · rw [ha,hb,hqend,hqend] at heq
      let z : Fin r := ⟨0,hr⟩
      have h : (e,z) = (d,z) := htinj heq
      exact Prod.ext (congrArg (fun z : E × Fin r => z.1) h) (Subtype.ext (ha.trans hb.symm))
  · intro e d a b heq
    rcases junction_cases a with ⟨i,hi⟩ | ⟨ha,hr⟩
    · rw [hi] at heq
      exact hqZ e i (heq.symm ▸ htZ d b.val)
    · rw [ha,hqend] at heq
      let z : Fin r := ⟨0,hr⟩
      let b' : Fin r := ⟨b.val.val,b.property.2⟩
      have h : (e,z) = (d,b') := htinj heq
      have hval := congrArg (fun c : E × Fin r => c.2.val) h
      have hbpos := b.property.1
      dsimp [z,b'] at hval
      omega
  · intro e a hmem
    rcases junction_cases a with ⟨i,hi⟩ | ⟨ha,hr⟩
    · rw [hi] at hmem
      exact hqZ e i (hbranch hmem)
    · rw [ha,hqend] at hmem
      exact htavoid e ⟨0,hr⟩ hmem
  · intro e b hmem
    exact htavoid e ⟨b.val.val,b.property.2⟩ hmem

/-- Complete-reservoir selection, with the certificate already in the form
consumed by the actual anchored-subdivision lifting theorem. -/
theorem exists_alternating_junctions_with_certificate
    [Fintype U] [Fintype E] [DecidableEq V]
    (f : U ↪ V) (x y : V) (X Y Z : Finset V) (hXY : Disjoint X Y)
    (R : V → V → Prop) (hRsymm : Std.Symm R)
    (hcomplete : ∀ x ∈ X, ∀ y ∈ Y, R x y)
    (a : E → V) (t : E → Sequence V r)
    (ha : ∀ e, (AlternatingReservoir8.side s 0 = 1 → a e ∈ X) ∧
      (AlternatingReservoir8.side s 0 = 0 → a e ∈ Y))
    (htY : ∀ e, t e 0 ∈ Y)
    (hbranch : branchAnchors f x y ⊆ Z)
    (htZ : ∀ e i, t e i ∈ Z)
    (htinj : Injective (fun z : E × Fin r => t z.1 z.2.castSucc))
    (htavoid : ∀ e (i : Fin r), t e i.castSucc ∉ branchAnchors f x y)
    (hX : Fintype.card E * s + Z.card ≤ X.card)
    (hY : Fintype.card E * s + Z.card ≤ Y.card) :
    ∃ q : E → Fin (s+2) → V,
      (∀ e, q e 0 = a e) ∧
      (∀ e, q e (Fin.last (s+1)) = t e 0) ∧
      JunctionTailCertificate f q t x y ∧
      ∀ e (i : Fin (s+1)), R (q e i.castSucc) (q e i.succ) := by
  obtain ⟨q,hq0,hqend,hqinj,hqZ,_,hqstep⟩ :=
    AlternatingReservoir8.exists_alternating_sequences X Y Z hXY R hRsymm
      hcomplete a (fun e => t e 0) ha htY hX hY
  exact ⟨q,hq0,hqend,
    junctionTailCertificate_of_fresh_junctions f x y q t Z hbranch htZ hqend
      hqinj hqZ htinj htavoid,hqstep⟩

section ActualGraph

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq V]

open scoped Classical in
/-- Actual anchored-subdivision containment from two complete reservoirs,
a disjoint half-open tail family, and the ability to avoid bounded sets on
heavy links. The output is not an abstract chain or a conditional copy. -/
theorem isContained_of_alternating_reservoirs
    (F : SimpleGraph (A ⊕ B)) (G : SimpleGraph V) (f : (A ⊕ B) ↪ V)
    (x y : V) (X Y Z : Finset V) (hXY : Disjoint X Y)
    (R : V → V → Prop) (hRsymm : Std.Symm R)
    (hcomplete : ∀ u ∈ X, ∀ v ∈ Y, R u v)
    (t : AnchoredPaths.Edge F → Sequence V r) (s j k : ℕ)
    (hj : 0 < j) (hk : (s+1)*j+r = k+1)
    (hxy : x ≠ y) (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (ha : ∀ e : AnchoredPaths.Edge F,
      (AlternatingReservoir8.side s 0 = 1 → f (.inl e.val.1) ∈ X) ∧
      (AlternatingReservoir8.side s 0 = 0 → f (.inl e.val.1) ∈ Y))
    (htY : ∀ e, t e 0 ∈ Y)
    (htend : ∀ e, t e (Fin.last r) = f (.inr e.val.2))
    (htstep : ∀ e (i : Fin r), G.Adj (t e i.castSucc) (t e i.succ))
    (hbranch : branchAnchors f x y ⊆ Z)
    (htZ : ∀ e i, t e i ∈ Z)
    (htinj : Injective (fun z : AnchoredPaths.Edge F × Fin r => t z.1 z.2.castSucc))
    (htavoid : ∀ e (i : Fin r), t e i.castSucc ∉ branchAnchors f x y)
    (hX : Fintype.card (AnchoredPaths.Edge F) * s + Z.card ≤ X.card)
    (hY : Fintype.card (AnchoredPaths.Edge F) * s + Z.card ≤ Y.card)
    (havoid : ∀ u v, R u v → ∀ S : Finset V,
      S.card ≤ cardinalityBudget (A ⊕ B) (AnchoredPaths.Edge F) (s+1) j r →
      ∃ p : Sequence V j, Injective p ∧ p 0 = u ∧ p (Fin.last j) = v ∧
        (∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) ∧
        ∀ i : Interior j, p i.val ∉ S) :
    AnchoredPaths.graph F k ⊑ G := by
  classical
  obtain ⟨q,hq0,hqend,hcert,hqstep⟩ :=
    exists_alternating_junctions_with_certificate f x y X Y Z hXY R hRsymm
      hcomplete (fun e : AnchoredPaths.Edge F => f (.inl e.val.1)) t ha htY
      hbranch htZ htinj htavoid hX hY
  apply isContained_of_avoiding_links_card F G f x y q t j k (by omega) hj hk
    hxy h_old_anchor h_left h_right hq0 (fun e => (hqend e).symm)
    htend htstep hcert
  intro z S hS
  obtain ⟨p,hpi,hp0,hpj,hps,hpav⟩ := havoid _ _ (hqstep z.1 z.2) S hS
  exact ⟨p,⟨hpi,hp0,hpj,hps⟩,hpav⟩

end ActualGraph

section TailForbidden

variable [Fintype U] [Fintype E] [DecidableEq V]

/-- All tail vertices, old branches and anchors. It is an adequate initial
forbidden set for selecting the alternating junctions. -/
def tailForbidden (f : U ↪ V) (t : E → Sequence V r) (x y : V) : Finset V :=
  branchAnchors f x y ∪ Finset.univ.image (fun z : E × Fin (r+1) => t z.1 z.2)

lemma branchAnchors_subset_tailForbidden (f : U ↪ V) (t : E → Sequence V r) (x y : V) :
    branchAnchors f x y ⊆ tailForbidden f t x y := Finset.subset_union_left

lemma tail_mem_tailForbidden (f : U ↪ V) (t : E → Sequence V r) (x y : V)
    (e : E) (i : Fin (r+1)) : t e i ∈ tailForbidden f t x y := by
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(e,i), Finset.mem_univ _, rfl⟩

lemma tailForbidden_card_le (f : U ↪ V) (t : E → Sequence V r) (x y : V) :
    (tailForbidden f t x y).card ≤ Fintype.card U + 2 + Fintype.card E * (r+1) := by
  calc
    (tailForbidden f t x y).card ≤ (branchAnchors f x y).card +
        (Finset.univ.image (fun z : E × Fin (r+1) => t z.1 z.2)).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card U + 2 + Fintype.card E * (r+1) :=
      Nat.add_le_add (branchAnchors_card_le f x y)
        (Finset.card_image_le.trans (by simp))

end TailForbidden

section OneLink

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq V]

open scoped Classical in
/-- The important one-heavy-link case `ell = j+r` needs NO unused reservoir
vertices: the only junction is the initial vertex of the fixed tail. -/
theorem isContained_of_one_link_and_tails
    (F : SimpleGraph (A ⊕ B)) (G : SimpleGraph V) (f : (A ⊕ B) ↪ V)
    (x y : V) (t : AnchoredPaths.Edge F → Sequence V r) (j k : ℕ)
    (hj : 0 < j) (hk : j+r = k+1)
    (hxy : x ≠ y) (h_old_anchor : ∀ v, f v ≠ x ∧ f v ≠ y)
    (h_left : ∀ a, G.Adj (f (.inl a)) x)
    (h_right : ∀ b, G.Adj (f (.inr b)) y)
    (htend : ∀ e, t e (Fin.last r) = f (.inr e.val.2))
    (htstep : ∀ e (i : Fin r), G.Adj (t e i.castSucc) (t e i.succ))
    (htinj : Injective (fun z : AnchoredPaths.Edge F × Fin r => t z.1 z.2.castSucc))
    (htavoid : ∀ e (i : Fin r), t e i.castSucc ∉ branchAnchors f x y)
    (havoid : ∀ (e : AnchoredPaths.Edge F) (S : Finset V),
      S.card ≤ cardinalityBudget (A ⊕ B) (AnchoredPaths.Edge F) 1 j r →
      ∃ p : Sequence V j, Injective p ∧ p 0 = f (.inl e.val.1) ∧
        p (Fin.last j) = t e 0 ∧
        (∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) ∧
        ∀ i : Interior j, p i.val ∉ S) :
    AnchoredPaths.graph F k ⊑ G := by
  classical
  let q : AnchoredPaths.Edge F → Fin 2 → V :=
    AlternatingReservoir8.sequence (fun e => f (.inl e.val.1)) (fun e => t e 0)
      (fun z => Fin.elim0 z.2)
  have hq0 : ∀ e, q e 0 = f (.inl e.val.1) := by intro e; simp [q]
  have hqend : ∀ e, q e (Fin.last 1) = t e 0 := by
    intro e
    exact AlternatingReservoir8.sequence_last _ _ _ e
  have hqinj : Injective (fun z : AnchoredPaths.Edge F × Fin 0 =>
      q z.1 z.2.succ.castSucc) := by
    intro z
    exact Fin.elim0 z.2
  have hqZ : ∀ e (i : Fin 0), q e i.succ.castSucc ∉ tailForbidden f t x y :=
    fun _ i => Fin.elim0 i
  have hcert : JunctionTailCertificate f q t x y :=
    junctionTailCertificate_of_fresh_junctions f x y q t (tailForbidden f t x y)
      (branchAnchors_subset_tailForbidden f t x y) (tail_mem_tailForbidden f t x y)
      hqend hqinj hqZ htinj htavoid
  apply isContained_of_avoiding_links_card F G f x y q t j k (by decide) hj
    (by simpa only [one_mul] using hk) hxy h_old_anchor h_left h_right hq0
    (fun e => (hqend e).symm) htend htstep hcert
  rintro ⟨e,i⟩ S hS
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  obtain ⟨p,hpi,hp0,hpj,hps,hpav⟩ := havoid e S hS
  refine ⟨p,⟨hpi,?_,?_,hps⟩,hpav⟩
  · exact hp0
  · exact hpj

end OneLink

end Erdos571.ReservoirTail8
