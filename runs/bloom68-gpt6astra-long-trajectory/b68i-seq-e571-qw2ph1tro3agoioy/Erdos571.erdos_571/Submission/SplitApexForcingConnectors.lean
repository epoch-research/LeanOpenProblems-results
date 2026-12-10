import Submission.SplitApexForcingTails
import Submission.SplitApexForcingDensity

/-! # Restoring whole physical connectors from packed rich fibres -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A safe whole-interior packing. The two own endpoints may belong to `Z`. -/
def SafePacking (ell Λ : ℕ) (x y : V) (Z : Finset V) : Prop :=
  ∃ p : Fin Λ → Path G ell,
    (∀ i, (p i).first = x ∧ (p i).last = y ∧ Disjoint (p i).interior Z) ∧
      Pairwise (fun i k => Disjoint (p i).interior (p k).interior)

@[simp] theorem interior_reverse {n : ℕ} (p : Path G n) : p.reverse.interior = p.interior := by
  simp only [Path.interior,Path.support_reverse,Path.reverse_first,Path.reverse_last]
  rw [pair_comm]

/-- Finite greedy selection from different physical endpoint fibres. Only the
previously committed entire interiors are added to the ledger. -/
theorem select_paths (a N S : ℕ) (P : Fin N → Path G (a+1) → Prop)
    (oracle : ∀ i, ∀ Z : Finset V, Z.card < S →
      ∃ p : Path G (a+1), P i p ∧ Disjoint p.interior Z)
    (Z : Finset V) (hbudget : Z.card+N*a < S) :
    ∃ p : Fin N → Path G (a+1),
      (∀ i, P i (p i) ∧ Disjoint (p i).interior Z) ∧
      Pairwise (fun i k => Disjoint (p i).interior (p k).interior) := by
  induction N generalizing Z with
  | zero =>
    refine ⟨Fin.elim0,?_,?_⟩ <;> intro i <;> exact i.elim0
  | succ N ih =>
    obtain ⟨q,hq,hqZ⟩ := oracle 0 Z (by omega)
    let Z' := Z ∪ q.interior
    have hZ' : Z'.card ≤ Z.card+a := by
      have hh := card_union_le Z q.interior
      rw [Path.card_interior q (by omega),Nat.add_sub_cancel] at hh
      exact hh
    obtain ⟨p,hp,hd⟩ := ih (fun i => P i.succ) (fun i => oracle i.succ) Z' (by nlinarith)
    have hdis (i : Fin N) : Disjoint q.interior (p i).interior :=
      ((hp i).2.mono_right subset_union_right).symm
    refine ⟨Fin.cons q p,?_,?_⟩
    · intro i; induction i using Fin.cases with
      | zero => exact ⟨hq,hqZ⟩
      | succ i => exact ⟨(hp i).1,(hp i).2.mono_right subset_union_left⟩
    · rw [pairwise_fin_succ_iff]
      exact ⟨fun i => (hdis i).symm,hdis,hd⟩

/-- A tail followed by a reversed restored path has exactly the intended
length and no hidden unequal-position collision. Its whole interior is
contained in the two recorded physical pieces. -/
theorem join_tail {h j : ℕ} (hh : 0 < h) (t : Path G h) (q : Path G j)
    (he : t.last = q.last) (hx : q.first ∉ t.support)
    (hd : Disjoint q.interior t.support) :
    ∃ r : Path G (h+j), r.first = t.first ∧ r.last = q.first ∧
      r.interior ⊆ tailSet t ∪ q.interior := by
  have hmeet : ∀ v ∈ t.support, v ∈ q.reverse.support → v = t.last := by
    intro v hvt hvq
    rw [Path.support_reverse] at hvq
    by_cases h0 : v = q.first
    · exact (hx (h0 ▸ hvt)).elim
    by_cases h1 : v = q.last
    · exact h1.trans he.symm
    · exact (Finset.disjoint_left.mp hd ((Path.mem_interior _ _).mpr
        ⟨(Path.mem_support _ _).mp hvq,h0,h1⟩) hvt).elim
  obtain ⟨r,hr0,hr1,hrS⟩ := concat_paths t q.reverse (by simpa using he) hmeet
  refine ⟨r,hr0,by simpa using hr1,?_⟩
  intro v hv
  obtain ⟨hvr,hv0,hv1⟩ := (Path.mem_interior _ _).mp hv
  have hvs : v ∈ t.support ∪ q.support := by
    rw [←Path.support_reverse q,←hrS]
    exact (Path.mem_support _ _).mpr hvr
  rcases mem_union.mp hvs with hvt | hvq
  · apply mem_union_left
    exact (mem_tailSet _ _).mpr ⟨hvt,by simpa only [hr0] using hv0⟩
  · by_cases hlast : v = q.last
    · apply mem_union_left
      rw [hlast,←he]
      exact last_mem_tailSet t hh
    · apply mem_union_right
      exact (Path.mem_interior _ _).mpr ⟨(Path.mem_support _ _).mp hvq,
        by simpa only [hr1,Path.reverse_last] using hv1,hlast⟩

end Erdos571.SplitApex.Forcing

namespace Erdos571.SplitApex.Rich.RichFamily
open Finset SimpleGraph OrientedTheta Forcing
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F : ℕ → ℕ} {a Δ R S A d : ℕ} (H : RichFamily G F a Δ R S A d)

theorem interior_nonzero (p : Path G (a+1)) (hp : p ∈ H.paths) (v : V) (hv : v ∈ p.interior) :
    H.colour v ≠ 0 := by
  obtain ⟨⟨i,rfl⟩,h0,_⟩ := (Path.mem_interior _ _).mp hv
  rw [H.roles p hp i]
  intro hi
  exact h0 (congrArg p hi)

theorem interior_disjoint_X (p : Path G (a+1)) (hp : p ∈ H.paths) :
    Disjoint p.interior H.X := by
  apply Finset.disjoint_left.mpr
  intro v hv hx
  exact H.interior_nonzero p hp v hv (H.X_colour v hx)

/-- Restore a specified list of incident tip fibres, avoiding the base ledger
and ALL stored tails before any connector is committed. -/
theorem restore_tips {h N Λ : ℕ} {x start : V} {Z : Finset V}
    (P : TailPack H start h N Z) (I : Fin Λ ↪ Fin N)
    (hx : ∀ i, x ∈ rightNeighbors G H.paths (P.path (I i)).last)
    (hbudget : Z.card+N*(h+1)+Λ*a < S) :
    ∃ q : Fin Λ → Path G (a+1),
      (∀ i, q i ∈ H.paths ∧ (q i).first = x ∧ (q i).last = (P.path (I i)).last ∧
        Disjoint (q i).interior (Z ∪ P.whole)) ∧
      Pairwise (fun i k => Disjoint (q i).interior (q k).interior) := by
  let prop (i : Fin Λ) (q : Path G (a+1)) :=
    q ∈ H.paths ∧ q.first = x ∧ q.last = (P.path (I i)).last
  have horacle (i : Fin Λ) (U : Finset V) (hU : U.card < S) :
      ∃ q, prop i q ∧ Disjoint q.interior U := by
    obtain ⟨p,hp,hpx⟩ := mem_image.mp (hx i)
    obtain ⟨hp,hpt⟩ := mem_filter.mp hp
    obtain ⟨q,hq,hq0,hq1,hqU⟩ := H.replace p hp U hU
    exact ⟨q,⟨hq,hq0.trans hpx,hq1.trans hpt⟩,hqU⟩
  have hbase : (Z ∪ P.whole).card+Λ*a < S := by
    have hh := card_union_le Z P.whole
    have hk := P.whole_card
    omega
  obtain ⟨q,hq,hd⟩ := select_paths a Λ S prop horacle (Z ∪ P.whole) hbase
  exact ⟨q,fun i => ⟨(hq i).1.1,(hq i).1.2.1,(hq i).1.2.2,(hq i).2⟩,hd⟩

/-- Every sufficiently popular endpoint has a WHOLE-interior packing of
length `h+j` connectors, safe against the base ledger and the entire `X`. -/
theorem tail_connectors {h N Λ : ℕ} (hh : 0 < h) {x start : V} {Z : Finset V}
    (P : TailPack H start h N Z) (hxX : x ∈ H.X)
    (hx : Λ ≤ (univ.filter (fun i => x ∈ rightNeighbors G H.paths (P.path i).last)).card)
    (hbudget : Z.card+N*(h+1)+Λ*a < S) :
    SafePacking (G := G) (h+(a+1)) Λ start x (Z ∪ H.X) := by
  let C := univ.filter (fun i => x ∈ rightNeighbors G H.paths (P.path i).last)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin Λ) (β := C)
    (by simpa only [Fintype.card_fin,Fintype.card_coe] using hx)
  let I := f.trans (Function.Embedding.subtype _)
  have hi (i) : x ∈ rightNeighbors G H.paths (P.path (I i)).last := (mem_filter.mp (f i).property).2
  obtain ⟨q,hq,hdq⟩ := H.restore_tips P I hi hbudget
  have hjoin (i : Fin Λ) : ∃ r : Path G (h+(a+1)),
      r.first = start ∧ r.last = x ∧ r.interior ⊆ tailSet (P.path (I i)) ∪ (q i).interior := by
    have hxnot : (q i).first ∉ (P.path (I i)).support := by
      rw [(hq i).2.1]
      intro hx
      exact P.nonzero (I i) x hx (H.X_colour x hxX)
    have hdis : Disjoint (q i).interior (P.path (I i)).support :=
      ((hq i).2.2.2.mono_right subset_union_right).mono_right (P.support_subset_whole (I i))
    obtain ⟨r,hr0,hr1,hrs⟩ := join_tail hh (P.path (I i)) (q i) (hq i).2.2.1.symm hxnot hdis
    exact ⟨r,hr0.trans (P.first (I i)),hr1.trans (hq i).2.1,hrs⟩
  choose r hr0 hr1 hrs using hjoin
  refine ⟨r,?_,?_⟩
  · intro i
    refine ⟨hr0 i,hr1 i,?_⟩
    have hTZ : Disjoint (tailSet (P.path (I i))) (Z ∪ H.X) := by
      apply disjoint_union_right.mpr
      refine ⟨P.avoids _,Finset.disjoint_left.mpr ?_⟩
      intro v hv hvX
      exact P.nonzero (I i) v (tailSet_subset _ hv) (H.X_colour v hvX)
    have hQZ : Disjoint (q i).interior (Z ∪ H.X) :=
      disjoint_union_right.mpr ⟨(hq i).2.2.2.mono_right subset_union_left,H.interior_disjoint_X _ (hq i).1⟩
    exact (disjoint_union_left.mpr ⟨hTZ,hQZ⟩).mono_left (hrs i)
  · intro i k hik
    have hTT := P.disjoint (fun he => hik (I.injective he))
    have hTQ : Disjoint (tailSet (P.path (I i))) (q k).interior :=
      (((hq k).2.2.2.mono_right subset_union_right).mono_right
        ((tailSet_subset _).trans (P.support_subset_whole (I i)))).symm
    have hQT : Disjoint (q i).interior (tailSet (P.path (I k))) :=
      ((hq i).2.2.2.mono_right subset_union_right).mono_right
        ((tailSet_subset _).trans (P.support_subset_whole (I k)))
    exact (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hTT,hTQ⟩,
      disjoint_union_right.mpr ⟨hQT,hdq hik⟩⟩).mono (hrs i) (hrs k)

/-- Terminal connectors need no tail, no padding, and no depth-`j` prefix
extension assertion. They come directly from the original packed fibre. -/
theorem terminal_connectors {Λ : ℕ} (x y : V) (hx : x ∈ rightNeighbors G H.paths y)
    (Z : Finset V) (hbudget : Z.card+Λ*a < S) :
    SafePacking (G := G) (a+1) Λ y x (Z ∪ H.X) := by
  obtain ⟨p,hp,hpx⟩ := mem_image.mp hx
  obtain ⟨hp,hpy⟩ := mem_filter.mp hp
  let prop (_i : Fin Λ) (q : Path G (a+1)) := q ∈ H.paths ∧ q.first = x ∧ q.last = y
  have horacle (i : Fin Λ) (U : Finset V) (hU : U.card < S) :
      ∃ q, prop i q ∧ Disjoint q.interior U := by
    obtain ⟨q,hq,hq0,hq1,hqU⟩ := H.replace p hp U hU
    exact ⟨q,⟨hq,hq0.trans hpx,hq1.trans hpy⟩,hqU⟩
  obtain ⟨q,hq,hd⟩ := select_paths a Λ S prop horacle Z hbudget
  refine ⟨fun i => (q i).reverse,?_,?_⟩
  · intro i
    refine ⟨by simpa using (hq i).1.2.2,by simpa using (hq i).1.2.1,?_⟩
    rw [interior_reverse]
    exact disjoint_union_right.mpr ⟨(hq i).2,H.interior_disjoint_X _ (hq i).1.1⟩
  · intro i k hik
    simpa only [interior_reverse] using hd hik

end Erdos571.SplitApex.Rich.RichFamily
