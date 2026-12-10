import Submission.EG184.BoundaryPair
import Submission.EG184.BoundaryExterior

/-! # Pooling the paired fibers

The sum of the endpoint and tag multiplicities at a light vertex is *exactly*
its original degree to the outside. Centers and endpoints belong to disjoint
sets, so the load bound on the entire support is a maximum rather than a sum.
-/

open SimpleGraph

namespace EG184.Boundary

variable {V : Type*}

/-- A length-two main segment, including its two actual original adjacencies. -/
structure Triple (G : SimpleGraph V) (L P : Finset V) (b : Segment V) : Prop where
  start_mem : b.start ∈ L
  finish_mem : b.finish ∈ L
  distinct : b.start ≠ b.finish
  center : ∃ y ∉ P, G.Adj b.start y ∧ G.Adj y b.finish ∧ b.walk.support = [b.start,y,b.finish]

theorem Triple.length_eq {G : SimpleGraph V} {L P : Finset V} {b : Segment V}
    (h : Triple G L P b) : b.walk.length = 2 := by
  obtain ⟨_, _, _, _, hh⟩ := h.center
  have hl := b.walk.length_support
  rw [hh] at hl; exact Nat.add_right_cancel hl.symm

private theorem bind_sum {A B I : Type*} (t : Finset I) (f : I → Multiset A) (g : A → Multiset B) :
    (∑ i ∈ t, f i).bind g = ∑ i ∈ t, (f i).bind g := Multiset.bind_assoc

private theorem tagEdges_sum {I : Type*} [Fintype I] (f : I → V) (a : I → Option V) :
    tagEdges f a = ∑ i, (residue (a i)).map (fun x ↦ s(x, f i)) := by
  rw [tagEdges, Multiset.filterMap_eq_bind]
  apply Multiset.bind_congr
  intro i _; cases a i <;> simp [residue]

variable [Fintype V]

open Classical in
private theorem sum_fiber {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) {L P : Finset V}
    (hLP : L ⊆ P) (f : Finset V → A) (h0 : f ∅ = 0) :
    ∑ y : ↥Lᶜ, f (fiber G L P y.val) = ∑ y ∈ Pᶜ, f (nb G y L) := by
  classical
  rw [Finset.sum_coe_sort Lᶜ (fun y ↦ f (fiber G L P y))]
  calc _ = ∑ y ∈ Lᶜ, if y ∉ P then f (nb G y L) else 0 := by
         apply Finset.sum_congr rfl; intro y _; by_cases hy : y ∈ P <;> simp [fiber, hy, h0]
       _ = _ := by
         rw [← Finset.sum_filter]; congr 1
         ext y; simp only [Finset.mem_filter, Finset.mem_compl]; exact and_iff_right_of_imp (mt (@hLP y))

open Classical in
private theorem count_fibers (G : SimpleGraph V) {L P : Finset V} (hLP : L ⊆ P) (v : V) :
    (∑ y : ↥Lᶜ, (fiber G L P y.val).val).count v = if v ∈ L then (nb G v Pᶜ).card else 0 := by
  classical
  rw [Multiset.count_sum', sum_fiber G hLP (fun F ↦ F.val.count v) (by simp)]
  simp only [Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val, nb, Finset.mem_filter]
  by_cases hv : v ∈ L
  · simp only [hv, true_and, if_true, Finset.card_filter]
    apply Finset.sum_congr rfl; intro y _; rw [G.adj_comm y v]
  · simp [hv]

open Classical in
/-- Certificates for all fibers together, independent of how the triples will
be colored. `countLedger` also allows tags and jobs to share one end budget. -/
structure Pool (G : SimpleGraph V) (L P : Finset V) (T : ℕ) where
  a : ↥Lᶜ → Option V
  m : Multiset (Segment V)
  tagged : ∀ y x, a y = some x → y.val ∉ P ∧ x ∈ L ∧ G.Adj y.val x
  triples : ∀ b ∈ m, Triple G L P b
  edgeLedger : (∑ y : ↥Lᶜ, (fiber G L P y.val).val.map (fun x ↦ s(x,y.val))) =
    tagEdges Subtype.val a + edges m
  sizeLedger : (tagList a).card + 2*m.card = ∑ y ∈ Pᶜ, (nb G y L).card
  countLedger : ∀ v, (tagList a).count v + (ends m).count v = if v ∈ L then (nb G v Pᶜ).card else 0
  load : ∀ v, (vertices m).count v ≤ T

open Classical in
noncomputable def pool (G : SimpleGraph V) (L P : Finset V) (T : ℕ) (hLP : L ⊆ P)
    (hlight : ∀ v ∈ L, (nb G v Pᶜ).card ≤ T) (hout : ∀ y ∉ P, (nb G y L).card ≤ T) :
    Pool G L P T := by
  classical
  let X := ↥Lᶜ
  let F (y : X) := fiber G L P y.val
  have notL (y : X) : y.val ∉ L := Finset.mem_compl.mp y.property
  let p (y : X) := pairFiber y.val (F y) (fun h ↦ notL y (mem_fiber.mp h).2.1)
  let a (y : X) := (p y).tag
  let m := ∑ y : X, (p y).segs
  have endEq : (∑ y : X, (F y).val) = tagList a + ends m := by
    have htag : tagList a = ∑ y, residue (a y) := Multiset.filterMap_eq_bind ..
    simp only [htag, m, ends, bind_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ ↦ (p y).ledger)
  have countEq (v : V) : (tagList a).count v + (ends m).count v =
      if v ∈ L then (nb G v Pᶜ).card else 0 := by
    rw [← Multiset.count_add, ← endEq]; exact count_fibers G hLP v
  have localCap (y : X) : (p y).segs.card ≤ T := by
    have eqn := congrArg Multiset.card (p y).ledger
    simp only [Multiset.card_add, card_ends, Finset.card_val] at eqn
    have hF : (F y).card ≤ T := by
      by_cases hy : y.val ∈ P
      · simp [F, fiber, hy]
      · simpa [F, fiber, hy] using hout y.val hy
    omega
  refine ⟨a, m, fun y x h ↦ mem_fiber.mp ((p y).tag_mem h), ?_, ?_, ?_, countEq, ?_⟩
  · intro b hb
    obtain ⟨y, _, hby⟩ := Multiset.mem_sum.mp hb
    obtain ⟨hs, ht⟩ := (p y).ends_mem hby
    obtain ⟨hy,hx,hxy⟩ := mem_fiber.mp hs
    obtain ⟨_,hz,hyz⟩ := mem_fiber.mp ht
    have hh := (p y).shape b hby
    refine ⟨hx,hz,?_,⟨y.val,hy,hxy.symm,hyz,hh⟩⟩
    have hd := b.simple.support_nodup
    rw [hh] at hd
    exact fun he ↦ hd.notMem (by simp [he])
  · rw [tagEdges_sum]
    simp only [m, edges, bind_sum]
    exact (Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ ↦ (p y).edgeLedger)).trans Finset.sum_add_distrib
  · have h := congrArg Multiset.card endEq
    simp only [Multiset.card_sum, Finset.card_val, Multiset.card_add, card_ends] at h
    exact h.symm.trans (sum_fiber G hLP Finset.card rfl)
  · intro v
    have vertexEq : vertices m = ends m + ∑ y : X, Multiset.replicate (p y).segs.card y.val := by
      simp only [m, vertices, ends, bind_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun y _ ↦ (p y).vertexLedger)
    rw [vertexEq, Multiset.count_add, Multiset.count_sum']
    simp only [Multiset.count_replicate]
    have hc := countEq v
    by_cases hv : v ∈ L
    · rw [if_pos hv] at hc
      have hz (y : X) : y.val ≠ v := fun h ↦ notL y (h ▸ hv)
      simpa [hz] using (show (ends m).count v ≤ T by have := hlight v hv; omega)
    · rw [if_neg hv] at hc
      let z : X := ⟨v,Finset.mem_compl.mpr hv⟩
      rw [Finset.sum_eq_single z (fun y _ hy ↦ if_neg (fun e ↦ hy (Subtype.ext e))) (by simp)]
      simp only [z, ↓reduceIte]
      rw [show (ends m).count v = 0 by omega, zero_add]; exact localCap z

end EG184.Boundary
