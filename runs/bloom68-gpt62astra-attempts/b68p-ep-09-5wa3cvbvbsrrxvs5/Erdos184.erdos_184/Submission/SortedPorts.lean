import Submission.EvenCore
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Sort

/-! ## Orienting paired ports
A block is a pair of consecutive neighbors in the fixed physical order. In the
incidence graph (blocks versus original edges) both sides have degree two.
A perfect matching is exactly the choice of one outgoing edge at every block,
using each original edge once. We rotate the *blocks*, not the physical labels.
-/
namespace SortedTurn
open SimpleGraph E184Research Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The indicator at a turn, from the previous neighbor `a` to the next neighbor `b`. -/
def fall [LinearOrder V] (a b : V) : ℕ := if b < a then 1 else 0

/-- An orientation of every edge and a bijective choice of its continuation. -/
structure Routing (G : SimpleGraph V) where
  arc : G.edgeSet → G.Dart
  edge_eq : ∀ e, (arc e).edge = e.val
  succ : Equiv.Perm G.edgeSet
  joins : ∀ e, (arc e).snd = (arc (succ e)).fst

def Routing.weight [LinearOrder V] (R : Routing G) : ℕ :=
  ∑ e, fall (R.arc e).fst (R.arc (R.succ e)).snd

private def edgeOf {B : Type*} (ports : B × Fin 2 ≃ G.Dart) (p : B × Fin 2) : G.edgeSet :=
  ⟨(ports p).edge, (ports p).edge_mem⟩

private theorem match_ports {B : Type*} [Fintype B] (ports : B × Fin 2 ≃ G.Dart) :
    ∃ (out : B ≃ G.edgeSet) (pick : B → Fin 2),
      ∀ b, edgeOf ports (b, pick b) = out b := by
  classical
  let f := edgeOf ports
  let t (b : B) := univ.image (fun k : Fin 2 ↦ f (b,k))
  have hf (e : G.edgeSet) : (univ.filter (fun p ↦ f p = e)).card = 2 := by
    refine Eq.trans ?_ (G.dart_edge_fiber_card e.val e.property)
    apply card_equiv ports
    intro p
    simp [f, edgeOf, Subtype.ext_iff]
  have hall (s : Finset B) : s.card ≤ (s.biUnion t).card := by
    have hh := card_le_mul_card_image_of_maps_to (s := s ×ˢ (univ : Finset (Fin 2)))
      (t := s.biUnion t) (f := f) (fun p hp ↦ mem_biUnion.mpr
        ⟨p.1, (mem_product.mp hp).1, mem_image_of_mem _ (mem_univ p.2)⟩) 2
      (fun e _ ↦ (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hf e).le)
    simp only [card_product, card_univ, Fintype.card_fin] at hh
    omega
  obtain ⟨g, hg, hgmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have hc := Fintype.card_congr ports
  rw [Fintype.card_prod, Fintype.card_fin, G.dart_card_eq_twice_card_edges, edgeFinset_card] at hc
  let out := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hg, by omega⟩)
  have h (b : B) : ∃ k : Fin 2, f (b,k) = out b := by simpa [t, out] using hgmem b
  exact ⟨out, fun b ↦ (h b).choose, fun b ↦ (h b).choose_spec⟩

/-- The inverse port at the head is the *other* port of its block. In particular
landing at a block is bijective too. -/
private theorem orient_ports {B : Type*} [Fintype B] (ports : B × Fin 2 ≃ G.Dart) :
    ∃ (tail head : G.edgeSet ≃ B) (o i : G.edgeSet → Fin 2) (arc : G.edgeSet → G.Dart),
      (∀ e, (arc e).edge = e.val) ∧ (∀ e, ports (tail e, o e) = arc e) ∧
      (∀ e, ports (head e, i e) = (arc e).symm) := by
  classical
  obtain ⟨out, pick, hout⟩ := match_ports ports
  let arc (e : G.edgeSet) := ports (out.symm e, pick (out.symm e))
  have hedge (e : G.edgeSet) : (arc e).edge = e.val := by
    exact congrArg Subtype.val ((hout (out.symm e)).trans (out.apply_symm_apply e))
  let land (e : G.edgeSet) := ports.symm (arc e).symm
  have hland (e : G.edgeSet) : ports (land e) = (arc e).symm := ports.apply_symm_apply _
  have hother (e : G.edgeSet) : (land e).2 ≠ pick (land e).1 := by
    intro h
    have hd : ports ((land e).1, pick (land e).1) = (arc e).symm := h ▸ hland e
    have he : out (land e).1 = e := by
      rw [← hout]; exact Subtype.ext ((congrArg Dart.edge hd).trans ((arc e).edge_symm.trans (hedge e)))
    have hb := out.symm_apply_eq.mpr he.symm
    rw [← hb] at hd
    exact (arc e).symm_ne hd.symm
  have hinj : Function.Injective (fun e ↦ (land e).1) := by
    intro e e' h
    have h₁ := hother e
    have h₂ := hother e'
    change (land e).1 = (land e').1 at h
    rw [← h] at h₂
    have hk : (land e).2 = (land e').2 := by omega
    have hd := (ports.symm.injective (Prod.ext h hk : land e = land e'))
    exact Subtype.ext (by simpa only [Dart.edge_symm, hedge] using congrArg Dart.edge hd)
  let head := Equiv.ofBijective (fun e ↦ (land e).1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_congr out.symm⟩)
  exact ⟨out.symm, head, _, _, arc, hedge, fun _ ↦ rfl, hland⟩

private abbrev Blocks (d : V → ℕ) := Σ v, Fin (d v)

private def dartEquiv (G : SimpleGraph V) : (Σ v, G.neighborSet v) ≃ G.Dart where
  toFun p := ⟨(p.1,p.2.val), p.2.property⟩
  invFun a := ⟨a.fst, a.snd, a.adj⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sortedPorts [LinearOrder V] (d : V → ℕ)
    (hd : ∀ v, Fintype.card (G.neighborSet v) = d v * 2) : Blocks d × Fin 2 ≃ G.Dart :=
  (Equiv.sigmaProdDistrib _ _).trans ((Equiv.sigmaCongrRight fun v ↦
    finProdFinEquiv.trans (Fintype.orderIsoFinOfCardEq (G.neighborSet v) (hd v)).toEquiv).trans
    (dartEquiv G))

private theorem block_lt [LinearOrder V] (d : V → ℕ) (hd : ∀ v, Fintype.card (G.neighborSet v) = d v * 2)
    {v : V} {a b : Fin (d v)} (h : a < b) (i j : Fin 2) :
    (sortedPorts d hd (⟨v,a⟩,i)).snd < (sortedPorts d hd (⟨v,b⟩,j)).snd := by
  apply (Fintype.orderIsoFinOfCardEq (G.neighborSet v) (hd v)).strictMono
  change i.val + 2 * a.val < j.val + 2 * b.val
  change a.val < b.val at h
  omega

private theorem rotate_lt {n : ℕ} (j : Fin n) (hn : j.val + 1 ≠ n) : j < finRotate n j := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    apply (lt_finRotate_iff_ne_last j).mpr
    rintro rfl; exact hn rfl

omit [Fintype V] in
private theorem last_unique {d : V → ℕ} {a b : Blocks d} (h : a.1 = b.1)
    (ha : a.2.val + 1 = d a.1) (hb : b.2.val + 1 = d b.1) : a = b := by
  rcases a with ⟨v,j⟩; rcases b with ⟨w,k⟩
  dsimp at h ha hb; subst w
  exact congrArg (Sigma.mk v) (Fin.ext (by omega) : j = k)

/-- For every fixed total order, initialize with at most one descending turn per
nonisolated vertex. A zero degree gives zero blocks and requires no special routing. -/
theorem exists_sorted_routing [LinearOrder V] (G : SimpleGraph V) (he : EvenDegrees G) :
    ∃ R : Routing G, R.weight ≤ G.support.ncard := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : V → ℕ, ∀ v, Fintype.card (G.neighborSet v) = d v * 2 := by
    choose d hd using he
    exact ⟨d, fun v ↦ by rw [Set.fintypeCard_eq_ncard, hd v]; omega⟩
  let ports := sortedPorts d hd
  let rot : Equiv.Perm (Blocks d) := Equiv.sigmaCongrRight fun v ↦ finRotate (d v)
  obtain ⟨tail, head, o, i, arc, hE, ho, hi⟩ := orient_ports ports
  let σ := head.trans (rot.trans tail.symm)
  have htail (e) : tail (σ e) = rot (head e) := tail.apply_symm_apply _
  have hout (e) : (arc (σ e)) = ports (rot (head e), o (σ e)) := by rw [← ho, htail]
  have hin (e) : (arc e).fst = (ports (head e, i e)).snd := congrArg (fun a : G.Dart ↦ a.snd) (hi e).symm
  let R : Routing G := ⟨arc, hE, σ, fun e ↦ by
    rw [hout, ← show ((arc e).symm).fst = (arc e).snd from rfl, ← hi]; rfl⟩
  refine ⟨R, ?_⟩
  change (∑ e, fall (arc e).fst (arc (σ e)).snd) ≤ _
  simp only [fall, sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card']
  let bad := univ.filter fun e ↦ (arc (σ e)).snd < (arc e).fst
  have lastBlock (e) (he : e ∈ bad) : (head e).2.val + 1 = d (head e).1 := by
    have hh := (mem_filter.mp he).2
    rw [hout, hin] at hh
    rcases h : head e with ⟨v,j⟩
    rw [h] at hh
    by_contra hn
    exact (block_lt d hd (rotate_lt j hn) (i e) (o (σ e))).not_gt hh
  apply card_le_card_of_injOn (fun e ↦ (head e).1)
  · intro e _
    exact Set.mem_toFinset.mpr (show (head e).1 ∈ G.support from
      (ports (head e, i e)).adj.mem_support_left)
  · intro a ha b hb hab
    apply head.injective
    exact last_unique hab (lastBlock a ha) (lastBlock b hb)

/-- Sending a descending turn to its middle vertex is injective: the only
block that can descend is the last block at that vertex. -/
theorem exists_sorted_routing_local [LinearOrder V] (G : SimpleGraph V) (he : EvenDegrees G) :
    ∃ R : Routing G, Set.InjOn (fun e ↦ (R.arc e).snd)
      {e | (R.arc (R.succ e)).snd < (R.arc e).fst} := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : V → ℕ, ∀ v, Fintype.card (G.neighborSet v) = d v * 2 := by
    choose d hd using he
    exact ⟨d, fun v ↦ by rw [Set.fintypeCard_eq_ncard, hd v]; omega⟩
  let ports := sortedPorts d hd
  let rot : Equiv.Perm (Blocks d) := Equiv.sigmaCongrRight fun v ↦ finRotate (d v)
  obtain ⟨tail, head, o, i, arc, hE, ho, hi⟩ := orient_ports ports
  let σ := head.trans (rot.trans tail.symm)
  have htail (e) : tail (σ e) = rot (head e) := tail.apply_symm_apply _
  have hout (e) : (arc (σ e)) = ports (rot (head e), o (σ e)) := by rw [← ho, htail]
  have hin (e) : (arc e).fst = (ports (head e, i e)).snd := congrArg (fun a : G.Dart ↦ a.snd) (hi e).symm
  let R : Routing G := ⟨arc, hE, σ, fun e ↦ by
    rw [hout, ← show ((arc e).symm).fst = (arc e).snd from rfl, ← hi]; rfl⟩
  refine ⟨R, ?_⟩
  have lastBlock (e) (he : (arc (σ e)).snd < (arc e).fst) :
      (head e).2.val + 1 = d (head e).1 := by
    rw [hout, hin] at he
    rcases h : head e with ⟨v,j⟩
    rw [h] at he
    by_contra hn
    exact (block_lt d hd (rotate_lt j hn) (i e) (o (σ e))).not_gt he
  have middle (e) : (head e).1 = (arc e).snd :=
    congrArg (fun a : G.Dart ↦ a.fst) (hi e)
  intro a ha b hb hab
  exact head.injective (last_unique ((middle a).trans (hab.trans (middle b).symm))
    (lastBlock a ha) (lastBlock b hb))

end
end SortedTurn
