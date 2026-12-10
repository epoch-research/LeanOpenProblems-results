import Mathlib

/-! # An orientation and successor system with small two-step descent count

Consecutive neighbors form a two-port block. The two darts of an edge are the
other partition of all ports into pairs. A transversal of both pair partitions
orients the edges. Route from each incoming port to the outgoing port of the
*next* block at its vertex: only the wraparound block can contribute a descent.
-/
namespace EG184Winding
open SimpleGraph Finset Equiv Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- One directed representative for each undirected edge. -/
structure Orientation (G : SimpleGraph V) where
  dart : G.edgeSet → G.Dart
  represents : ∀ e, (dart e).edge = e.val

namespace Orientation
variable (O : Orientation G)

def Follows (p : Perm G.edgeSet) : Prop := ∀ e, (O.dart e).snd = (O.dart (p e)).fst

def turn (r : V → ℕ) (e f : G.edgeSet) : ℕ :=
  if r (O.dart f).snd < r (O.dart e).fst then 1 else 0

def cost (r : V → ℕ) (p : Perm G.edgeSet) : ℕ := ∑ e, O.turn r e (p e)

omit [Fintype V] in
lemma dart_injective : Injective O.dart := fun a b h => Subtype.ext <| by
  rw [← O.represents a, ← O.represents b, h]

omit [Fintype V] in
lemma no_fixed {p : Perm G.edgeSet} (hp : O.Follows p) (e) : p e ≠ e := fun h =>
  (O.dart e).snd_ne_fst (by simpa only [h] using hp e)

omit [Fintype V] in
/-- No length-two backtrack: the edge index determines its orientation. -/
lemma two_step_ne {p : Perm G.edgeSet} (hp : O.Follows p) (e) :
    (O.dart (p e)).snd ≠ (O.dart e).fst := by
  intro h
  have he : (O.dart (p e)).edge = (O.dart e).edge := by
    simp only [Dart.edge, h, ← hp e, Sym2.eq_swap]
  exact O.no_fixed hp e (Subtype.ext <| by simpa only [O.represents] using he)
end Orientation

private abbrev Blocks (k : V → ℕ) := Σ v, Fin (k v)

private def pairIndex (n : ℕ) : Fin n × Bool ≃ Fin (2*n) where
  toFun t := ⟨2*t.1.val + (if t.2 then 1 else 0), by
    rcases t with ⟨i,b⟩; cases b <;> simp
    all_goals omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨⟨i,hi⟩,b⟩; cases b <;> simp
    all_goals omega
  right_inv := by
    rintro ⟨i,hi⟩; apply Fin.ext
    change 2*(i/2) + (if decide (i%2=1) then 1 else 0) = i
    simp only [decide_eq_true_eq]; split <;> omega

private structure Ports (G : SimpleGraph V) (k : V → ℕ) (r : V → ℕ) where
  port : Blocks k × Bool ≃ G.Dart
  fst : ∀ p b, (port (p,b)).fst = p.1
  ordered : ∀ v (i j : Fin (k v)), i < j → ∀ b c,
    r (port (⟨v,i⟩,b)).snd < r (port (⟨v,j⟩,c)).snd

private lemma exists_ports (r : V → ℕ) (hr : Injective r) (he : ∀ v, Even (G.degree v)) :
    ∃ k, Nonempty (Ports G k r) := by
  classical
  let : LinearOrder V := LinearOrder.lift' r hr
  choose k hk using he
  have hcard (v : V) : (G.neighborFinset v).card = 2 * k v := by
    rw [G.card_neighborFinset_eq_degree, hk, two_mul]
  let nbr (v : V) := (G.neighborFinset v).orderIsoOfFin (hcard v)
  let f : Blocks k × Bool → G.Dart := fun ⟨⟨v,i⟩,b⟩ =>
    let w := nbr v (pairIndex _ (i,b))
    ⟨(v,w.val), (G.mem_neighborFinset v _).mp w.prop⟩
  have hf : Bijective f := by
    constructor
    · rintro ⟨⟨v,i⟩,b⟩ ⟨⟨w,j⟩,c⟩ h
      obtain rfl : v = w := congrArg (fun d : G.Dart => d.fst) h
      have heq := congrArg (fun d : G.Dart => d.snd) h
      change (nbr v _).val = (nbr v _).val at heq
      obtain hh := (pairIndex _).injective ((nbr v).injective (Subtype.ext heq))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      rfl
    · rintro ⟨⟨v,w⟩,h⟩
      let a : G.neighborFinset v := ⟨w, (G.mem_neighborFinset v w).mpr h⟩
      obtain ⟨⟨i,b⟩,h'⟩ := ((pairIndex _).trans (nbr v).toEquiv).surjective a
      exact ⟨(⟨v,i⟩,b), Dart.ext _ _ (Prod.ext rfl (congrArg Subtype.val h'))⟩
  refine ⟨k, ⟨⟨Equiv.ofBijective f hf, fun _ _ => rfl, ?_⟩⟩⟩
  intro v i j hij b c
  apply (nbr v).strictMono (show pairIndex _ (i,b) < pairIndex _ (j,c) from ?_)
  change 2*i.val + (if b then 1 else 0) < 2*j.val + (if c then 1 else 0)
  cases b <;> cases c <;> simp <;> omega

private def represented (d : G.Dart) : G.edgeSet := ⟨d.edge,d.edge_mem⟩

/-- Select exactly one dart of each edge, and exactly one port in each block. -/
private lemma transversal {P : Type*} [Fintype P] (d : P × Bool ≃ G.Dart) :
    ∃ b : P → Bool, Bijective (fun p => represented (d (p,b p))) ∧
      Bijective (fun p => represented (d (p,!(b p)))) := by
  classical
  have hc := Fintype.card_congr d
  rw [Fintype.card_prod, Fintype.card_bool, G.dart_card_eq_twice_card_edges] at hc
  have cards : Fintype.card P = Fintype.card G.edgeSet := by rw [G.card_edgeSet]; omega
  let N (p : P) := univ.image fun b : Bool => represented (d (p,b))
  have hall (s : Finset P) : s.card ≤ (s.biUnion N).card := by
    let A := (s ×ˢ (univ : Finset Bool)).image d
    have ha : A.card = s.card * 2 := by simp [A, card_image_of_injective _ d.injective]
    have maps : Set.MapsTo represented (A : Set G.Dart) (s.biUnion N) := by
      rintro _ hx
      obtain ⟨⟨p,b⟩,hp,rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨p,(mem_product.mp hp).1,mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩
    have bound (e : G.edgeSet) : (A.filter (fun a => represented a = e)).card ≤ 2 := by
      rw [← G.dart_edge_fiber_card e.val e.prop]
      apply card_le_card
      intro a h
      exact mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (mem_filter.mp h).2⟩
    have hh := (card_eq_sum_card_fiberwise maps).trans_le <|
      (s.biUnion N).sum_le_card_nsmul _ 2 (fun e _ => bound e)
    simp only [ha, smul_eq_mul] at hh
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have sel (p : P) : ∃ b, represented (d (p,b)) = f p := by
    obtain ⟨a,_,ha⟩ := mem_image.mp (hm p); exact ⟨a,ha⟩
  choose b hb using sel
  have ho : Bijective (fun p => represented (d (p,b p))) := by
    simp_rw [hb]; exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,cards⟩
  refine ⟨b,ho,(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,cards⟩⟩
  have diff (p q : P) : d (p, b p) ≠ d (q, !(b q)) := by
    intro heq
    obtain ⟨rfl,h⟩ := Prod.mk.inj (d.injective heq)
    exact (Bool.eq_not_self _).mp h
  intro p q h
  obtain ⟨a,ha⟩ := ho.surjective (represented (d (p, !(b p))))
  have ha' := ((dart_edge_eq_iff ..).mp (congrArg Subtype.val ha)).resolve_left (diff a p)
  have hb' := ((dart_edge_eq_iff ..).mp (congrArg Subtype.val (ha.trans h))).resolve_left (diff a q)
  have eq := congrArg Dart.symm (ha'.symm.trans hb')
  simp only [Dart.symm_symm] at eq
  exact congrArg Prod.fst (d.injective eq)

private lemma rot_lt {n : ℕ} (i : Fin n) (hi : i.val+1 < n) : i < finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [finRotate_of_lt (show i.val < n by omega)]; exact Nat.lt_succ_self _

/-- Initial directed circuits for *any* injective labeling. Their combined
number of two-step descents is at most the number of vertices. -/
theorem low_cost_orientation (r : V → ℕ) (hr : Injective r) (he : ∀ v, Even (G.degree v)) :
    ∃ (O : Orientation G) (p : Perm G.edgeSet), O.Follows p ∧ O.cost r p ≤ Fintype.card V := by
  classical
  obtain ⟨k,⟨T⟩⟩ := exists_ports r hr he
  obtain ⟨b,ho,hi⟩ := transversal T.port
  let out := Equiv.ofBijective _ ho
  let inc := Equiv.ofBijective _ hi
  let rot : Perm (Blocks k) := Equiv.sigmaCongrRight fun v => finRotate (k v)
  let O : Orientation G := ⟨fun e => T.port (out.symm e,b (out.symm e)), fun e => congrArg Subtype.val (out.apply_symm_apply e)⟩
  let p : Perm G.edgeSet := (inc.symm.trans rot).trans out
  have hout (t : Blocks k) : O.dart (out t) = T.port (t,b t) := by simp [O]
  have hin (t : Blocks k) : O.dart (inc t) = (T.port (t, !(b t))).symm := by
    apply ((dart_edge_eq_iff ..).mp (O.represents (inc t))).resolve_left
    intro eq
    have h := T.port.injective eq
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change out.symm (inc t) = t at h1
    change b (out.symm (inc t)) = !(b t) at h2
    rw [h1] at h2; exact (Bool.eq_not_self _).mp h2
  have step (t : Blocks k) : p (inc t) = out (rot t) := by simp [p]
  refine ⟨O,p,?_,?_⟩
  · intro e; obtain ⟨t,rfl⟩ := inc.surjective e
    rw [step,hout,hin]; exact (T.fst _ _).trans (T.fst (rot t) _).symm
  · unfold Orientation.cost
    rw [← inc.sum_comp (fun e => O.turn r e (p e))]
    simp only [Orientation.turn, step, hin, hout, Dart.symm_toProd, Prod.fst_swap, sum_boole, Nat.cast_id]
    apply (card_le_card_of_injOn Sigma.fst (t := univ) (by simp) ?_).trans_eq card_univ
    rintro ⟨v,i⟩ h ⟨w,j⟩ h' heq
    change v = w at heq; subst w
    have last (i : Fin (k v)) (h : r (T.port (rot ⟨v,i⟩,b (rot ⟨v,i⟩))).snd < r (T.port (⟨v,i⟩,!(b ⟨v,i⟩))).snd) : i.val+1 = k v := by
      by_contra hn
      have := T.ordered v i _ (rot_lt i (by omega)) (!(b ⟨v,i⟩)) (b (rot ⟨v,i⟩))
      exact this.asymm h
    have := last i (mem_filter.mp h).2
    have := last j (mem_filter.mp h').2
    congr 1; apply Fin.ext; omega

end
end EG184Winding
