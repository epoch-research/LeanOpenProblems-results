import Submission.Route
/-! Routing an even graph by orienting consecutive pairs of neighbors. -/

namespace EGBip
namespace RouteInit
open SimpleGraph

/-- The orbits of the product of two free involutions occur in distinct opposite pairs. -/
private theorem polarize {A : Type*} [Finite A] (a b : A → A)
    (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hfa : ∀ x, a x ≠ x) (hfb : ∀ x, b x ≠ x) :
    ∃ C : A → Prop, (∀ x, C (a x) ↔ ¬ C x) ∧ (∀ x, C (b x) ↔ ¬ C x) := by
  classical
  let p : Equiv.Perm A := (hb.toPerm b).trans (ha.toPerm a)
  have hp (x : A) : p x = a (b x) := rfl
  have hrev (x : A) : p (a (p x)) = a x := by simp only [hp, ha _, hb _]
  -- A putative path from x to a(x) shortens by two steps, centered at p(x).
  have nopow : ∀ (n : ℕ) (x : A), (p ^ n) x ≠ a x := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact fun x ↦ (hfa x).symm
    | one =>
      intro x h
      rw [pow_one, hp] at h
      exact hfb x (ha.injective h)
    | more n ih _ =>
      intro x h
      apply ih (p x)
      apply p.injective
      rw [hrev, ← h, pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
  -- Order the orbit classes to choose one from each opposite pair.
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let cl : A → Q := Quotient.mk _
  let _ : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  have hn (x : A) : cl x ≠ cl (a x) := by
    intro h
    have hh : p.SameCycle x (a x) := Quotient.exact h
    obtain ⟨n, hn⟩ := hh.exists_nat_pow_eq
    exact nopow n x hn
  have hs (x : A) : cl (p x) = cl x := by
    apply Quotient.sound
    exact (Equiv.Perm.SameCycle.rfl : p.SameCycle x x).apply_left
  have hcomp (x : A) : cl (a x) < cl x ↔ ¬ cl x < cl (a x) := by
    rw [not_lt]
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (hn x).symm⟩
  refine ⟨fun x ↦ cl x < cl (a x), fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [ha _] using hcomp x
  · have h₁ : cl (b x) = cl (a x) := by rw [← hs (b x), hp, hb]
    have h₂ : cl (a (b x)) = cl x := hs x
    dsimp only
    rw [h₂, h₁]
    exact hcomp x

/-- At each pair, choose one outgoing dart.  The reversal of each outgoing dart is
exactly the incoming dart of its arrival block. -/
private theorem orientSlots {V I : Type*} [Finite I] {G : SimpleGraph V}
    (d : I × Bool ≃ G.Dart) :
    ∃ (o : I → Bool) (arrive : Equiv.Perm I),
      ∀ i, d (arrive i, !(o (arrive i))) = (d (i, o i)).symm := by
  classical
  let a (s : I × Bool) := d.symm (d s).symm
  let b (s : I × Bool) := (s.1, !s.2)
  have had (s) : d (a s) = (d s).symm := d.apply_symm_apply _
  have ha : Function.Involutive a := fun s ↦ d.injective (by rw [had, had, Dart.symm_symm])
  have hb : Function.Involutive b := fun s ↦ by simp [b]
  have hfa (s) : a s ≠ s := fun h ↦ (d s).symm_ne ((had s).symm.trans (congrArg d h))
  have hfb (s) : b s ≠ s := fun h ↦ Bool.not_ne_self _ (congrArg Prod.snd h)
  obtain ⟨C, hCa, hCb⟩ := polarize a b ha hb hfa hfb
  let o (i : I) := decide (C (i, true))
  have hc (s : I × Bool) : C s ↔ s.2 = o s.1 := by
    obtain ⟨i, t⟩ := s
    cases t
    · simpa [b, o] using hCb (i, true)
    · simp [o]
  let pos (i : I) := (i, o i)
  let neg (i : I) := (i, !(o i))
  have posC (i) : C (pos i) := (hc _).2 rfl
  have negC (i) : ¬ C (neg i) := fun h ↦ Bool.not_ne_self _ ((hc _).1 h)
  have fromPos (i) : neg (a (pos i)).1 = a (pos i) := by
    refine Prod.ext (by rfl) ?_
    apply Bool.not_eq_iff.mpr
    exact fun he ↦ (hCa _).mp ((hc _).mpr he.symm) (posC i)
  have fromNeg (i) : pos (a (neg i)).1 = a (neg i) :=
    Prod.ext rfl ((hc _).mp ((hCa _).mpr (negC i))).symm
  let arrive : Equiv.Perm I :=
    { toFun := fun i ↦ (a (pos i)).1
      invFun := fun i ↦ (a (neg i)).1
      left_inv := fun i ↦ by
        change (a (neg (a (pos i)).1)).1 = i
        rw [fromPos, ha]
      right_inv := fun i ↦ by
        change (a (pos (a (neg i)).1)).1 = i
        rw [fromNeg, ha] }
  exact ⟨o, arrive, fun i ↦ (congrArg d (fromPos i)).trans (had _)⟩

universe u
variable {V : Type u}
abbrev Block (k : V → ℕ) := Σ v, Fin (k v)

open Classical in
/-- Sorted neighbors split into two-element blocks. -/
private theorem indexDarts [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (heven : ∀ v, Even (G.degree v)) :
    ∃ (k : V → ℕ) (d : Block k × Bool ≃ G.Dart),
      (∀ s, (d s).fst = s.1.1) ∧
      ∀ v (i j : Fin (k v)) (b c : Bool), i < j →
        (d (⟨v, i⟩, b)).snd < (d (⟨v, j⟩, c)).snd := by
  classical
  choose k hk using heven
  have h (v : V) : (G.neighborFinset v).card = k v * 2 := by
    rw [G.card_neighborFinset_eq_degree, hk, Nat.mul_two]
  let rk (v : V) : Fin (k v) × Bool ≃ Fin (k v * 2) :=
    ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let L (v : V) := (rk v).trans ((G.neighborFinset v).orderIsoOfFin (h v)).toEquiv
  let unbundle : (Σ v, ↥(G.neighborFinset v)) ≃ G.Dart :=
    { toFun := fun s ↦ ⟨(s.1, s.2.1), (G.mem_neighborFinset _ _).mp s.2.2⟩
      invFun := fun d ↦ ⟨d.fst, d.snd, (G.mem_neighborFinset _ _).mpr d.adj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let d := ((Equiv.sigmaProdDistrib (fun v ↦ Fin (k v)) Bool).trans
    (Equiv.sigmaCongrRight L)).trans unbundle
  refine ⟨k, d, fun _ ↦ rfl, ?_⟩
  intro v i j b c hij
  change (G.neighborFinset v).orderEmbOfFin (h v) (rk v (i, b)) <
    (G.neighborFinset v).orderEmbOfFin (h v) (rk v (j, c))
  apply ((G.neighborFinset v).orderEmbOfFin (h v)).strictMono
  change (finTwoEquiv.symm b).val + 2 * i.val < (finTwoEquiv.symm c).val + 2 * j.val
  have := (finTwoEquiv.symm b).isLt
  have := Fin.lt_def.mp hij
  omega

/-- Only the last block at a vertex fails to move strictly forward under rotation. -/
private theorem eq_of_wrap {k : V → ℕ} (s t : Block k) (h : s.1 = t.1)
    (hs : ¬ s.2 < finRotate _ s.2) (ht : ¬ t.2 < finRotate _ t.2) : s = t := by
  obtain ⟨v, i⟩ := s
  obtain ⟨w, j⟩ := t
  change v = w at h
  subst w
  let _ := i.neZero
  change ¬ i < finRotate _ i at hs
  change ¬ j < finRotate _ j at ht
  rw [lt_finRotate_iff_ne_neg_one, not_not] at hs ht
  exact congrArg (Sigma.mk v) (hs.trans ht.symm)

end RouteInit

open SimpleGraph RouteInit

open Classical in
/-- Pair consecutive neighbors and orient the alternating circuits. Reroute each
incoming dart to the outgoing dart one block later at the same vertex. -/
theorem exists_route_local {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (heven : ∀ x, Even (G.degree x)) : ∃ R : Route G, ∀ e e' : R.E,
      ((R.next e).1).2 ≤ e.1.1 → ((R.next e').1).2 ≤ e'.1.1 → e.1.2 = e'.1.2 → e = e' := by
  classical
  obtain ⟨k, d, tail, ordered⟩ := indexDarts G heven
  obtain ⟨o, arrive, ends⟩ := orientSlots d
  let edge (i : Block k) := (d (i, o i)).toProd
  have edge_inj : Function.Injective edge := by
    intro i j h
    have heq : d (i, o i) = d (j, o j) := Dart.ext _ _ h
    exact congrArg Prod.fst (d.injective heq)
  have edge_adj (i) : G.Adj (edge i).1 (edge i).2 := (d (i, o i)).adj
  have edge_tail (i) : (edge i).1 = i.1 := tail _
  have edge_head (i) : (edge i).2 = (arrive i).1 := calc
    _ = (d (arrive i, !(o (arrive i)))).fst := by rw [ends]; rfl
    _ = _ := tail _
  let E := Finset.univ.image edge
  have memE (p : V × V) : p ∈ E ↔ ∃ i, edge i = p := by simp [E]
  have coverDart (z : G.Dart) : z.toProd ∈ E ∨ z.symm.toProd ∈ E := by
    obtain ⟨⟨i, b⟩, rfl⟩ := d.surjective z
    by_cases hb : b = o i
    · exact Or.inl ((memE _).2 ⟨i, by rw [hb]⟩)
    · right
      have hn := Bool.eq_not_of_ne hb
      have he := ends (arrive.symm i)
      rw [arrive.apply_symm_apply] at he
      exact (memE _).2 ⟨arrive.symm i, by simp only [hn, he, Dart.symm_symm, edge]⟩
  have covers (x y) : G.Adj x y ↔ (x, y) ∈ E ∨ (y, x) ∈ E := by
    constructor
    · exact fun h ↦ coverDart ⟨(x, y), h⟩
    · rintro (h | h) <;> obtain ⟨i, hi⟩ := (memE _).1 h
      · simpa only [hi] using edge_adj i
      · simpa only [hi] using (edge_adj i).symm
  have asymm (x y) (h : (x, y) ∈ E) (h' : (y, x) ∈ E) : False := by
    obtain ⟨i, hi⟩ := (memE _).1 h
    obtain ⟨j, hj⟩ := (memE _).1 h'
    have he : d (j, o j) = d (arrive i, !(o (arrive i))) := by
      rw [ends]
      apply Dart.ext
      change edge j = (edge i).swap
      rw [hi, hj]; rfl
    have hslots := d.injective he
    have hji : j = arrive i := congrArg Prod.fst hslots
    have ho : o j = !(o (arrive i)) := congrArg Prod.snd hslots
    rw [hji] at ho
    exact Bool.not_ne_self _ ho.symm
  let f (i : Block k) : E := ⟨edge i, (memE _).2 ⟨i, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ edge_inj (congrArg Subtype.val h), ?_⟩
    intro e
    obtain ⟨i, hi⟩ := (memE _).1 e.2
    exact ⟨i, Subtype.ext hi⟩
  let q := Equiv.ofBijective f hf
  let rot : Equiv.Perm (Block k) := Equiv.sigmaCongrRight (fun v ↦ finRotate (k v))
  let next := (q.symm.trans arrive).trans (rot.trans q)
  have go (i) : next (q i) = q (rot (arrive i)) := by simp [next]
  have hjoin (e : E) : ((next e).1).1 = e.1.2 := by
    obtain ⟨i, rfl⟩ := q.surjective e
    rw [go]
    change (edge (rot (arrive i))).1 = (edge i).2
    rw [edge_head, edge_tail]; rfl
  let R : Route G := ⟨E, covers, asymm, next, hjoin⟩
  have sep (s : Block k) (hs : s.2 < finRotate _ s.2) :
      (d (s, !(o s))).snd < (edge (rot s)).2 := ordered s.1 s.2 _ _ _ hs
  have wrap (i) (h : ((next (q i)).1).2 ≤ (q i).1.1) :
      ¬ (arrive i).2 < finRotate _ (arrive i).2 := by
    intro hlt
    have hh := sep (arrive i) hlt
    rw [ends] at hh
    rw [go] at h
    exact not_lt_of_ge h hh
  -- Bad transitions with the same head must arrive in the unique last pair there.
  refine ⟨R, ?_⟩
  intro e e' he he' h
  obtain ⟨i, rfl⟩ := q.surjective e
  obtain ⟨j, rfl⟩ := q.surjective e'
  change (edge i).2 = (edge j).2 at h
  rw [edge_head, edge_head] at h
  exact congrArg q (arrive.injective (eq_of_wrap _ _ h (wrap _ he) (wrap _ he')))

open Classical in
/-- Global turn budget obtained by summing the one bad transition per vertex. -/
theorem exists_route {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (heven : ∀ x, Even (G.degree x)) : ∃ R : Route G, R.bad ≤ Fintype.card V := by
  classical
  obtain ⟨R, h⟩ := exists_route_local G heven
  refine ⟨R, ?_⟩
  change (Finset.univ.filter (fun e : R.E ↦ ((R.next e).1).2 ≤ e.1.1)).card ≤
    (Finset.univ : Finset V).card
  refine Finset.card_le_card_of_injOn (fun e : R.E ↦ e.1.2) (by simp) ?_
  intro e he e' he' hhead
  exact h _ _ (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2 hhead

end EGBip
