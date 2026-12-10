import Submission.Power

/-!
# Balanced rooted trees at every rational density greater than one

Divide `a * b` consecutive tickets into `a` blocks of size `b` (unrooted vertices),
then divide the *same* tickets into `b` blocks of size `a` (edge labels).  The edge
at the cut `⌊k*b/a⌋`, for `0 < k < a`, connects unroots `k-1` and `k`.  Every
other edge gets a private rooted leaf.  The cuts are strictly increasing.  In
particular, a cut exactly on a block boundary still gives a path edge, even though
only its right end receives tickets.  Counting the tickets of any set of unroots
proves the incidence inequality without a coprimality assumption.
-/

namespace Erdos571.Pattern

open SimpleGraph

variable {R U E : Type*}

/-- A discrete certificate for balancedness. Give each unroot one ticket for every
edge label, and inject the tickets into edge slots, `#U` per edge, respecting incidence. -/
theorem balanced_of_allocation (T : Pattern R U E) [Fintype U] [Fintype E]
    (alloc : U × E ↪ E × U)
    (h : ∀ u e, ∃ j, T.endpt (alloc (u, e)).1 j = .inr u) : T.Balanced := by
  classical
  intro S
  let f : ↥S × E → {e : E // T.Incident S e} × U := fun p =>
    (⟨(alloc (p.1.val, p.2)).1, by
      obtain ⟨j, hj⟩ := h p.1.val p.2
      exact ⟨j, p.1.val, p.1.property, hj⟩⟩, (alloc (p.1.val, p.2)).2)
  have hf : Function.Injective f := by
    intro p q hpq
    have he : alloc (p.1.val, p.2) = alloc (q.1.val, q.2) :=
      Prod.ext (congrArg (fun z => z.1.val) hpq) (congrArg (Prod.snd : {e : E // T.Incident S e} × U → U) hpq)
    have hv := alloc.injective he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hv)) (congrArg (Prod.snd : U × E → E) hv)
  simpa [Nat.card_eq_fintype_card, mul_comm] using Fintype.card_le_of_injective f hf

/-- A caterpillar with spine `Fin (n+1)`, one leaf per root, and named edges. -/
def caterpillar {n : ℕ} (lab : Fin n ⊕ R ≃ E) (parent : R → Fin (n+1)) :
    Pattern R (Fin (n+1)) E where
  endpt e j := match lab.symm e with
    | .inl k => .inr (if j then k.succ else k.castSucc)
    | .inr r => if j then .inl r else .inr (parent r)

@[simp] theorem caterpillar_endpt_spine {n : ℕ} (lab : Fin n ⊕ R ≃ E)
    (parent : R → Fin (n+1)) (k : Fin n) (j : Bool) :
    (caterpillar lab parent).endpt (lab (.inl k)) j =
      .inr (if j then k.succ else k.castSucc) := by simp [caterpillar]

@[simp] theorem caterpillar_endpt_leaf {n : ℕ} (lab : Fin n ⊕ R ≃ E)
    (parent : R → Fin (n+1)) (r : R) (j : Bool) :
    (caterpillar lab parent).endpt (lab (.inr r)) j =
      (if j then .inl r else .inr (parent r)) := by simp [caterpillar]

private def boundary (a b k : ℕ) := k * b / a

private theorem strictMono_boundary {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    StrictMono (boundary a b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  calc
    boundary a b k < (k * b + a) / a := by simp [boundary, Nat.add_div_right _ ha]
    _ ≤ boundary a b (k+1) := by
      apply Nat.div_le_div_right
      simpa [Nat.add_mul] using hab

/-- Interior cut positions, as an embedding into the edge labels. -/
private def cutEdge {n b : ℕ} (hab : n+1 ≤ b) : Fin n ↪ Fin b where
  toFun k := ⟨boundary (n+1) b (k.val+1), by
    calc
      _ < boundary (n+1) b (n+1) := strictMono_boundary (Nat.succ_pos _) hab (by omega)
      _ = b := Nat.mul_div_cancel_left _ (Nat.succ_pos n)⟩
  inj' := by
    intro i j hij
    have h := (strictMono_boundary (Nat.succ_pos n) hab).injective (congrArg Fin.val hij)
    exact Fin.ext (Nat.add_right_cancel h)

/-- Complete a prescribed list of spine labels with the unused labels for the leaves. -/
private noncomputable def fillLabels {n b : ℕ} (f : Fin n ↪ Fin b) :
    Fin n ⊕ Fin (b-n) ≃ Fin b := by
  classical
  let s := Set.range f
  let ep : Fin n ≃ s := Equiv.ofInjective _ f.injective
  have hc : Fintype.card (sᶜ : Set (Fin b)) = b-n := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr ep, Fintype.card_fin, Fintype.card_fin]
  exact (ep.sumCongr (Fintype.equivFinOfCardEq hc).symm).trans (Equiv.Set.sumCompl s)

private theorem fillLabels_inl {n b : ℕ} (f : Fin n ↪ Fin b) (k : Fin n) :
    fillLabels f (.inl k) = f k := rfl

/-- Change coordinates on the same `a*b` tickets, not by transposing the rectangle:
`(i,j)` goes to the quotient and remainder of `i*b+j` upon division by `a`. -/
private def ticket (a b : ℕ) : Fin a × Fin b ≃ Fin b × Fin a :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm a b)).trans finProdFinEquiv.symm)

private theorem ticket_val {a b : ℕ} (i : Fin a) (j : Fin b) :
    (ticket a b (i,j)).1.val = (i.val*b + j.val) / a := by
  change (j.val + b*i.val) / a = _
  rw [Nat.mul_comm b i.val, Nat.add_comm]

/-- Owner of the first ticket of an edge, used as the parent of a rooted leaf. -/
private def owner {n b : ℕ} (e : Fin b) : Fin (n+1) :=
  ⟨e.val * (n+1) / b, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt e.isLt)).mpr (by
    simpa [Nat.mul_comm b (n+1)] using Nat.mul_lt_mul_of_pos_right e.isLt (Nat.succ_pos n))⟩

private def floorTree {n b : ℕ} (lab : Fin n ⊕ R ≃ Fin b) : Pattern R (Fin (n+1)) (Fin b) :=
  caterpillar lab (fun r => owner (lab (.inr r)))

/-- Every ticket goes to an edge with its owner as an endpoint. -/
private theorem floorTree_ticket_end {n b : ℕ} (hab : n+1 ≤ b) (lab : Fin n ⊕ R ≃ Fin b)
    (hpath : ∀ k : Fin n, (lab (.inl k)).val = boundary (n+1) b (k.val+1))
    (i : Fin (n+1)) (j : Fin b) :
    ∃ side, (floorTree lab).endpt (ticket (n+1) b (i,j)).1 side = .inr i := by
  let e := (ticket (n+1) b (i,j)).1
  change ∃ side, (floorTree lab).endpt e side = .inr i
  have he : e.val = (i.val*b+j.val)/(n+1) := ticket_val i j
  have hx : i.val*b+j.val < (i.val+1)*b := by
    simp [Nat.add_mul]
  have hlo : boundary (n+1) b i.val ≤ e.val := by
    rw [he]; exact Nat.div_le_div_right (Nat.le_add_right _ _)
  have hhi : e.val ≤ boundary (n+1) b (i.val+1) := by
    rw [he]; exact Nat.div_le_div_right hx.le
  obtain ⟨k | r, hlabel⟩ := lab.surjective e
  · have hcut : boundary (n+1) b (k.val+1) = e.val :=
      (hpath k).symm.trans (congrArg Fin.val hlabel)
    have hm := strictMono_boundary (Nat.succ_pos n) hab
    have h₁ := hm.le_iff_le.mp (hlo.trans_eq hcut.symm)
    have h₂ := hm.le_iff_le.mp (hcut.trans_le hhi)
    by_cases hi : i.val = k.val
    · exact ⟨false, by rw [← hlabel]; simp [floorTree, Fin.ext_iff, hi]⟩
    · have hi' : i.val = k.val+1 := by omega
      exact ⟨true, by rw [← hlabel]; simp [floorTree, Fin.ext_iff, hi']⟩
  · have hstart : i.val*b ≤ e.val*(n+1) := by
      by_cases hi : i.val = 0
      · simp [hi]
      · let k : Fin n := ⟨i.val-1, by omega⟩
        have hk : k.val+1 = i.val := by dsimp [k]; omega
        have hne : boundary (n+1) b i.val ≠ e.val := by
          rw [← hk, ← hpath]
          intro h
          have hh := lab.injective ((Fin.ext h).trans hlabel.symm)
          cases hh
        exact ((Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mp (hlo.lt_of_ne hne)).le
    have hend : e.val*(n+1) < (i.val+1)*b := by
      rw [he]; exact (Nat.div_mul_le_self _ _).trans_lt hx
    have howner : owner e = i := Fin.ext (Nat.div_eq_of_lt_le hstart hend)
    refine ⟨false, ?_⟩
    calc
      (floorTree lab).endpt e false = .inr (owner e) := by rw [← hlabel]; simp [floorTree]
      _ = _ := congrArg Sum.inr howner

/-- The floor-labelled caterpillar. Its labels exhibit all three cardinalities. -/
noncomputable def ratCaterpillar {n b : ℕ} (hab : n+1 ≤ b) :
    Pattern (Fin (b-n)) (Fin (n+1)) (Fin b) := floorTree (fillLabels (cutEdge hab))

theorem ratCaterpillar_balanced {n b : ℕ} (hab : n+1 ≤ b) :
    (ratCaterpillar hab).Balanced := by
  apply balanced_of_allocation _ (ticket (n+1) b).toEmbedding
  apply floorTree_ticket_end hab
  intro k
  rw [fillLabels_inl]
  rfl

/-- The edge order separates the `n` successive spine edges from the private leaves. -/
theorem ratCaterpillar_presentation {n b : ℕ} (hab : n+1 ≤ b) :
    ∃ (lab : Fin n ⊕ Fin (b-n) ≃ Fin b) (parent : Fin (b-n) → Fin (n+1)),
      ratCaterpillar hab = caterpillar lab parent := ⟨_, _, rfl⟩

section Caterpillar

variable {n : ℕ} (lab : Fin n ⊕ R ≃ E) (parent : R → Fin (n+1))

theorem caterpillar_hasInternalEnd : (caterpillar lab parent).HasInternalEnd := by
  intro e
  obtain ⟨k | r, rfl⟩ := lab.surjective e
  · exact ⟨false, k.castSucc, by simp⟩
  · exact ⟨false, parent r, by simp⟩

theorem caterpillar_noLoops : (caterpillar lab parent).NoLoops := by
  intro e
  obtain ⟨k | r, rfl⟩ := lab.surjective e
  · simpa using (Fin.castSucc_lt_succ (i := k)).ne
  · simp

private theorem simpleEdges_of_pair (T : Pattern R U E)
    (h : ∀ e f j, T.endpt e false = T.endpt f j → T.endpt e true = T.endpt f (!j) → e = f) :
    T.SimpleEdges := by
  intro o e f hef
  have h₀ := congrFun hef false
  have h₁ := congrFun hef true
  cases he : o e <;> cases hf : o f <;> simp [flip, he, hf] at h₀ h₁ <;>
    first | exact h e f false h₀ h₁ | exact h e f true h₀ h₁
          | exact h e f false h₁ h₀ | exact h e f true h₁ h₀

theorem caterpillar_simpleEdges : (caterpillar lab parent).SimpleEdges := by
  apply simpleEdges_of_pair
  intro e f j h₀ h₁
  obtain ⟨k | r, rfl⟩ := lab.surjective e <;>
    obtain ⟨k' | r', rfl⟩ := lab.surjective f <;>
    cases j <;> simp [Fin.ext_iff] at h₀ h₁ ⊢ <;> first | assumption | omega

end Caterpillar

/-- The ends of a nonloop edge are adjacent inside every copy. -/
theorem adj_atCopy_of_noLoops (T : Pattern R U E) (h : T.NoLoops) {t : ℕ} (l : Fin t)
    (e : E) (j : Bool) :
    (T.power t).Adj (atCopy l (T.endpt e j)) (atCopy l (T.endpt e (!j))) := by
  refine ⟨(Function.injective_id.sumMap (Prod.mk_right_injective l)).ne ?_, l, e, j, rfl, rfl⟩
  cases j
  · exact h e
  · exact (h e).symm

/-- A map of copy indices gives a graph homomorphism, even if it merges entire copies. -/
def powerHom (T : Pattern R U E) {t s : ℕ} (f : Fin t → Fin s) : T.power t →g T.power s where
  toFun := Sum.map id (Prod.map f id)
  map_rel' := by
    rintro _ _ ⟨hne, l, e, j, rfl, rfl⟩
    have hm (v : R ⊕ U) : Sum.map id (Prod.map f id) (atCopy l v) = atCopy (f l) v := by
      cases v <;> rfl
    change (T.power s).Adj (Sum.map id (Prod.map f id) _) (Sum.map id (Prod.map f id) _)
    rw [hm, hm]
    refine ⟨(Function.injective_id.sumMap (Prod.mk_right_injective (f l))).ne ?_, f l, e, j, rfl, rfl⟩
    exact fun heq => hne (congrArg (atCopy l) heq)

theorem power_isBipartite_of_one (T : Pattern R U E) (h : (T.power 1).IsBipartite) (t : ℕ) :
    (T.power t).IsBipartite := Colorable.of_hom (T.powerHom (fun _ => 0)) h

/-- With at least one root, all copies of a connected pattern are joined at the roots. -/
theorem power_connected_of_one (T : Pattern R U E) [Nonempty R] (h : (T.power 1).Connected)
    {t : ℕ} (ht : 0 < t) : (T.power t).Connected := by
  obtain ⟨r⟩ := ‹Nonempty R›
  apply ((T.power t).connected_iff_exists_forall_reachable).2
  refine ⟨.inl r, ?_⟩
  rintro (r' | ⟨l, i⟩)
  · exact (h (.inl r) (.inl r')).map (T.powerHom (fun _ => ⟨0, ht⟩))
  · exact (h (.inl r) (.inr (0, i))).map (T.powerHom (fun _ => l))

/-- There cannot be more undirected edges in one copy than there are labels. -/
theorem natCard_edgeSet_power_one_le (T : Pattern R U E) [Finite E] (h : T.NoLoops) :
    Nat.card (T.power 1).edgeSet ≤ Nat.card E := by
  let edge (e : E) : (T.power 1).edgeSet :=
    ⟨s(atCopy (0 : Fin 1) (T.endpt e false), atCopy (0 : Fin 1) (T.endpt e true)),
      T.adj_atCopy_of_noLoops h 0 e false⟩
  apply Nat.card_le_card_of_surjective edge
  rintro ⟨s, hs⟩
  induction s using Sym2.inductionOn with
  | _ u v =>
    have hadj : (T.power 1).Adj u v := hs
    obtain ⟨_, l, e, j, hu, hv⟩ := hadj
    refine ⟨e, Subtype.ext ?_⟩
    change s(atCopy (0 : Fin 1) (T.endpt e false), atCopy (0 : Fin 1) (T.endpt e true)) = s(u,v)
    rw [hu, hv, Subsingleton.elim l (0 : Fin 1)]
    cases j
    · rfl
    · exact Sym2.eq_swap

section Caterpillar

variable {n : ℕ} (lab : Fin n ⊕ R ≃ E) (parent : R → Fin (n+1))

theorem caterpillar_power_one_connected : ((caterpillar lab parent).power 1).Connected := by
  let T := caterpillar lab parent
  let G := T.power 1
  have hloop := caterpillar_noLoops lab parent
  have spine (i : Fin (n+1)) : G.Reachable (.inr (0, 0)) (.inr (0, i)) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ k ih =>
      apply ih.trans
      apply Adj.reachable
      simpa [T, G, atCopy] using T.adj_atCopy_of_noLoops hloop (0 : Fin 1) (lab (.inl k)) false
  apply (G.connected_iff_exists_forall_reachable).2
  refine ⟨.inr (0, 0), ?_⟩
  rintro (r | ⟨l, i⟩)
  · apply (spine (parent r)).trans
    apply Adj.reachable
    simpa [T, G, atCopy] using T.adj_atCopy_of_noLoops hloop (0 : Fin 1) (lab (.inr r)) false
  · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim _ _
    exact spine i

/-- The one-copy graph really is a tree: it is connected, and its number of vertices
is the number of edge labels plus one. -/
theorem caterpillar_power_one_isTree [Fintype R] [Fintype E] :
    ((caterpillar lab parent).power 1).IsTree := by
  have hc := caterpillar_power_one_connected lab parent
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  calc
    _ ≤ Nat.card E + 1 := Nat.add_le_add_right
      (natCard_edgeSet_power_one_le _ (caterpillar_noLoops lab parent)) 1
    _ = _ := by rw [← Nat.card_congr lab]; simp [add_assoc, add_left_comm]

end Caterpillar

/-- Facts about the named construction, so its spine presentation and its graph
properties can be used together without choosing an existential witness. -/
theorem ratCaterpillar_properties {n b : ℕ} (hab : n+1 ≤ b) :
    let T := ratCaterpillar hab
    T.Balanced ∧ T.HasInternalEnd ∧ T.SimpleEdges ∧ T.NoLoops ∧ (T.power 1).IsTree ∧
      (∀ t, (T.power t).IsBipartite) ∧ (∀ t, 0 < t → ∀ v, ¬(T.power t).IsIsolated v) := by
  intro T
  have hbal : T.Balanced := ratCaterpillar_balanced _
  obtain ⟨lab, parent, he⟩ := ratCaterpillar_presentation hab
  change T = caterpillar lab parent at he
  have ht : (T.power 1).IsTree := he ▸ caterpillar_power_one_isTree lab parent
  refine ⟨hbal, he ▸ caterpillar_hasInternalEnd lab parent, he ▸ caterpillar_simpleEdges lab parent,
    he ▸ caterpillar_noLoops lab parent, ht, T.power_isBipartite_of_one ht.isBipartite, ?_⟩
  intro t ht' v
  let : NeZero t := .of_pos ht'
  let : NeZero (b-n) := .of_pos (by omega)
  let : Nontrivial (Fin (b-n) ⊕ (Fin t × Fin (n+1))) :=
    ⟨.inl 0, .inr (0,0), Sum.inl_ne_inr⟩
  exact (T.power_connected_of_one ht.connected ht').preconnected.not_isIsolated v

/-- All rational densities `b/a > 1` occur, on actual trees with all labels finite.
Every power is bipartite, and every positive power has no isolated vertices. -/
theorem exists_balanced_tree_pattern {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∃ T : Pattern (Fin (b+1-a)) (Fin a) (Fin b),
      T.Balanced ∧ T.HasInternalEnd ∧ T.SimpleEdges ∧ T.NoLoops ∧ (T.power 1).IsTree ∧
        (∀ t, (T.power t).IsBipartite) ∧ (∀ t, 0 < t → ∀ v, ¬(T.power t).IsIsolated v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.add_sub_add_right]
  exact ⟨ratCaterpillar hab.le, ratCaterpillar_properties hab.le⟩

end Erdos571.Pattern
