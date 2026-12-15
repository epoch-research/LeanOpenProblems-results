import Submission.Apex.ShrubAssemblyPaths

/-! Slot placement in the three shrubs and in the left reservoir. -/

namespace Apex.ShrubAssemblyAux

open Finset Function SimpleGraph Erdos571Rooted
open scoped Classical

noncomputable section

set_option autoImplicit false

variable {V W E I : Type*} {s r q : ℕ} {G : SimpleGraph W}

/-- The sites of a thread, counted from its root. -/
private def routeSites (s : ℕ) : (r : ℕ) → Thread s r → Fin (r+1) ↪ Site s r
  | 0, _ => ⟨fun _ ↦ PUnit.unit, fun i j _ ↦ Fin.ext (by
      have hi := i.isLt
      have hj := j.isLt
      omega)⟩
  | n+1, t =>
    let t : Fin s × Thread s n := t
    ⟨Fin.cases (Site.root s (n+1)) (fun i ↦ Site.child t.1 (routeSites s n t.2 i)), by
      intro i j
      refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
      · exact fun _ ↦ rfl
      · intro h
        change none = some (t.1, routeSites s n t.2 b) at h
        cases h
      · intro h
        change some (t.1, routeSites s n t.2 a) = none at h
        cases h
      · intro h
        change some (t.1, routeSites s n t.2 a) = some (t.1, routeSites s n t.2 b) at h
        exact congrArg Fin.succ ((routeSites s n t.2).injective (congrArg Prod.snd (Option.some.inj h)))⟩

private theorem route_zero (t : Thread s r) : routeSites s r t 0 = Site.root s r := by
  cases r <;> rfl

private theorem route_last (t : Thread s r) : routeSites s r t (Fin.last r) = Site.leaf s r t := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rcases t with ⟨a,t⟩
    rw [← Fin.succ_last n]
    change Site.child a (routeSites s n t (Fin.last n)) = Site.child a (Site.leaf s n t)
    rw [ih]

private theorem route_succ_ne_root (t : Thread s r) (i : Fin r) :
    routeSites s r t i.succ ≠ Site.root s r := by
  intro h
  have h' := congrArg Fin.val ((routeSites s r t).injective (h.trans (route_zero t).symm))
  simp at h'

private theorem route_adj (T : Shrub G s r) (t : Thread s r) (i : Fin r) :
    G.Adj (T.label (routeSites s r t i.castSucc)) (T.label (routeSites s r t i.succ)) := by
  induction r with
  | zero => exact i.elim0
  | succ n ih =>
    rcases t with ⟨a,t⟩
    refine Fin.cases ?_ (fun b ↦ ?_) i
    · change G.Adj T.top ((T.childShrub a).label (routeSites s n t 0))
      rw [route_zero]
      exact T.adj_child_top a
    · rw [← Fin.succ_castSucc]
      exact ih (T.childShrub a) t b

private def treeSegment (T : Shrub G s r) (t : Thread s r) : Segment G r :=
  ⟨(routeSites s r t).trans T.label, route_adj T t⟩

/-- The incidence determines the second branch (unless the leg has length zero). -/
private def legThread (es : E ↪ Fin s) (hs : 0 < s) (e : E) : (r : ℕ) → Thread s r
  | 0 => PUnit.unit
  | n+1 => (es e, Thread.first hs n)

private abbrev BSlot (V E : Type*) (r : ℕ) := Unit ⊕ (V ⊕ (E × Fin r))

private def bSite (vs : V ↪ Fin s) (es : E ↪ Fin s) (hs : 0 < s) (b : E → V) :
    BSlot V E r → Site s (r+1)
  | .inl _ => Site.root s (r+1)
  | .inr (.inl v) => Site.child (vs v) (Site.root s r)
  | .inr (.inr (e,i)) => Site.child (vs (b e)) (routeSites s r (legThread es hs e r) i.succ)

private theorem bSite_injective (vs : V ↪ Fin s) (es : E ↪ Fin s) (hs : 0 < s) (b : E → V) :
    Injective (bSite (r := r) vs es hs b) := by
  rintro (u | (v | ⟨e,i⟩)) (u' | (v' | ⟨e',i'⟩)) h
  · cases u; cases u'; rfl
  · cases h
  · cases h
  · cases h
  · exact congrArg (fun v ↦ (Sum.inr (.inl v) : BSlot V E r))
      (vs.injective (congrArg Prod.fst (Option.some.inj h)))
  · exact (route_succ_ne_root _ i' (congrArg Prod.snd (Option.some.inj h)).symm).elim
  · cases h
  · exact (route_succ_ne_root _ i (congrArg Prod.snd (Option.some.inj h))).elim
  · have hroute : routeSites s r (legThread es hs e r) i.succ =
        routeSites s r (legThread es hs e' r) i'.succ := congrArg Prod.snd (Option.some.inj h)
    have he : e = e' := by
      cases r with
      | zero => exact i.elim0
      | succ n => exact es.injective (congrArg Prod.fst (Option.some.inj hroute))
    subst e'
    have hi : i = i' := Fin.succ_inj.mp ((routeSites s r (legThread es hs e r)).injective hroute)
    subst i'
    rfl

private def starSite (i : Fin s) : Site s 1 := Site.child i (Site.root s 0)

private def starSites (vs : I ↪ Fin s) : (Unit ⊕ I) ↪ Site s 1 where
  toFun := Sum.elim (fun _ ↦ Site.root s 1) (fun i ↦ starSite (vs i))
  inj' := by
    rintro (u | i) (v | j) h
    · cases u; cases v; rfl
    · cases h
    · cases h
    · exact congrArg Sum.inr (vs.injective (congrArg Prod.fst (Option.some.inj h)))

private def shrubPlace (T : Shrub G s r) : Site s r ↪ ↥T.used where
  toFun := fun a ↦ ⟨T.label a, Shrub.mem_used.mpr ⟨a,rfl⟩⟩
  inj' := fun _ _ h ↦ T.label.injective (congrArg Subtype.val h)

private def unionPlace {A B : Type*} {S T : Finset W} (f : A ↪ ↥S) (g : B ↪ ↥T)
    (hd : Disjoint S T) : (A ⊕ B) ↪ ↥(S ∪ T) where
  toFun := Sum.elim (fun a ↦ ⟨f a, mem_union_left T (f a).property⟩)
    (fun b ↦ ⟨g b, mem_union_right S (g b).property⟩)
  inj' := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (f.injective (Subtype.ext (congrArg (fun z : ↥(S ∪ T) ↦ z.val) h)))
    · exact (disjoint_left.mp hd (f a).property ((congrArg Subtype.val h).symm ▸ (g b').property)).elim
    · exact (disjoint_left.mp hd (f a').property (congrArg Subtype.val h ▸ (g b).property)).elim
    · exact congrArg Sum.inr (g.injective (Subtype.ext (congrArg (fun z : ↥(S ∪ T) ↦ z.val) h)))

private abbrev Pool (V E : Type*) (q r : ℕ) :=
  (((Unit ⊕ BSlot V E r) ⊕ (Unit ⊕ V)) ⊕ (E × Fin q)) ⊕ (V ⊕ (E × Fin q))

private def Pool.pivot : Pool V E q r := .inl (.inl (.inl (.inl ())))
private def Pool.b (a : BSlot V E r) : Pool V E q r := .inl (.inl (.inl (.inr a)))
private def Pool.a (a : Unit ⊕ V) : Pool V E q r := .inl (.inl (.inr a))
private def Pool.y (a : E × Fin q) : Pool V E q r := .inl (.inr a)
private def Pool.x (a : V ⊕ (E × Fin q)) : Pool V E q r := .inr a

private def markPool (color : V → Bool) : Mark V E q r → Pool V E q r
  | .inl v => if color v then Pool.b (.inr (.inl v))
    else if q % 2 = 0 then Pool.a (.inr v) else Pool.x (.inl v)
  | .inr (.inl true) => Pool.b (.inl ())
  | .inr (.inl false) => if q % 2 = 0 then Pool.a (.inl ()) else Pool.pivot
  | .inr (.inr (.inl p)) => Pool.b (.inr (.inr p))
  | .inr (.inr (.inr p)) => if p.2.val % 2 = 0 then Pool.y p else Pool.x (.inr p)

private theorem markPool_injective (color : V → Bool) : Injective (markPool (E := E) (q := q) (r := r) color) := by
  rintro (v | (c | (p | p))) (v' | (c' | (p' | p'))) h
  all_goals
    (try cases c) <;> (try cases c') <;> simp only [markPool] at h <;>
      (try split_ifs at h) <;> simp [Pool.pivot, Pool.b, Pool.a, Pool.y, Pool.x] at h ⊢ <;> assumption

variable [Fintype V] {F : SimpleGraph V} {χ : ProperColoring F}

/-- Parameters of the fixed layout. The three slot embeddings can use the same
width since their targets are different shrubs (or different levels in TB). -/
structure Layout (F : SimpleGraph V) (χ : ProperColoring F) (q r s : ℕ) (G : SimpleGraph W) where
  w : W
  X : Finset W
  TB : Shrub G s (r+1)
  TA : Shrub G s 1
  TJ : Shrub G s 1
  width_pos : 0 < s
  vSlot : V ↪ Fin s
  eSlot : BalanceOldEdge F χ ↪ Fin s
  jSlot : (BalanceOldEdge F χ × Fin q) ↪ Fin s
  xSlot : (V ⊕ (BalanceOldEdge F χ × Fin q)) ↪ ↥X
  adjPivot : ∀ x ∈ X, G.Adj w x
  sepB : Disjoint TB.used ({w} : Finset W)
  sepA : Disjoint TA.used (insert w TB.used)
  sepJ : Disjoint TJ.used (insert w (TA.used ∪ TB.used))
  sepX : Disjoint X (insert w (TJ.used ∪ (TA.used ∪ TB.used)))

namespace Layout

variable (L : Layout F χ q r s G)

private def xUsed : Finset W := univ.map (L.xSlot.trans (Embedding.subtype _))

private theorem xUsed_subset : L.xUsed ⊆ L.X := by
  intro v hv
  obtain ⟨a, _, rfl⟩ := mem_map.mp hv
  exact (L.xSlot a).property

private def shrubs : Finset W := (({L.w} ∪ L.TB.used) ∪ L.TA.used) ∪ L.TJ.used

/-- The reservation includes the pivot, all sites in the three shrubs, and
only the bounded set of selected X slots, not the whole host reservoir. -/
def reserve : Finset W := L.shrubs ∪ L.xUsed

theorem reserve_card_le : L.reserve.card ≤
    1 + Site.size s (r+1) + Site.size s 1 + Site.size s 1 +
      (Fintype.card V + Fintype.card (BalanceOldEdge F χ × Fin q)) := by
  have hX : L.xUsed.card = Fintype.card V + Fintype.card (BalanceOldEdge F χ × Fin q) := by simp [xUsed]
  have hB := card_union_le ({L.w} : Finset W) L.TB.used
  have hA := card_union_le (({L.w} : Finset W) ∪ L.TB.used) L.TA.used
  have hJ := card_union_le ((({L.w} : Finset W) ∪ L.TB.used) ∪ L.TA.used) L.TJ.used
  have h := card_union_le L.shrubs L.xUsed
  simp only [card_singleton, Shrub.card_used] at hB hA hJ
  unfold reserve
  rw [hX] at h
  dsimp only [shrubs] at h ⊢
  omega

private def place : Pool V (BalanceOldEdge F χ) q r ↪ ↥L.reserve := by
  let w : Unit ↪ ↥({L.w} : Finset W) := ⟨fun _ ↦ ⟨L.w, mem_singleton_self _⟩,
    fun a b _ ↦ Subsingleton.elim a b⟩
  let b := (⟨bSite (r := r) L.vSlot L.eSlot L.width_pos (fun e ↦ e.val.2),
    bSite_injective L.vSlot L.eSlot L.width_pos _⟩ : BSlot V (BalanceOldEdge F χ) r ↪ Site s (r+1)).trans
      (shrubPlace L.TB)
  let a := (starSites L.vSlot).trans (shrubPlace L.TA)
  let j := (L.jSlot.trans ⟨starSite, fun _ _ h ↦ congrArg Prod.fst (Option.some.inj h)⟩).trans
    (shrubPlace L.TJ)
  let x : (V ⊕ (BalanceOldEdge F χ × Fin q)) ↪ ↥L.xUsed :=
    ⟨fun i ↦ ⟨L.xSlot i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩,
      fun _ _ h ↦ L.xSlot.injective (Subtype.ext (congrArg (fun v : ↥L.xUsed ↦ v.val) h))⟩
  have hA : Disjoint (({L.w} : Finset W) ∪ L.TB.used) L.TA.used := by
    rw [singleton_union]; exact L.sepA.symm
  have hJ : Disjoint ((({L.w} : Finset W) ∪ L.TB.used) ∪ L.TA.used) L.TJ.used := by
    rw [union_assoc, singleton_union, union_comm L.TB.used]; exact L.sepJ.symm
  have hX : Disjoint L.shrubs L.xUsed := by
    apply (L.sepX.mono_left L.xUsed_subset).symm.mono_left
    intro v hv
    simpa [shrubs, mem_union, mem_insert, or_left_comm, or_assoc, or_comm] using hv
  exact unionPlace (unionPlace (unionPlace (unionPlace w b L.sepB.symm) a hA) j hJ) x hX

private def mark : Mark V (BalanceOldEdge F χ) q r ↪ W :=
  ((⟨markPool χ.val, markPool_injective χ.val⟩ : Mark V (BalanceOldEdge F χ) q r ↪ _).trans
    L.place).trans (Embedding.subtype _)

private def leg (e : BalanceOldEdge F χ) : Segment G r :=
  treeSegment (L.TB.childShrub (L.vSlot e.val.2)) (legThread L.eSlot L.width_pos e r)

private theorem oldB (v : V) (hv : χ.val v = true) :
    L.mark (.inl v) = (L.TB.childShrub (L.vSlot v)).top := by
  change (L.place (markPool χ.val (.inl v))).val = _
  rw [markPool, if_pos hv]
  rfl

private theorem oldA_even (v : V) (hv : χ.val v = false) (he : q % 2 = 0) :
    L.mark (.inl v) = L.TA.leaf (L.vSlot v, PUnit.unit) := by
  change (L.place (markPool χ.val (.inl v))).val = _
  simp only [markPool, hv, Bool.false_eq_true, if_false, if_pos he]
  rfl

private theorem oldA_odd (v : V) (hv : χ.val v = false) (ho : q % 2 ≠ 0) :
    L.mark (.inl v) = (L.xSlot (.inl v)).val := by
  change (L.place (markPool χ.val (.inl v))).val = _
  simp only [markPool, hv, Bool.false_eq_true, if_false, if_neg ho]
  rfl

private theorem apexB : L.mark (.inr (.inl true)) = L.TB.top := rfl

private theorem apexA_even (he : q % 2 = 0) :
    L.mark (.inr (.inl false)) = L.TA.top := by
  change (L.place (markPool χ.val (.inr (.inl false)))).val = _
  rw [markPool, if_pos he]
  rfl

private theorem apexA_odd (ho : q % 2 ≠ 0) :
    L.mark (.inr (.inl false)) = L.w := by
  change (L.place (markPool χ.val (.inr (.inl false)))).val = _
  rw [markPool, if_neg ho]
  rfl

private theorem middle_even (p : BalanceOldEdge F χ × Fin q) (he : p.2.val % 2 = 0) :
    L.mark (.inr (.inr (.inr p))) = L.TJ.leaf (L.jSlot p, PUnit.unit) := by
  change (L.place (markPool χ.val (.inr (.inr (.inr p))))).val = _
  rw [markPool, if_pos he]
  rfl

private theorem middle_odd (p : BalanceOldEdge F χ × Fin q) (ho : p.2.val % 2 ≠ 0) :
    L.mark (.inr (.inr (.inr p))) = (L.xSlot (.inr p)).val := by
  change (L.place (markPool χ.val (.inr (.inr (.inr p))))).val = _
  rw [markPool, if_neg ho]
  rfl

/-- The realization of all fixed roles, before lifting heavy paths. -/
def frame : Frame F χ q r G where
  mark := L.mark
  reserved := L.reserve
  mark_mem a := (L.place (markPool χ.val a)).property
  short v := by
    cases hv : χ.val v
    · by_cases he : q % 2 = 0
      · rw [L.oldA_even v hv he, L.apexA_even he]
        exact (L.TA.adj_child_top (L.vSlot v)).symm
      · rw [L.oldA_odd v hv he, L.apexA_odd he]
        exact (L.adjPivot _ (L.xSlot (.inl v)).property).symm
    · rw [L.oldB v hv, L.apexB]
      exact (L.TB.adj_child_top (L.vSlot v)).symm
  leg := L.leg
  leg_start e := by
    change (L.TB.childShrub (L.vSlot e.val.2)).label (routeSites s r _ 0) = _
    rw [route_zero, L.oldB _ (mem_orientedEdges.mp e.property).2.2]
    rfl
  leg_succ _ _ := rfl

private theorem first_knot (e : BalanceOldEdge F χ) :
    L.frame.knot e 0 = L.TB.leaf (L.vSlot e.val.2, legThread L.eSlot L.width_pos e r) := by
  rw [Frame.knot_zero]
  change (L.TB.childShrub (L.vSlot e.val.2)).label (routeSites s r _ (Fin.last r)) = _
  rw [route_last]
  rfl

private theorem odd_knot (hq : 0 < q) (e : BalanceOldEdge F χ) (i : Fin (q+1))
    (ho : i.val % 2 ≠ 0) : L.frame.knot e i ∈ L.X := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i ho
  · intro h
    rw [Frame.knot_last _ hq]
    change L.mark (.inl e.val.1) ∈ L.X
    rw [L.oldA_odd _ (mem_orientedEdges.mp e.property).2.1 h]
    exact (L.xSlot (.inl e.val.1)).property
  · intro h
    have h₀ : 0 < j.val := by change j.val % 2 ≠ 0 at h; omega
    rw [Frame.knot_middle _ e j h₀]
    change L.mark (.inr (.inr (.inr (e,j)))) ∈ L.X
    rw [L.middle_odd (e,j) h]
    exact (L.xSlot (.inr (e,j))).property

private theorem even_knot (hq : 0 < q) {R : W → W → Prop}
    (hB : ∀ u x, x ∈ L.X → R x (L.TB.leaf u)) (hA : ∀ u x, x ∈ L.X → R x (L.TA.leaf u))
    (hJ : ∀ u x, x ∈ L.X → R x (L.TJ.leaf u)) (e : BalanceOldEdge F χ) (i : Fin (q+1))
    (he : i.val % 2 = 0) (x : W) (hx : x ∈ L.X) : R x (L.frame.knot e i) := by
  revert he
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · intro h
    rw [Frame.knot_last _ hq]
    change R x (L.mark (.inl e.val.1))
    rw [L.oldA_even _ (mem_orientedEdges.mp e.property).2.1 h]
    exact hA _ x hx
  · intro h
    by_cases hj : j.val = 0
    · have hz : j.castSucc = 0 := Fin.ext hj
      rw [hz, L.first_knot]
      exact hB _ x hx
    · rw [Frame.knot_middle _ e j (Nat.pos_of_ne_zero hj)]
      change R x (L.mark (.inr (.inr (.inr (e,j)))))
      rw [L.middle_even (e,j) h]
      exact hJ _ x hx

/-- Successive knots lie on opposite sides of the ordered relation. Links are
oriented from B to A here, so an even-indexed link reverses its witness. -/
theorem lift (hq : 0 < q) {d M : ℕ} {R : W → W → Prop}
    (hB : ∀ u x, x ∈ L.X → R x (L.TB.leaf u)) (hA : ∀ u x, x ∈ L.X → R x (L.TA.leaf u))
    (hJ : ∀ u x, x ∈ L.X → R x (L.TJ.leaf u))
    (havoid : ∀ x y, R x y → ∀ Z : Finset W, Z.card ≤ M → ∃ p : List W,
      PathFrom G x d p ∧ p.getLastD x = y ∧ Disjoint (CriticalFamily.interior p) Z)
    (hbudget : L.reserve.card + Fintype.card (BalanceOldEdge F χ × Fin q) * (d+1) ≤ M) :
    Nonempty (Links L.frame d) := by
  apply L.frame.lift
  rintro ⟨e,i⟩ Z hZ
  have hM : Z.card ≤ M := hZ.trans hbudget
  by_cases he : i.val % 2 = 0
  · have ho : i.succ.val % 2 ≠ 0 := by simp only [Fin.val_succ]; omega
    have hx := L.odd_knot hq e i.succ ho
    have hR := L.even_knot hq hB hA hJ e i.castSucc he _ hx
    exact exists_segment true (havoid _ _ hR Z hM)
  · have hi : i.succ.val % 2 = 0 := by simp only [Fin.val_succ]; omega
    have hx := L.odd_knot hq e i.castSucc he
    have hR := L.even_knot hq hB hA hJ e i.succ hi _ hx
    exact exists_segment false (havoid _ _ hR Z hM)

end Layout

end

end Apex.ShrubAssemblyAux
