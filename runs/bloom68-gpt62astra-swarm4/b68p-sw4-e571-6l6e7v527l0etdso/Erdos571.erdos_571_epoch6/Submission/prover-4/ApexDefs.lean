import FormalConjecturesUtil

/-! # Subdivisions with a pair of apices

The old vertices keep their names, and each internal vertex is indexed by the
oriented edge it subdivides and its position on that edge. No quotient or
choice of orientation is needed to work with an individual path.
-/

open SimpleGraph

namespace Erdos571

variable {V W : Type*}

/-- An edge oriented from the false part to the true part. -/
abbrev OE (B : SimpleGraph V) (c : V → Bool) :=
  {e : V × V // c e.1 = false ∧ c e.2 = true ∧ B.Adj e.1 e.2}

/-- Two apices, the old vertices, and the private interiors of the edge paths. -/
abbrev AV (B : SimpleGraph V) (c : V → Bool) (j : ℕ) :=
  Bool ⊕ (V ⊕ OE B c × Fin (j - 1))

variable {B : SimpleGraph V} {c : V → Bool}

/-- Position `i` on the length-`j` path replacing `e`. At zero take its left
endpoint, and at any positive position at or beyond the end take its right endpoint. -/
def along (e : OE B c) (j i : ℕ) : AV B c j :=
  if hi : i = 0 then .inr (.inl e.val.1)
  else if hj : j ≤ i then .inr (.inl e.val.2)
  else .inr (.inr (e, ⟨i - 1, by omega⟩))

@[simp] theorem along_zero (e : OE B c) (j : ℕ) :
    along e j 0 = .inr (.inl e.val.1) := by simp [along]

theorem along_of_le (e : OE B c) {j i : ℕ} (hi : 0 < i) (hji : j ≤ i) :
    along e j i = .inr (.inl e.val.2) := by simp [along, hi.ne', hji]

@[simp] theorem along_last (e : OE B c) {j : ℕ} (hj : 0 < j) :
    along e j j = .inr (.inl e.val.2) := along_of_le e hj le_rfl

theorem along_interior (e : OE B c) {j i : ℕ} (hi : 0 < i) (hij : i < j) :
    along e j i = .inr (.inr (e, ⟨i - 1, by omega⟩)) := by
  simp [along, hi.ne', hij.not_ge]

/-- The position, measured from the false-colored end, for vertices on any leg. -/
def legIndex (B : SimpleGraph V) (c : V → Bool) (j : ℕ) : AV B c j → ℕ
  | .inl _ => 0
  | .inr (.inl v) => if c v then j else 0
  | .inr (.inr (_, k)) => k.val + 1

@[simp] theorem legIndex_along (e : OE B c) {j i : ℕ} (hi : i ≤ j) :
    legIndex B c j (along e j i) = i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp [legIndex, e.prop.1]
  · rcases hi.eq_or_lt with rfl | hij
    · simp [hi₀, legIndex, e.prop.2.1]
    · rw [along_interior e hi₀ hij]; change i - 1 + 1 = i; omega

theorem along_injOn (e : OE B c) (j : ℕ) : Set.InjOn (along e j) (Set.Iic j) := by
  intro i hi k hk hik
  simpa only [legIndex_along e hi, legIndex_along e hk] using congrArg (legIndex B c j) hik

theorem along_ne_succ (e : OE B c) {j i : ℕ} (hi : i < j) :
    along e j i ≠ along e j (i + 1) :=
  fun h => Nat.ne_of_lt (Nat.lt_succ_self i) (along_injOn e j hi.le hi h)

/-- A spoke in its outward direction or a path edge in its forward direction. -/
def ApexArc (B : SimpleGraph V) (c : V → Bool) (j : ℕ) (x y : AV B c j) : Prop :=
  (∃ v : V, x = .inl (c v) ∧ y = .inr (.inl v)) ∨
    ∃ (e : OE B c) (i : ℕ), i < j ∧ x = along e j i ∧ y = along e j (i + 1)

theorem ApexArc.ne {j : ℕ} {x y : AV B c j} (h : ApexArc B c j x y) : x ≠ y := by
  rcases h with ⟨v, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩
  · exact Sum.inl_ne_inr
  · exact along_ne_succ e hi

/-- Subdivide each oriented edge into `j` steps and add a spoke to each old vertex. -/
def apexGraph (B : SimpleGraph V) (c : V → Bool) (j : ℕ) : SimpleGraph (AV B c j) where
  Adj x y := ApexArc B c j x y ∨ ApexArc B c j y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).ne rfl⟩

theorem apexGraph_adj_iff {j : ℕ} {x y : AV B c j} :
    (apexGraph B c j).Adj x y ↔ ApexArc B c j x y ∨ ApexArc B c j y x := Iff.rfl

@[simp↓] theorem apexGraph_spoke (B : SimpleGraph V) (c : V → Bool) (j : ℕ) (v : V) :
    (apexGraph B c j).Adj (.inl (c v)) (.inr (.inl v)) := .inl (.inl ⟨v, rfl, rfl⟩)

@[simp↓] theorem apexGraph_leg (e : OE B c) (j i : ℕ) (hi : i < j) :
    (apexGraph B c j).Adj (along e j i) (along e j (i + 1)) :=
  .inl (.inr ⟨e, i, hi, rfl, rfl⟩)

@[simp↓] theorem apexGraph_leg_one (e : OE B c) :
    (apexGraph B c 1).Adj (.inr (.inl e.val.1)) (.inr (.inl e.val.2)) :=
  apexGraph_leg e 1 0 Nat.zero_lt_one

/-- To give a copy of the apex graph it suffices to give an injective placement
realizing the spokes and the forward edges of the private paths. -/
def apexCopy (B : SimpleGraph V) (c : V → Bool) (j : ℕ) {G : SimpleGraph W}
    (g : AV B c j ↪ W)
    (spoke : ∀ v, G.Adj (g (.inl (c v))) (g (.inr (.inl v))))
    (leg : ∀ e i, i < j → G.Adj (g (along e j i)) (g (along e j (i + 1)))) :
    Copy (apexGraph B c j) G := by
  have mapArc {x y} (h : ApexArc B c j x y) : G.Adj (g x) (g y) := by
    rcases h with ⟨v, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩
    · exact spoke v
    · exact leg e i hi
  exact ⟨⟨g, fun h => h.elim mapArc (fun ha => (mapArc ha).symm)⟩, g.injective⟩

end Erdos571

namespace Erdos571

variable {V W : Type*} {B : SimpleGraph V} {B' : SimpleGraph W} {c : V → Bool} {c' : W → Bool}

/-- The map on oriented edges induced by a color-preserving copy. -/
def OE.map (f : Copy B B') (hpres : ∀ v, c' (f v) = c v) : OE B c ↪ OE B' c' where
  toFun e := ⟨(f e.val.1, f e.val.2), (hpres _).trans e.prop.1,
    (hpres _).trans e.prop.2.1, f.toHom.map_adj e.prop.2.2⟩
  inj' := fun _ _ h => Subtype.ext (Prod.ext
    (f.injective (congrArg (fun x : OE B' c' => x.val.1) h))
    (f.injective (congrArg (fun x : OE B' c' => x.val.2) h)))

/-- The induced embedding fixes the two apices and sends a private vertex to
the same position in the image edge. -/
def avMap (f : Copy B B') (hpres : ∀ v, c' (f v) = c v) (j : ℕ) : AV B c j ↪ AV B' c' j :=
  .sumMap (.refl Bool) (.sumMap f.toEmbedding (.prodMap (OE.map f hpres) (.refl _)))

@[simp] theorem avMap_along (f : Copy B B') (hpres : ∀ v, c' (f v) = c v)
    (e : OE B c) (j i : ℕ) : avMap f hpres j (along e j i) = along (OE.map f hpres e) j i := by
  by_cases h₀ : i = 0
  · subst i; rfl
  · by_cases hj : j ≤ i <;> simp only [along, h₀, hj, dite_true, dite_false] <;> rfl

/-- A color-preserving graph copy lifts to the two-apex subdivisions. -/
def apexGraphMap (f : Copy B B') (hpres : ∀ v, c' (f v) = c v) (j : ℕ) :
    Copy (apexGraph B c j) (apexGraph B' c' j) :=
  apexCopy B c j (avMap f hpres j)
    (fun v => by
      change (apexGraph B' c' j).Adj (.inl (c v)) (.inr (.inl (f v)))
      rw [← hpres v]; exact apexGraph_spoke B' c' j (f v))
    (fun e i hi => by simpa only [avMap_along] using apexGraph_leg (OE.map f hpres e) j i hi)

theorem apexGraph_mono (f : Copy B B') (hpres : ∀ v, c' (f v) = c v) (j : ℕ) :
    apexGraph B c j ⊑ apexGraph B' c' j := ⟨apexGraphMap f hpres j⟩

/-- For a color-swapping copy the image edge is oriented the other way. -/
def OE.mapSwap (f : Copy B B') (hswap : ∀ v, c' (f v) = !(c v)) : OE B c ↪ OE B' c' where
  toFun e := ⟨(f e.val.2, f e.val.1), by simp [hswap, e.prop.2.1],
    by simp [hswap, e.prop.1], f.toHom.map_adj e.prop.2.2.symm⟩
  inj' := fun _ _ h => Subtype.ext (Prod.ext
    (f.injective (congrArg (fun x : OE B' c' => x.val.2) h))
    (f.injective (congrArg (fun x : OE B' c' => x.val.1) h)))

/-- A color swap interchanges the apices and reverses the coordinate on each private path. -/
def avMapSwap (f : Copy B B') (hswap : ∀ v, c' (f v) = !(c v)) (j : ℕ) :
    AV B c j ↪ AV B' c' j :=
  .sumMap Equiv.boolNot.toEmbedding
    (.sumMap f.toEmbedding (.prodMap (OE.mapSwap f hswap) Fin.revPerm.toEmbedding))

@[simp] theorem avMapSwap_along (f : Copy B B') (hswap : ∀ v, c' (f v) = !(c v))
    (e : OE B c) {j i : ℕ} (hj : 0 < j) (hi : i ≤ j) :
    avMapSwap f hswap j (along e j i) = along (OE.mapSwap f hswap e) j (j - i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · rw [along_zero, Nat.sub_zero, along_last _ hj]; rfl
  · rcases hi.eq_or_lt with rfl | hij
    · rw [along_last _ hj, Nat.sub_self, along_zero]; rfl
    · rw [along_interior e hi₀ hij, along_interior _ (by omega) (by omega)]
      have hk : (⟨i - 1, by omega⟩ : Fin (j - 1)).rev = ⟨j - i - 1, by omega⟩ :=
        Fin.ext (show j - 1 - (i - 1 + 1) = j - i - 1 by omega)
      exact congrArg (fun k => Sum.inr (Sum.inr (OE.mapSwap f hswap e, k))) hk

/-- A globally color-reversing copy also lifts, including when `j = 0`. -/
def apexGraphMapSwap (f : Copy B B') (hswap : ∀ v, c' (f v) = !(c v)) (j : ℕ) :
    Copy (apexGraph B c j) (apexGraph B' c' j) :=
  apexCopy B c j (avMapSwap f hswap j)
    (fun v => by
      change (apexGraph B' c' j).Adj (.inl (!(c v))) (.inr (.inl (f v)))
      rw [← hswap v]; exact apexGraph_spoke B' c' j (f v))
    (fun e i hi => by
      rw [avMapSwap_along f hswap e (by omega) hi.le, avMapSwap_along f hswap e (by omega) hi]
      rw [show j - i = j - (i + 1) + 1 by omega]
      exact (apexGraph_leg _ _ _ (by omega)).symm)

/-- A proper Boolean coloring on a connected graph is unique up to global negation. -/
theorem color_eq_or_swap_of_connected (hB : B.Connected) (c d : V → Bool)
    (hc : ∀ {u v}, B.Adj u v → c u ≠ c v) (hd : ∀ {u v}, B.Adj u v → d u ≠ d v) :
    (∀ v, d v = c v) ∨ (∀ v, d v = !(c v)) := by
  have step : ∀ a b x y : Bool, a ≠ b → x ≠ y → (a = x ↔ b = y) := by decide
  have agree {u v} (h : B.Reachable u v) : d u = c u ↔ d v = c v := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons h _ ih => exact (step _ _ _ _ (hd h) (hc h)).trans ih
  obtain ⟨u⟩ := hB.nonempty
  by_cases h : d u = c u
  · exact .inl fun v => (agree (hB u v)).mp h
  · exact .inr fun v => (Bool.eq_or_eq_not _ _).resolve_left ((agree (hB u v)).not.mp h)

/-- A copy of a connected graph into a two-colored host has just one orientation globally. -/
theorem copy_color_eq_or_swap (f : Copy B B') (hB : B.Connected)
    (hc : ∀ {u v}, B.Adj u v → c u ≠ c v) (hc' : ∀ {u v}, B'.Adj u v → c' u ≠ c' v) :
    (∀ v, c' (f v) = c v) ∨ (∀ v, c' (f v) = !(c v)) :=
  color_eq_or_swap_of_connected hB c (c' ∘ f) hc (fun h => hc' (f.toHom.map_adj h))

/-- Hence for connected properly colored bases, ordinary containment suffices. -/
theorem apexGraph_mono_of_connected (h : B ⊑ B') (hB : B.Connected)
    (hc : ∀ {u v}, B.Adj u v → c u ≠ c v) (hc' : ∀ {u v}, B'.Adj u v → c' u ≠ c' v)
    (j : ℕ) : apexGraph B c j ⊑ apexGraph B' c' j := by
  obtain ⟨f⟩ := h
  rcases copy_color_eq_or_swap f hB hc hc' with hp | hs
  · exact ⟨apexGraphMap f hp j⟩
  · exact ⟨apexGraphMapSwap f hs j⟩

section Biclique

variable {L R : Type*}

/-- Place a vertex into the side indexed by its color. -/
def bipartitePlacement (c : V → Bool) (l : V ↪ L) (r : V ↪ R) : V ↪ L ⊕ R where
  toFun v := if c v then .inr (r v) else .inl (l v)
  inj' := by
    intro v w h
    cases hv : c v <;> cases hw : c w <;> simp_all

theorem bipartitePlacement_apply (c : V → Bool) (l : V ↪ L) (r : V ↪ R) (v : V) :
    bipartitePlacement c l r v = if c v then .inr (r v) else .inl (l v) := rfl

@[simp] theorem bipartitePlacement_color (c : V → Bool) (l : V ↪ L) (r : V ↪ R) (v : V) :
    (bipartitePlacement c l r v).isRight = c v := by
  cases hv : c v <;> simp [bipartitePlacement_apply, hv]

/-- Embed a properly colored graph in a biclique using vertex names on each side. -/
def copyToCompleteBipartite (B : SimpleGraph V) (c : V → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) (l : V ↪ L) (r : V ↪ R) :
    Copy B (completeBipartiteGraph L R) where
  toHom := ⟨bipartitePlacement c l r, fun {v w} h => by
    have hne := hc h
    cases hv : c v <;> cases hw : c w <;> simp_all [bipartitePlacement_apply]⟩
  injective' := (bipartitePlacement c l r).injective

@[simp] theorem copyToCompleteBipartite_color (B : SimpleGraph V) (c : V → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) (l : V ↪ L) (r : V ↪ R) (v : V) :
    (copyToCompleteBipartite B c hc l r v).isRight = c v := bipartitePlacement_color c l r v

/-- A properly colored finite base gives a subgraph of the apex subdivision of `K_{|V|,|V|}`. -/
theorem apexGraph_isContained_completeBipartiteGraph [Fintype V] (B : SimpleGraph V) (c : V → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) (j : ℕ) : apexGraph B c j ⊑
      apexGraph (completeBipartiteGraph (Fin (Fintype.card V)) (Fin (Fintype.card V)))
        Sum.isRight j := by
  let l := (Fintype.equivFin V).toEmbedding
  exact apexGraph_mono (copyToCompleteBipartite B c hc l l)
    (copyToCompleteBipartite_color B c hc l l) j

/-- Version of the biclique containment using only `Finite V` and `Nat.card`. -/
theorem apexGraph_isContained_completeBipartiteGraph_natCard [Finite V] (B : SimpleGraph V)
    (c : V → Bool) (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) (j : ℕ) : apexGraph B c j ⊑
      apexGraph (completeBipartiteGraph (Fin (Nat.card V)) (Fin (Nat.card V))) Sum.isRight j := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact apexGraph_isContained_completeBipartiteGraph B c hc j

end Biclique

end Erdos571

namespace Erdos571

variable {V : Type*} {B : SimpleGraph V} {c : V → Bool}

/-- Forget the order of an oriented edge. Colors ensure that an unordered pair
can never occur in both orders. -/
def OE.toEdge (B : SimpleGraph V) (c : V → Bool) : OE B c ↪ B.edgeSet where
  toFun e := ⟨s(e.val.1, e.val.2), e.prop.2.2⟩
  inj' := by
    intro e d h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with he | he
    · exact Subtype.ext (Prod.ext he.1 he.2)
    · exact Bool.false_ne_true (e.prop.1.symm.trans ((congrArg c he.1).trans d.prop.2.1)) |>.elim

theorem OE.toEdge_surjective (B : SimpleGraph V) (c : V → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) : Function.Surjective (OE.toEdge B c) := by
  rintro ⟨s, hs⟩
  obtain ⟨⟨v, w⟩, rfl⟩ := Sym2.mk_surjective s
  change B.Adj v w at hs
  have hne := hc hs
  cases hv : c v <;> cases hw : c w
  · exact (hne (hv.trans hw.symm)).elim
  · exact ⟨⟨(v, w), hv, hw, hs⟩, rfl⟩
  · exact ⟨⟨(w, v), hw, hv, hs.symm⟩, Subtype.ext Sym2.eq_swap⟩
  · exact (hne (hv.trans hw.symm)).elim

/-- Oriented edges index all unordered edges of a properly colored base. -/
noncomputable def oeEquivEdgeSet (B : SimpleGraph V) (c : V → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) : OE B c ≃ B.edgeSet :=
  Equiv.ofBijective (OE.toEdge B c) ⟨(OE.toEdge B c).injective, OE.toEdge_surjective B c hc⟩

theorem natCard_OE (B : SimpleGraph V) (c : V → Bool) (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) :
    Nat.card (OE B c) = Nat.card B.edgeSet := Nat.card_congr (oeEquivEdgeSet B c hc)

theorem card_OE (B : SimpleGraph V) (c : V → Bool) [Fintype (OE B c)]
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) : Fintype.card (OE B c) = Nat.card B.edgeSet :=
  Nat.card_eq_fintype_card.symm.trans (natCard_OE B c hc)

theorem natCard_AV [Finite V] (B : SimpleGraph V) (c : V → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) (j : ℕ) :
    Nat.card (AV B c j) = 2 + Nat.card V + Nat.card B.edgeSet * (j - 1) := by
  rw [AV, Nat.card_sum, Nat.card_sum, Nat.card_prod, natCard_OE B c hc]
  simp [add_assoc]

end Erdos571

namespace Erdos571

variable {V : Type*} {B : SimpleGraph V} {c : V → Bool}

@[simp] theorem along_ne_apex (e : OE B c) (j i : ℕ) (b : Bool) : along e j i ≠ .inl b := by
  unfold along; split
  · exact Sum.inr_ne_inl
  · split <;> exact Sum.inr_ne_inl

theorem along_interior_eq_iff (e d : OE B c) {j i : ℕ} (h₀ : 0 < i) (h₁ : i < j) :
    along e j i = along d j i ↔ e = d := by
  simp only [along_interior _ h₀ h₁, Sum.inr.injEq, Prod.mk.injEq, and_true]

/-- Even when a leg has no private interior (`j = 1`), its consecutive vertex
pair determines the original oriented edge. -/
theorem oe_eq_of_along_step_eq (e d : OE B c) {j i : ℕ} (hi : i < j)
    (hl : along e j i = along d j i) (hr : along e j (i + 1) = along d j (i + 1)) : e = d := by
  rcases Nat.eq_zero_or_pos i with rfl | h₀
  · by_cases hj : j = 1
    · subst j
      exact Subtype.ext (Prod.ext (Sum.inl.inj (Sum.inr.inj hl)) (Sum.inl.inj (Sum.inr.inj hr)))
    · exact (along_interior_eq_iff e d (by omega) (by omega)).mp hr
  · exact (along_interior_eq_iff e d h₀ hi).mp hl

/-- Distinct spokes give distinct unordered edges. -/
def apexSpokeEmbedding (B : SimpleGraph V) (c : V → Bool) (j : ℕ) : V ↪ Sym2 (AV B c j) where
  toFun v := s(.inl (c v), .inr (.inl v))
  inj' _ _ h := by
    rcases Sym2.eq_iff.mp h with h | h
    · exact Sum.inl.inj (Sum.inr.inj h.2)
    · exact (Sum.inl_ne_inr h.1).elim

/-- The unordered path edges are indexed without repetition by an oriented
edge and a slot on its length-`j` path. -/
def apexLegEmbedding (B : SimpleGraph V) (c : V → Bool) (j : ℕ) :
    OE B c × Fin j ↪ Sym2 (AV B c j) where
  toFun t := s(along t.1 j t.2, along t.1 j (t.2.val + 1))
  inj' := by
    rintro ⟨e, i⟩ ⟨d, k⟩ h
    have pos {a b : OE B c} {p q : ℕ} (hp : p ≤ j) (hq : q ≤ j)
        (h : along a j p = along b j q) : p = q := by
      simpa only [legIndex_along a hp, legIndex_along b hq] using congrArg (legIndex B c j) h
    rcases Sym2.eq_iff.mp h with h | h
    · obtain rfl : i = k := Fin.ext (pos i.isLt.le k.isLt.le h.1)
      exact Prod.ext (oe_eq_of_along_step_eq e d i.isLt h.1 h.2) rfl
    · have h₀ := pos i.isLt.le k.isLt h.1
      have h₁ := pos i.isLt k.isLt.le h.2
      omega

theorem apexSpoke_ne_leg (B : SimpleGraph V) (c : V → Bool) (j : ℕ)
    (v : V) (t : OE B c × Fin j) : apexSpokeEmbedding B c j v ≠ apexLegEmbedding B c j t := by
  intro h
  rcases Sym2.eq_iff.mp h with he | he
  · exact along_ne_apex _ _ _ _ he.1.symm
  · exact along_ne_apex _ _ _ _ he.1.symm

/-- The full edge indexing, useful also when one restricts to a subset of the spokes. -/
def apexEdgeEmbedding (B : SimpleGraph V) (c : V → Bool) (j : ℕ) :
    (V ⊕ OE B c × Fin j) ↪ (apexGraph B c j).edgeSet := by
  let f : (V ⊕ OE B c × Fin j) ↪ Sym2 (AV B c j) :=
    ⟨Sum.elim (apexSpokeEmbedding B c j) (apexLegEmbedding B c j),
      (apexSpokeEmbedding B c j).injective.sumElim (apexLegEmbedding B c j).injective
        (apexSpoke_ne_leg B c j)⟩
  refine ⟨fun t => ⟨f t, ?_⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  rcases t with v | ⟨e, i⟩
  · exact apexGraph_spoke B c j v
  · exact apexGraph_leg e j i i.isLt

theorem apexEdgeEmbedding_surjective (B : SimpleGraph V) (c : V → Bool) (j : ℕ) :
    Function.Surjective (apexEdgeEmbedding B c j) := by
  rintro ⟨s, hs⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective s
  change ApexArc B c j x y ∨ ApexArc B c j y x at hs
  rcases hs with (⟨v, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩) | (⟨v, rfl, rfl⟩ | ⟨e, i, hi, rfl, rfl⟩)
  · exact ⟨.inl v, rfl⟩
  · exact ⟨.inr (e, ⟨i, hi⟩), rfl⟩
  · exact ⟨.inl v, Subtype.ext Sym2.eq_swap⟩
  · exact ⟨.inr (e, ⟨i, hi⟩), Subtype.ext Sym2.eq_swap⟩

/-- There are no edges besides the indexed spokes and path edges. -/
noncomputable def apexEdgeEquiv (B : SimpleGraph V) (c : V → Bool) (j : ℕ) :
    (V ⊕ OE B c × Fin j) ≃ (apexGraph B c j).edgeSet :=
  Equiv.ofBijective _ ⟨(apexEdgeEmbedding B c j).injective, apexEdgeEmbedding_surjective B c j⟩

theorem natCard_apexGraph_edgeSet [Finite V] (B : SimpleGraph V) (c : V → Bool) (j : ℕ) :
    Nat.card (apexGraph B c j).edgeSet = Nat.card V + Nat.card (OE B c) * j := by
  rw [← Nat.card_congr (apexEdgeEquiv B c j), Nat.card_sum, Nat.card_prod, Nat.card_fin]

end Erdos571

namespace Erdos571

variable {V W : Type*} {B : SimpleGraph V} {c : V → Bool} {j : ℕ}

/-- Evaluate a path family at a private vertex, converting the interior index
`0, ..., j-2` to the path position `1, ..., j-1`. -/
def pathPrivate (p : OE B c → Fin (j + 1) → W) (t : OE B c × Fin (j - 1)) : W :=
  p t.1 ⟨t.2.val + 1, by have ht := t.2.isLt; omega⟩

/-- A disjoint placement of the three types of vertices. -/
def apexPlacement (a : Bool ↪ W) (old : V ↪ W) (z : OE B c × Fin (j - 1) ↪ W)
    (hao : ∀ b v, a b ≠ old v) (haz : ∀ b t, a b ≠ z t) (hoz : ∀ v t, old v ≠ z t) :
    AV B c j ↪ W :=
  ⟨Sum.elim a (Sum.elim old z), a.injective.sumElim (old.injective.sumElim z.injective hoz)
    (by rintro b (v | t); exacts [hao b v, haz b t])⟩

/-- Copy constructor for actual length-`j` paths. It only requires injectivity
on the apices, old vertices, and private vertices separately, plus disjointness
between the three groups. Distinct paths can (and should) share branch endpoints. -/
def apexCopyOfPaths (B : SimpleGraph V) (c : V → Bool) (j : ℕ) {G : SimpleGraph W}
    (a : Bool ↪ W) (old : V ↪ W) (p : OE B c → Fin (j + 1) → W)
    (hprivate : Function.Injective (pathPrivate p))
    (hao : ∀ b v, a b ≠ old v) (hap : ∀ b t, a b ≠ pathPrivate p t)
    (hop : ∀ v t, old v ≠ pathPrivate p t)
    (first : ∀ e, p e 0 = old e.val.1) (last : ∀ e, p e (Fin.last j) = old e.val.2)
    (spoke : ∀ v, G.Adj (a (c v)) (old v))
    (step : ∀ e (k : Fin j), G.Adj (p e k.castSucc) (p e k.succ)) : Copy (apexGraph B c j) G := by
  let g := apexPlacement a old ⟨pathPrivate p, hprivate⟩ hao hap hop
  have hg (e : OE B c) (k : Fin (j + 1)) : g (along e j k.val) = p e k := by
    by_cases hz : k.val = 0
    · obtain rfl : k = 0 := Fin.ext hz
      exact (first e).symm
    · have hkj : k.val ≤ j := Nat.le_of_lt_succ k.isLt
      rcases hkj.eq_or_lt with h | h
      · obtain rfl : k = Fin.last j := Fin.ext h
        rw [Fin.val_last, along_last _ (by omega)]
        exact (last e).symm
      · rw [along_interior e (by omega) h]
        apply congrArg (p e)
        exact Fin.ext (show k.val - 1 + 1 = k.val by omega)
  refine apexCopy B c j g spoke fun e i hi => ?_
  let k : Fin j := ⟨i, hi⟩
  change G.Adj (g (along e j k.castSucc.val)) (g (along e j k.succ.val))
  rw [hg, hg]
  exact step e k

end Erdos571
