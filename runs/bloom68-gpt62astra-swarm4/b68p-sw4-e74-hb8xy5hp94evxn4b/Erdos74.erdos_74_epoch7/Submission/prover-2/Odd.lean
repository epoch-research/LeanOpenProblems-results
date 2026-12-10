import FormalConjecturesUtil

/-! Finite obstructions to a two-coloring in a graph covered by a few balls. -/

open SimpleGraph

namespace E74

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Every vertex is within `r` edges of one of the centers in `s`. -/
def RadiusCover (G : SimpleGraph V) (s : Finset V) (r : ℕ) : Prop :=
  ∀ x, ∃ a ∈ s, ∃ p : G.Walk a x, p.length ≤ r

private theorem escape_delete (x y : V) {a b : V} (p : G.Walk a b) :
    ∃ c, (c = b ∨ c = x ∨ c = y) ∧
      ∃ q : (G.deleteEdges {s(x,y)}).Walk a c, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons a b c hab p ih =>
    by_cases he : s(a,b) = s(x,y)
    · have hac : a = x ∨ a = y := (Sym2.eq_iff.mp he).elim (Or.inl ∘ And.left) (Or.inr ∘ And.left)
      exact ⟨_, Or.inr hac, .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih
      have hab' : (G.deleteEdges {s(x,y)}).Adj a b := deleteEdges_adj.mpr ⟨hab, he⟩
      exact ⟨z, hz, q.cons hab', Nat.succ_le_succ hq⟩

/-- After deleting an edge one may add its two ends to the center set without
increasing the covering radius. -/
theorem radiusCover_delete [DecidableEq V] {s : Finset V} {r : ℕ} (h : RadiusCover G s r)
    (x y : V) : RadiusCover (G.deleteEdges {s(x,y)}) (insert x (insert y s)) r := by
  intro v
  obtain ⟨a, ha, p, hp⟩ := h v
  obtain ⟨c, hc, q, hq⟩ := escape_delete x y p.reverse
  refine ⟨c, ?_, q.reverse, ?_⟩
  · rcases hc with rfl | rfl | rfl <;> simp [ha]
  · simpa using hq.trans (by simpa using hp)

/-- Transport a color along a walk, alternating at every step. -/
private def walkColor {a b : V} : G.Walk a b → Bool → Bool
  | .nil, k => k
  | .cons _ p, k => walkColor p (!k)

private theorem walkColor_eq {a b : V} (p : G.Walk a b) (q : V → Bool)
    (h : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → q x ≠ q y) :
    walkColor p (q a) = q b := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have hne := h a (by simp) b (by simp [p.start_mem_support]) hab
    have heq : (!q a) = q b := by cases ha : q a <;> cases hb : q b <;> simp_all
    rw [walkColor, heq]
    exact ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))

private theorem exists_bad (hn : ¬ G.Colorable 2) (p : V → Bool) :
    ∃ x y, G.Adj x y ∧ p x = p y := by
  by_contra! h
  exact hn ⟨Coloring.mk (fun x => finTwoEquiv.symm (p x))
    (fun {x y} hadj hxy => h x y hadj (finTwoEquiv.symm.injective hxy))⟩

/-- Bound on the total number of vertices needed to witness non-bipartiteness
in a graph with an `m`-center cover of radius `r`. -/
def oddBound (m r : ℕ) : ℕ := 2 ^ m * (2 * (r + 1))

/-- For each coloring of the centers, predict every vertex's color via a chosen
short walk from a center. Some edge violates these predictions. Retain its two
walks; the union over the finitely many center colorings is the obstruction. -/
theorem exists_small_odd {s : Finset V} {r : ℕ} (h : RadiusCover G s r) (hn : ¬ G.Colorable 2) :
    ∃ S : Finset V, S.card ≤ oddBound s.card r ∧
      ∀ q : V → Bool, ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ q x = q y := by
  classical
  choose c hc P hP using h
  let pred (A : s → Bool) (v : V) := walkColor (P v) (A ⟨c v, hc v⟩)
  choose X Y hXY hEq using fun A : s → Bool => exists_bad hn (pred A)
  let pathSet (v : V) := (P v).support.toFinset
  let badSet (A : s → Bool) := pathSet (X A) ∪ pathSet (Y A)
  let S := Finset.univ.biUnion badSet
  refine ⟨S, ?_, ?_⟩
  · have hpath (v : V) : (pathSet v).card ≤ r + 1 := calc
        _ ≤ (P v).support.length := List.toFinset_card_le _
        _ = (P v).length + 1 := (P v).length_support
        _ ≤ r + 1 := Nat.succ_le_succ (hP v)
    have hcard : ∀ A ∈ (Finset.univ : Finset (s → Bool)), (badSet A).card ≤ 2 * (r+1) := by
      intro A _
      exact (Finset.card_union_le ..).trans (by have := hpath (X A); have := hpath (Y A); omega)
    simpa [S, oddBound, Fintype.card_fun] using
      Finset.card_biUnion_le_card_mul Finset.univ badSet _ hcard
  · intro q
    by_contra! hGood
    let A : s → Bool := fun z => q z
    have hsub (v : V) (hv : v = X A ∨ v = Y A) : pathSet v ⊆ S := by
      intro z hz
      apply Finset.mem_biUnion.mpr
      exact ⟨A, Finset.mem_univ _, Finset.mem_union.mpr (hv.elim (fun h => Or.inl (h ▸ hz))
        (fun h => Or.inr (h ▸ hz)))⟩
    have hAgree (v : V) (hv : v = X A ∨ v = Y A) : pred A v = q v := by
      apply walkColor_eq
      exact fun x hx y hy hadj => hGood x (hsub v hv (by simpa [pathSet] using hx))
        y (hsub v hv (by simpa [pathSet] using hy)) hadj
    have inS (v : V) (hv : v = X A ∨ v = Y A) : v ∈ S :=
      hsub v hv (by simpa [pathSet] using (P v).end_mem_support)
    exact hGood (X A) (inS _ (Or.inl rfl)) (Y A) (inS _ (Or.inr rfl)) (hXY A)
      ((hAgree _ (Or.inl rfl)).symm.trans ((hEq A).trans (hAgree _ (Or.inr rfl))))

end E74
