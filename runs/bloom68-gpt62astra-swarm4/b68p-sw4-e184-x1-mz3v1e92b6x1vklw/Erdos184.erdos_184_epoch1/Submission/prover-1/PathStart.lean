import Submission.PathSeed
import Submission.ParityForest
import Submission.FormalRethread

/-!
# A shrinking threading with few omitted edges

Lift each edge to the low clone of its smaller endpoint and the high clone of
its larger endpoint. Projection loses no edge information on this triangular
lift. We use opposite orders on the two clone layers, so that an increasing
turn in the lift gives a strictly smaller interval in the original graph.
-/

namespace EG

open SimpleGraph Function

universe u
variable {V : Type u}

/-- The clone of `x` used on the edge from `x` to `y`. -/
private def tag (r : V → ℕ) (x y : V) : V × Bool := (x, decide (r y < r x))

private def triangular (r : V → ℕ) (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj a b := G.Adj a.1 b.1 ∧ a = tag r a.1 b.1 ∧ b = tag r b.1 a.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Pull a graph on clones back to the original vertices, inspecting only
canonical lifts of edges. -/
private def project (r : V → ℕ) (R : SimpleGraph (V × Bool)) : SimpleGraph V where
  Adj x y := R.Adj (tag r x y) (tag r y x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

private def liftEdge (r : V → ℕ) : Sym2 V → Sym2 (V × Bool) :=
  Sym2.lift ⟨fun x y => s(tag r x y, tag r y x), fun _ _ => Sym2.eq_swap⟩

private theorem fst_liftEdge (r : V → ℕ) : LeftInverse (Sym2.map Prod.fst) (liftEdge r) :=
  Sym2.ind fun _ _ => rfl

private theorem liftEdge_fst {r : V → ℕ} {G : SimpleGraph V} {a b : V × Bool}
    (h : (triangular r G).Adj a b) : liftEdge r s(a.1, b.1) = s(a, b) :=
  congrArg₂ Sym2.mk h.2.1.symm h.2.2.symm

open scoped Classical in
private theorem project_card [Fintype V] (r : V → ℕ) (R : SimpleGraph (V × Bool)) :
    (project r R).edgeFinset.card ≤ R.edgeFinset.card := by
  apply Finset.card_le_card_of_injOn (liftEdge r) ?_ (fst_liftEdge r).injective.injOn
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact mem_edgeFinset.mpr (show R.Adj (tag r x y) (tag r y x) from mem_edgeFinset.mp he)

/-- The rank of a low clone increases with its original rank; the rank of a
high clone decreases. The two ranges are disjoint when all original ranks
are below `n`. -/
private def cloneRank (n : ℕ) (r : V → ℕ) (a : V × Bool) : ℕ :=
  if a.2 then n + (n - r a.1) else r a.1

private theorem cloneRank_injective {n : ℕ} {r : V → ℕ} (hr : Injective r) (hn : ∀ v, r v < n) :
    Injective (cloneRank n r) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hx := hn x
  have hy := hn y
  have hnx := Nat.sub_add_cancel hx.le
  have hny := Nat.sub_add_cancel hy.le
  cases s <;> cases t <;> simp [cloneRank] at h
  · exact Prod.ext (hr h) rfl
  · omega
  · omega
  · exact Prod.ext (hr (show r x = r y by omega)) rfl

private theorem triangular_cases {r : V → ℕ} {G : SimpleGraph V} (hr : Injective r)
    {a b : V × Bool} (h : (triangular r G).Adj a b) :
    (a.2 = false ∧ b.2 = true ∧ r a.1 < r b.1) ∨
    (a.2 = true ∧ b.2 = false ∧ r b.1 < r a.1) := by
  have ha := congrArg Prod.snd h.2.1
  have hb := congrArg Prod.snd h.2.2
  rcases lt_or_gt_of_ne (fun he => h.1.ne (hr he)) with hlt | hlt
  · exact Or.inl ⟨by simpa [tag, hlt.not_gt] using ha, by simpa [tag, hlt] using hb, hlt⟩
  · exact Or.inr ⟨by simpa [tag, hlt] using ha, by simpa [tag, hlt.not_gt] using hb, hlt⟩

private theorem between_of_rise {n : ℕ} {r : V → ℕ} {G : SimpleGraph V} (hr : Injective r)
    (hn : ∀ v, r v < n) {a b c : V × Bool} (hab : (triangular r G).Adj a b)
    (hbc : (triangular r G).Adj b c) (h : cloneRank n r a < cloneRank n r c) :
    (r a.1 < r c.1 ∧ r c.1 < r b.1) ∨ (r b.1 < r c.1 ∧ r c.1 < r a.1) := by
  obtain ⟨sa, sb, h₁⟩ | ⟨sa, sb, h₁⟩ := triangular_cases hr hab <;>
    obtain ⟨sb', sc, h₂⟩ | ⟨sb', sc, h₂⟩ := triangular_cases hr hbc
  · simp_all
  · exact Or.inl ⟨by simpa [cloneRank, sa, sc] using h, h₂⟩
  · have ha := Nat.sub_add_cancel (hn a.1).le
    have hc := Nat.sub_add_cancel (hn c.1).le
    simp [cloneRank, sa, sc] at h
    exact Or.inr ⟨h₂, by omega⟩
  · simp_all

private def seedOfThreading {n : ℕ} {r : V → ℕ} {G : SimpleGraph V}
    {H : SimpleGraph (V × Bool)} (hr : Injective r) (hn : ∀ v, r v < n)
    (hH : H ≤ triangular r G) (I : FormalRethread.Initial H (cloneRank n r)) :
    PathSeed G H.edgeSet where
  src e := (I.orient e).fst.1
  dst e := (I.orient e).snd.1
  adj e := (hH (I.orient e).adj).1
  inject := by
    intro e f hef
    have he (i : H.edgeSet) : liftEdge r s((I.orient i).fst.1, (I.orient i).snd.1) = i.val :=
      (liftEdge_fst (hH (I.orient i).adj)).trans (I.edge_eq i)
    exact Subtype.ext ((he e).symm.trans ((congrArg (liftEdge r) hef).trans (he f)))
  next := I.σ
  follows e := congrArg Prod.fst (I.follows e)
  rank := r
  bad e := cloneRank n r (I.orient (I.σ e)).snd ≤ cloneRank n r (I.orient e).fst
  shrink e h := by
    apply between_of_rise hr hn (hH (I.orient e).adj) ?_ (lt_of_not_ge h)
    rw [← I.follows e]
    exact hH (I.orient (I.σ e)).adj

open scoped Classical in
/-- All but at most `2 * card V` edges have a shrinking threading, with at
most two marked incoming edges at each original vertex. -/
theorem exists_path_seed [Fintype V] (G : SimpleGraph V) :
    ∃ K : SimpleGraph V, K ≤ G ∧ K.edgeFinset.card ≤ 2 * Fintype.card V ∧
      ∃ (E : Type u) (_ : Fintype E) (d : PathSeed G E),
        (∀ ⦃x y : V⦄, G.Adj x y → K.Adj x y ∨ ∃ e : E, s(x, y) = s(d.src e, d.dst e)) ∧
        (∀ e, ¬ K.Adj (d.src e) (d.dst e)) ∧
        ∀ v : V, (Finset.univ.filter (fun e : E => d.bad e ∧ d.dst e = v)).card ≤ 2 := by
  let r (x : V) : ℕ := (Fintype.equivFin V x).val
  have hr : Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  have hn (v : V) : r v < Fintype.card V := (Fintype.equivFin V v).isLt
  obtain ⟨H, R, hsplit, hdis, heven, hsize⟩ := exists_even_remainder (triangular r G)
  have hH : H ≤ triangular r G := le_sup_left.trans_eq hsplit
  have hR : R ≤ triangular r G := le_sup_right.trans_eq hsplit
  obtain ⟨I⟩ := FormalRethread.exists_threading H heven _ (cloneRank_injective hr hn)
  let d := seedOfThreading hr hn hH I
  refine ⟨project r R, ?_, ?_, H.edgeSet, inferInstance, d, ?_, ?_, ?_⟩
  · intro x y h
    exact (hR (show R.Adj (tag r x y) (tag r y x) from h)).1
  · exact (project_card r R).trans (by simpa [Nat.mul_comm] using hsize)
  · intro x y hxy
    have hLift : (H ⊔ R).Adj (tag r x y) (tag r y x) := by
      rw [hsplit]
      exact ⟨hxy, rfl, rfl⟩
    rcases hLift with h | h
    · let e : H.edgeSet := ⟨s(tag r x y, tag r y x), h⟩
      exact Or.inr ⟨e, congrArg (Sym2.map Prod.fst) (I.edge_eq e).symm⟩
    · exact Or.inl h
  · intro e h
    have hl := hH (I.orient e).adj
    exact (SimpleGraph.disjoint_left.mp hdis _ _ (I.orient e).adj)
      ((congrArg₂ R.Adj hl.2.1 hl.2.2).mpr h)
  · intro v
    -- At fixed original destination, different bad edges must have different clone bits.
    calc
      _ ≤ (Finset.univ : Finset Bool).card := by
        apply Finset.card_le_card_of_injOn (fun e : H.edgeSet => (I.orient e).snd.2)
          (fun _ _ => Finset.mem_univ _) ?_
        intro e he f hf hbit
        have he' := (Finset.mem_filter.mp he).2
        have hf' := (Finset.mem_filter.mp hf).2
        exact I.unique_descent he'.1 hf'.1 (Prod.ext (he'.2.trans hf'.2.symm) hbit)
      _ = 2 := by simp

end EG
