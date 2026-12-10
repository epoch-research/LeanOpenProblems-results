import Submission.Seq

/-! # Fitting capped patterns into a properly two-colored graph

The designated coloring alternates along each subdivided edge of a cap. If the
original pattern has an edge, its two ends link the two hubs. This forces any
other proper Boolean coloring to agree everywhere, up to one global flip.
-/

namespace E571.Pat

variable (P : Pat)

theorem start_stop_colors (hb : P.Bip) (e : P.E) :
    P.col (P.start e) = false ∧ P.col (P.stop e) = true := by
  have h := hb e
  cases hl : P.col (P.l e) <;> cases hr : P.col (P.r e) <;> simp_all [start, stop]

@[simp] theorem col_start (hb : P.Bip) (e : P.E) : P.col (P.start e) = false :=
  (P.start_stop_colors hb e).1

@[simp] theorem col_stop (hb : P.Bip) (e : P.E) : P.col (P.stop e) = true :=
  (P.start_stop_colors hb e).2

@[simp] theorem node_zero (k : ℕ) (e : P.E) :
    P.node k e 0 = .inr (.inl (P.start e)) := by
  simp [node]

@[simp] theorem node_inner {k : ℕ} (e : P.E) (j : Fin k) :
    P.node k e j.succ.castSucc = .inr (.inr (e, j)) := by
  simp [node, Fin.ext_iff, j.isLt]

@[simp] theorem node_last (k : ℕ) (e : P.E) :
    P.node k e (Fin.last (k + 1)) = .inr (.inl (P.stop e)) := by
  simp [node, Fin.ext_iff]

private theorem position_cases {k : ℕ} (i : Fin (k + 2)) :
    i = 0 ∨ (∃ j : Fin k, i = j.succ.castSucc) ∨ i = Fin.last (k + 1) := by
  refine Fin.cases (.inl rfl) (fun t => ?_) i
  exact Fin.lastCases (.inr (.inr rfl)) (fun j => .inr (.inl ⟨j, rfl⟩)) t

/-- The cap colors the odd positions of each oriented subdivided edge `true`. -/
theorem cap_col_node (k : ℕ) (hb : P.Bip) (e : P.E) (i : Fin (k + 2)) :
    (P.cap k).col (P.node k e i) = decide (i.val % 2 = 1) := by
  rcases position_cases i with rfl | ⟨j, rfl⟩ | rfl
  · simp [cap, P.col_start hb, oldCol]
  · rw [node_inner]
    change decide (j.val % 2 = 0) = decide ((j.val + 1) % 2 = 1)
    rw [decide_eq_decide]
    omega
  · rw [node_last]
    change oldCol k (P.col (P.stop e)) = decide ((k + 1) % 2 = 1)
    simp only [P.col_stop hb, oldCol, Bool.and_true, decide_eq_decide]
    omega

theorem cap_bip (k : ℕ) (hb : P.Bip) : (P.cap k).Bip := by
  rintro (⟨e, i⟩ | v)
  · change (P.cap k).col (P.node k e i.castSucc) ≠ (P.cap k).col (P.node k e i.succ)
    simp only [P.cap_col_node k hb, Fin.val_castSucc, Fin.val_succ, ne_eq, decide_eq_decide]
    omega
  · change (!(oldCol k (P.col v))) ≠ oldCol k (P.col v)
    simp

/-- An edge-invariant predicate on the cap is determined by its value at the false hub. -/
private theorem cap_iff_hub (k : ℕ) (hb : P.Bip) (he : Nonempty P.E) (A : P.CapV k → Prop)
    (step : ∀ e : (P.cap k).E, A ((P.cap k).l e) ↔ A ((P.cap k).r e)) :
    ∀ v, A (.inl false) ↔ A v := by
  have spoke (v : P.V) : A (.inl (P.col v)) ↔ A (.inr (.inl v)) := step (.inr v)
  have along (e : P.E) (i : Fin (k + 2)) : A (.inl false) ↔ A (P.node k e i) := by
    induction i using Fin.induction with
    | zero => simpa only [node_zero, P.col_start hb] using spoke (P.start e)
    | succ j ih => exact ih.trans (step (.inl (e, j)))
  obtain ⟨e⟩ := he
  have hubs (b : Bool) : A (.inl false) ↔ A (.inl b) := by
    cases b with
    | false => exact Iff.rfl
    | true =>
      have hlast := along e (Fin.last (k + 1))
      have hstop := spoke (P.stop e)
      rw [node_last] at hlast
      rw [P.col_stop hb] at hstop
      exact hlast.trans hstop.symm
  rintro (b | (v | ⟨e', j⟩))
  · exact hubs b
  · exact (hubs _).trans (spoke v)
  · simpa only [node_inner] using along e' j.succ.castSucc

/-- An edge-preserving embedding of a nonempty-edge cap into a properly two-colored
host fits the designated coloring, up to a global flip. -/
theorem cap_fits (k : ℕ) (hb : P.Bip) (he : Nonempty P.E)
    {X : Type} {G : SimpleGraph X} {s : X → Bool} (f : (P.cap k).V ↪ X)
    (h : ∀ e, G.Adj (f ((P.cap k).l e)) (f ((P.cap k).r e)))
    (hs : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) : (P.cap k).Fits G s := by
  refine ⟨f, h, ?_⟩
  let A (v : P.CapV k) : Prop := s (f v) = (P.cap k).col v
  have step (e : (P.cap k).E) : A ((P.cap k).l e) ↔ A ((P.cap k).r e) := by
    dsimp only [A]
    rw [Bool.eq_not_of_ne (hs (h e)), Bool.eq_not_of_ne (P.cap_bip k hb e), Bool.not_inj_iff]
  have hconst := P.cap_iff_hub k hb he A step
  by_cases ha : A (.inl false)
  · exact Or.inl fun v => (hconst v).mp ha
  · exact Or.inr fun v => Bool.eq_not_of_ne (fun hv => ha ((hconst v).mpr hv))

/-- The `j`-th interior of the path for `e` is its vertex at position `j + 1`.
The product domain indexes all interiors of the cap, and is empty when `k = 0`. -/
def capInterior {X : Type} {k : ℕ} (paths : P.E → Seq X (k + 1)) (q : P.E × Fin k) : X :=
  paths q.1 q.2.succ.castSucc

/-- Assemble a fit from the old vertices, two hubs, and paths indexed by the old
edges. Paths may share old endpoints; only their tagged interiors must be fresh. -/
theorem cap_fits_paths (k : ℕ) (hb : P.Bip) (he : Nonempty P.E)
    {X : Type} {G : SimpleGraph X} {s : X → Bool}
    (old : P.V → X) (hubs : Bool → X) (paths : P.E → Seq X (k + 1))
    (hold : Function.Injective old) (hhubs : Function.Injective hubs)
    (hpath : ∀ e, Seq.path G (paths e))
    (hfirst : ∀ e, Seq.first (paths e) = old (P.start e))
    (hlast : ∀ e, Seq.last (paths e) = old (P.stop e))
    (hspoke : ∀ v, G.Adj (hubs (P.col v)) (old v))
    (hinner : Function.Injective (P.capInterior paths))
    (hOldHubs : Disjoint (Set.range old) (Set.range hubs))
    (hOldInner : Disjoint (Set.range old) (Set.range (P.capInterior paths)))
    (hHubsInner : Disjoint (Set.range hubs) (Set.range (P.capInterior paths)))
    (hs : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) : (P.cap k).Fits G s := by
  let f : (P.cap k).V ↪ X := ⟨Sum.elim hubs (Sum.elim old (P.capInterior paths)), by
    refine hhubs.sumElim (hold.sumElim hinner (Set.disjoint_range_iff.mp hOldInner)) ?_
    rintro b (v | q)
    · exact Set.disjoint_range_iff.mp hOldHubs.symm b v
    · exact Set.disjoint_range_iff.mp hHubsInner b q⟩
  have fnode (e : P.E) (i : Fin (k + 2)) : f (P.node k e i) = paths e i := by
    rcases position_cases i with rfl | ⟨j, rfl⟩ | rfl
    · rw [node_zero]
      exact (hfirst e).symm
    · rw [node_inner]
      rfl
    · rw [node_last]
      exact (hlast e).symm
  refine P.cap_fits k hb he f ?_ hs
  rintro (⟨e, i⟩ | v)
  · change G.Adj (f (P.node k e i.castSucc)) (f (P.node k e i.succ))
    simpa only [fnode] using (hpath e).2 i
  · exact hspoke v

end E571.Pat
