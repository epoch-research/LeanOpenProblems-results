import Submission.Balls
import Submission.Glue

/-!
# Layers around the ends of short-walk transversals

At scale `i`, at most `i` edges are needed to hit the short odd loops. Take the
radius-`i` neighborhood of the ends collected up to this scale. Successive
neighborhoods include the neighbors of the preceding one. To two-color their
difference, we can work in the graph with the preceding transversal deleted:
its ends are in the inner neighborhood, and deleting its edges does not change
proximity to the collected ends.
-/

namespace E74Proof

open SimpleGraph

variable {V : Type*}

private noncomputable def ends (D : Finset (Sym2 V)) : Finset V := by
  classical exact D.biUnion Sym2.toFinset

private noncomputable def centers (D : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i + 1)).biUnion fun j => ends (D j)

private theorem centers_step (D : ℕ → Finset (Sym2 V)) (i : ℕ) :
    centers D i ⊆ centers D (i + 1) := by
  classical
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨j, Finset.range_mono (Nat.le_succ _) hj, hxj⟩

private theorem end_in_centers (D : ℕ → Finset (Sym2 V)) (i : ℕ) {x y : V}
    (h : s(x,y) ∈ D i) : x ∈ centers D i := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i),
    Finset.mem_biUnion.mpr ⟨s(x,y), h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩

private def centerBudget (i : ℕ) : ℕ := (i + 1) * (i * 2)

private theorem card_centers (D : ℕ → Finset (Sym2 V)) (hcard : ∀ i, (D i).card ≤ i) (i : ℕ) :
    (centers D i).card ≤ centerBudget i := by
  classical
  have h2 (e : Sym2 V) : e.toFinset.card ≤ 2 := by
    rw [Sym2.card_toFinset]
    split <;> decide
  have hends (j : ℕ) : (ends (D j)).card ≤ (D j).card * 2 :=
    Finset.card_biUnion_le_card_mul (D j) Sym2.toFinset 2 fun e _ => h2 e
  have hb (j : ℕ) (hj : j ∈ Finset.range (i + 1)) : (ends (D j)).card ≤ i * 2 :=
    (hends j).trans (Nat.mul_le_mul_right _ ((hcard j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  simpa only [centers, Finset.card_range, centerBudget] using
    Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) (fun j => ends (D j)) (i * 2) hb

/-- Odd walks up to this length are enough to test the next layer. -/
def lengthScale (i : ℕ) : ℕ := ballLength (centerBudget (i + 1)) (i + 1)

private theorem le_lengthScale (i : ℕ) : i ≤ lengthScale i := by
  unfold lengthScale ballLength
  omega

/-- Truncate a walk to the centers at the first deleted edge, if there is one.
The starting end of that edge is itself a center. -/
private theorem near_deleteEdges {G : SimpleGraph V} {C : Finset V} {D : Finset (Sym2 V)}
    (he : ∀ {x y : V}, s(x,y) ∈ D → x ∈ C) {x a : V} (p : G.Walk x a) (ha : a ∈ C) :
    ∃ b ∈ C, ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk x b, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, ha, .nil, le_rfl⟩
  | @cons x w a h p ih =>
    by_cases hd : s(x,w) ∈ D
    · exact ⟨x, he hd, .nil, Nat.zero_le _⟩
    · obtain ⟨b, hb, q, hq⟩ := ih ha
      exact ⟨b, hb, .cons (deleteEdges_adj.mpr ⟨h, hd⟩) q, Nat.succ_le_succ hq⟩

/-- If all length scales admit small transversals then their expanding
neighborhoods give bipartite layers, and the whole graph is finitely colorable. -/
theorem finiteColorOfTransversals (G : SimpleGraph V) (D : ℕ → Finset (Sym2 V))
    (hcard : ∀ i, (D i).card ≤ i)
    (hloops : ∀ i v (p : (G.deleteEdges (D i : Set (Sym2 V))).Walk v v),
      p.length ≤ lengthScale i → Even p.length) : G.chromaticNumber ≠ ⊤ := by
  classical
  let X (i : ℕ) : Set V := {x | ∃ a ∈ centers D i, ∃ p : G.Walk x a, p.length ≤ i}
  have end_X (i : ℕ) {x y : V} (hd : s(x,y) ∈ D i) : x ∈ X i :=
    ⟨x, end_in_centers D i hd, .nil, Nat.zero_le _⟩
  apply finiteColorOfLayers G X
  · have h0 : centers D 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (card_centers D hcard 0))
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨a, ha, _⟩
    simp only [h0, Finset.notMem_empty] at ha
  · rintro i x ⟨a, ha, p, hp⟩
    exact ⟨a, centers_step D i ha, p, Nat.le_succ_of_le hp⟩
  · rintro i x y ⟨a, ha, p, hp⟩ hxy
    exact ⟨a, centers_step D i ha, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · intro i
    let K := G.deleteEdges (D i : Set (Sym2 V))
    have near (x : V) (hx : x ∈ X (i + 1)) :
        ∃ a ∈ centers D (i + 1), ∃ q : K.Walk a x, q.length ≤ i + 1 := by
      obtain ⟨a, ha, p, hp⟩ := hx
      obtain ⟨b, hb, q, hq⟩ := near_deleteEdges (D := D i)
        (fun he => centers_step D i (end_in_centers D i he)) p ha
      exact ⟨b, hb, q.reverse, by simpa only [Walk.length_reverse] using hq.trans hp⟩
    obtain ⟨c, hc⟩ := color_near_centers K (X (i + 1) \ X i) (centers D (i + 1))
      (centerBudget (i + 1)) (i + 1) (card_centers D hcard _) (fun x hx => near x hx.1) (hloops i)
    refine ⟨c, fun {x y} hx hy hxy => hc hx hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    exact fun he => hx.2 (end_X i he)
  · -- No deleted edge has even one endpoint in the outside, at any scale.
    let outside : Set V := {v | ∀ i, v ∉ X i}
    have incl (i : ℕ) : G.induce outside →g G.deleteEdges (D i : Set (Sym2 V)) :=
      ⟨Subtype.val, fun {v w} hvw => deleteEdges_adj.mpr ⟨hvw, fun hd => v.property i (end_X i hd)⟩⟩
    apply two_colorable_iff_forall_loop_even.mpr
    intro v p
    let q := p.map (incl p.length)
    have hq : q.length = p.length := Walk.length_map _ _
    exact hq ▸ hloops p.length _ q (hq.trans_le (le_lengthScale p.length))

end E74Proof
