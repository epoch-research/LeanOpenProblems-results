import Submission.FrameStage713

/-!
# Counting failed diagonal and corner–diagonal tests

Only the four ordered corners are counted. For two diagonal directions their
four side labels determine all four corners by unique intersections. With one
corner and one diagonal fixed, the side through both lies in their common
neighborhood; once the opposite side is named, the three remaining corners
can be recorded in the neighborhoods of their respective sides.
-/

namespace Erdos713.Stage

open Finset SimpleGraph FrameInter
open scoped Classical
noncomputable section

variable {V : Type*}

namespace DiagCount

/-- Slot `b` of opposite pair `d`, in the ordering used by `Stage.side`. -/
def sideIdx (d : Fin 3) (b : Fin 2) : Fin 6 := ⟨2 * d.val + b.val, by omega⟩

/-- Which of the two opposite sides in direction `d` passes through corner `k`? -/
def through : Fin 3 → Fin 4 → Fin 2 := ![![0,0,1,1], ![0,1,0,1], ![0,1,1,0]]

/-- Side label indexed by its diagonal direction and its slot in that direction. -/
abbrev line (G : SimpleGraph V) (q : Quad V) (d : Fin 3) (b : Fin 2) : V :=
  side G q (sideIdx d b)

private def ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1), (2,3), (0,2), (1,3), (0,3), (1,2)]

private theorem side_eq_join (G : SimpleGraph V) (q : Quad V) (s : Fin 6) :
    side G q s = join G (corner q (ends s).1) (corner q (ends s).2) := by
  fin_cases s <;> rfl

private theorem side_adj_end (G : SimpleGraph V) {q : Quad V} (hc : cgood G q)
    (s : Fin 6) (k : Fin 4) (hk : k = (ends s).1 ∨ k = (ends s).2) :
    G.Adj (side G q s) (corner q k) := by
  have hn : (ends s).1 ≠ (ends s).2 := by fin_cases s <;> decide
  have h := (hc _ _ hn).2.2.join_adj
  rw [side_eq_join]
  rcases hk with rfl | rfl
  · exact h.1.symm
  · exact h.2.symm

theorem line_adj_corner (G : SimpleGraph V) {q : Quad V} (hc : cgood G q) (d : Fin 3) (k : Fin 4) :
    G.Adj (line G q d (through d k)) (corner q k) := by
  apply side_adj_end G hc
  fin_cases d <;> fin_cases k <;> decide

private theorem diag_eq_join (G : SimpleGraph V) (q : Quad V) (d : Fin 3) :
    diag G q d = join G (line G q d 0) (line G q d 1) := by
  fin_cases d <;> rfl

theorem diag_adj_line (G : SimpleGraph V) {q : Quad V} (hs : sgood G q) (d : Fin 3) (b : Fin 2) :
    G.Adj (diag G q d) (line G q d b) := by
  have hn : sideIdx d 0 ≠ sideIdx d 1 := by
    intro e
    have h := congrArg Fin.val e
    simp [sideIdx] at h
  have h := (hs _ _ hn).2.2.join_adj
  rw [diag_eq_join]
  fin_cases b
  · exact h.1.symm
  · exact h.2.symm

private theorem sideIdx_ne {i j : Fin 3} (hn : i ≠ j) (r s : Fin 2) :
    sideIdx i r ≠ sideIdx j s := by
  intro e
  apply hn
  apply Fin.ext
  have h := congrArg Fin.val e
  change 2 * i.val + r.val = 2 * j.val + s.val at h
  omega

/-- Recovery of an individual corner from its sides in two different directions. -/
theorem corner_eq_join (G : SimpleGraph V) {q : Quad V} (hc : cgood G q) (hs : sgood G q)
    {i j : Fin 3} (hn : i ≠ j) (k : Fin 4) :
    corner q k = join G (line G q i (through i k)) (line G q j (through j k)) :=
  ((hs _ _ (sideIdx_ne hn _ _)).2.2.join_eq (line_adj_corner G hc i k)
    (line_adj_corner G hc j k)).symm

private theorem quad_ext {q q' : Quad V} (e : ∀ k, corner q k = corner q' k) : q = q' :=
  Prod.ext (e 0) (Prod.ext (e 1) (Prod.ext (e 2) (e 3)))

/-- The two ordered pairs of opposite sides determine the whole ordered quadrangle. -/
theorem eq_of_line_eq (G : SimpleGraph V) {i j : Fin 3} (hn : i ≠ j) {q q' : Quad V}
    (hq : cgood G q ∧ sgood G q) (hq' : cgood G q' ∧ sgood G q')
    (hi : ∀ r, line G q i r = line G q' i r) (hj : ∀ s, line G q j s = line G q' j s) :
    q = q' := by
  apply quad_ext
  intro k
  rw [corner_eq_join G hq.1 hq.2 hn k, corner_eq_join G hq'.1 hq'.2 hn k, hi, hj]

/-- The fiber over a pair of labels after imposing the corner and side tests. -/
def fiber [Fintype V] (G : SimpleGraph V) (f g : Quad V → V) (x y : V) : Finset (Quad V) :=
  univ.filter fun q => (cgood G q ∧ sgood G q) ∧ f q = x ∧ g q = y

@[simp] theorem mem_fiber [Fintype V] {G : SimpleGraph V} {f g : Quad V → V} {x y : V}
    {q : Quad V} : q ∈ fiber G f g x y ↔ (cgood G q ∧ sgood G q) ∧ f q = x ∧ g q = y := by
  simp only [fiber, mem_filter, mem_univ, true_and]

/-- Summing bounds on the bad fibers produces exactly the weight used by `mass`. -/
private theorem sum_bad_fibers [Fintype V] (G : SimpleGraph V) (m : ℕ) (f g : Quad V → V)
    (H : ∀ x y, ¬good G x y → (fiber G f g x y).card ≤
      (1 + (G.commonNeighbors x y).ncard) * (Fintype.card V + m^2)^2) :
    (bad G (fun q => cgood G q ∧ sgood G q) f g).card ≤ bound G m := by
  let T := bad G (fun q => cgood G q ∧ sgood G q) f g
  have memT {q : Quad V} : q ∈ T ↔ (cgood G q ∧ sgood G q) ∧ ¬good G (f q) (g q) := by
    simp only [T, bad, mem_filter, mem_univ, true_and]
  have split_card : T.card = ∑ p : V × V, (T.filter fun q => (f q, g q) = p).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  change T.card ≤ _
  rw [split_card, bound, mass, sum_mul]
  apply sum_le_sum
  rintro ⟨x, y⟩ _
  by_cases h : good G x y
  · rw [if_pos h, zero_mul]
    have he : (T.filter fun q => (f q, g q) = (x, y)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hbad, heq⟩ := mem_filter.mp hq
      obtain ⟨hx, hy⟩ := Prod.mk.inj heq
      exact (memT.mp hbad).2 (hx ▸ hy ▸ h)
    rw [he, card_empty]
  · rw [if_neg h]
    apply le_trans _ (H x y h)
    apply card_le_card
    intro q hq
    obtain ⟨hbad, heq⟩ := mem_filter.mp hq
    exact mem_fiber.mpr ⟨(memT.mp hbad).1, Prod.mk.inj heq⟩

private theorem fourth_le_budget (n m : ℕ) : m^4 ≤ (n + m^2)^2 := calc
  m^4 = (m^2)^2 := by ring
  _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left ..) 2

end DiagCount

open DiagCount

/-- At a fixed pair of diagonal values it suffices to name an ordered pair of
neighbors of each value, with no multiplicity from the four intersections. -/
theorem diag_fiber_le [Fintype V] (G : SimpleGraph V) (i j : Fin 3) (hn : i ≠ j) (x y : V) :
    (fiber G (fun q => diag G q i) (fun q => diag G q j) x y).card ≤
      (G.neighborSet x).ncard^2 * (G.neighborSet y).ncard^2 := by
  let T := fiber G (fun q => diag G q i) (fun q => diag G q j) x y
  have hT (q : T) := mem_fiber.mp q.property
  let rows (q : T) (r : Fin 2) : G.neighborSet x :=
    ⟨line G q.val i r, (hT q).2.1 ▸ diag_adj_line G (hT q).1.2 i r⟩
  let cols (q : T) (s : Fin 2) : G.neighborSet y :=
    ⟨line G q.val j s, (hT q).2.2 ▸ diag_adj_line G (hT q).1.2 j s⟩
  let code (q : T) := (rows q, cols q)
  have inj : Function.Injective code := by
    intro q q' e
    obtain ⟨er, ec⟩ := Prod.mk.inj e
    exact Subtype.ext (eq_of_line_eq G hn (hT q).1 (hT q').1
      (fun r => congrArg Subtype.val (congrFun er r)) (fun s => congrArg Subtype.val (congrFun ec s)))
  simpa only [T, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective code inj

/-- Failed test between two different diagonal slots of a corner- and side-good tuple. -/
theorem diag_count [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) (i j : Fin 3) (hn : i ≠ j) :
    (bad G (fun q => cgood G q ∧ sgood G q) (fun q => diag G q i) (fun q => diag G q j)).card ≤
      bound G m := by
  apply sum_bad_fibers
  intro x y _
  calc
    _ ≤ _ := diag_fiber_le G i j hn x y
    _ ≤ m^2 * m^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (D x) 2) (Nat.pow_le_pow_left (D y) 2)
    _ = 1 * m^4 := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (fourth_le_budget _ _)

/-- Neighborhoods may use the same alphabet independently. There is no need to
extend this encoding to vertices off the neighborhood (in particular if `m = 0`). -/
private def nbrCode [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) (x : V) : G.neighborSet x ↪ Fin m :=
  (Fintype.equivFin (G.neighborSet x)).toEmbedding.trans
    (Fin.castLEEmb ((Set.fintypeCard_eq_ncard _).le.trans (D x)))

private theorem eq_of_nbrCode_eq [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) {x x' : V}
    {u : G.neighborSet x} {u' : G.neighborSet x'} (hx : x = x')
    (h : nbrCode G D x u = nbrCode G D x' u') : u.val = u'.val := by
  subst x'
  exact congrArg Subtype.val ((nbrCode G D x).injective h)

private theorem slot_cases (a b : Fin 2) : b = a ∨ b = a.rev := by
  fin_cases a <;> fin_cases b <;> decide

/-- For fixed `p,X`, choose their common side, the opposite side through `X`,
and three neighborhood labels for the corners other than `p`. -/
theorem cd_fiber_le [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) (i : Fin 4) (j : Fin 3) (p X : V) :
    (fiber G (fun q => corner q i) (fun q => diag G q j) p X).card ≤
      (G.commonNeighbors p X).ncard * ((G.neighborSet X).ncard * m^3) := by
  let T := fiber G (fun q => corner q i) (fun q => diag G q j) p X
  have hT (q : T) := mem_fiber.mp q.property
  let b := through j i
  let common (q : T) : G.commonNeighbors p X :=
    ⟨line G q.val j b, G.mem_commonNeighbors.mpr
      ⟨(hT q).2.1 ▸ (line_adj_corner G (hT q).1.1 j i).symm,
       (hT q).2.2 ▸ diag_adj_line G (hT q).1.2 j b⟩⟩
  let opposite (q : T) : G.neighborSet X :=
    ⟨line G q.val j b.rev, (hT q).2.2 ▸ diag_adj_line G (hT q).1.2 j b.rev⟩
  let pt (q : T) (k : Fin 4) : G.neighborSet (line G q.val j (through j k)) :=
    ⟨corner q.val k, line_adj_corner G (hT q).1.1 j k⟩
  let free (q : T) (t : Fin 3) : Fin m := nbrCode G D _ (pt q (i.succAbove t))
  let code (q : T) := (common q, opposite q, free q)
  have inj : Function.Injective code := by
    intro q q' e
    obtain ⟨e₀, e₁₂⟩ := Prod.mk.inj e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e₁₂
    have lines_eq (r : Fin 2) : line G q.val j r = line G q'.val j r := by
      rcases slot_cases b r with h | h
      · rw [h]; exact congrArg Subtype.val e₀
      · rw [h]; exact congrArg Subtype.val e₁
    apply Subtype.ext
    apply quad_ext
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨t, rfl⟩
    · exact (hT q).2.1.trans (hT q').2.1.symm
    · exact eq_of_nbrCode_eq G D (lines_eq _) (congrFun e₂ t)
  simpa only [T, Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective code inj

/-- Failed test between a specified corner and a specified diagonal, without
assuming any diagonal–diagonal or corner–diagonal cleanliness. -/
theorem cd_count [Fintype V] (G : SimpleGraph V) (m : ℕ)
    (D : ∀ x, (G.neighborSet x).ncard ≤ m) (i : Fin 4) (j : Fin 3) :
    (bad G (fun q => cgood G q ∧ sgood G q) (fun q => corner q i) (fun q => diag G q j)).card ≤
      bound G m := by
  apply sum_bad_fibers
  intro p X _
  calc
    _ ≤ _ := cd_fiber_le G m D i j p X
    _ ≤ (G.commonNeighbors p X).ncard * (m * m^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (D X))
    _ = (G.commonNeighbors p X).ncard * m^4 := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (fourth_le_budget _ _)

end
end Erdos713.Stage
