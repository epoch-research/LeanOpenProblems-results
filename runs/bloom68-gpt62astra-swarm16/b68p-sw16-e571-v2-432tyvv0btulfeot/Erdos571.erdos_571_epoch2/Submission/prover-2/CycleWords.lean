import Submission.PathMoments

/-! Counting based cyclic words and cyclic words with a collision at two fixed positions. -/

namespace Erdos571.Theta

open SimpleGraph
open scoped Fin.NatCast

variable {V : Type*} (G : SimpleGraph V)

/-- A cyclically indexed graph walk, with its starting position distinguished. -/
abbrev CycleWord (N : ℕ) [NeZero N] :=
  {c : Fin N → V // ∀ i : Fin N, G.Adj (c i) (c (i + 1))}

/-- A length-`l` walk from `x` to `y`, represented by its vertices. -/
abbrev PathWord (l : ℕ) (x y : V) :=
  {p : Fin (l + 1) → V // p 0 = x ∧ p (Fin.last l) = y ∧
    ∀ i : Fin l, G.Adj (p i.castSucc) (p i.succ)}

noncomputable instance cycleWordFintype [Finite V] (N : ℕ) [NeZero N] :
    Fintype (CycleWord G N) := Fintype.ofFinite _

noncomputable instance pathWordFintype [Finite V] (l : ℕ) (x y : V) :
    Fintype (PathWord G l x y) := Fintype.ofFinite _

section Paths

variable {G} {l : ℕ} {x y : V}

/-- The mathlib walk encoded by a path word. -/
def pathWordWalk (p : PathWord G l x y) : G.Walk x y :=
  let hn : List.ofFn p.val ≠ [] := by simp
  let hc : (List.ofFn p.val).IsChain G.Adj :=
    List.isChain_ofFn.mpr fun i hi ↦ p.property.2.2 ⟨i, by omega⟩
  (Walk.ofSupport _ hn hc).copy
    (by rw [List.head_ofFn]; exact p.property.1)
    (by rw [List.getLast_ofFn_succ]; exact p.property.2.1)

@[simp] lemma pathWordWalk_support (p : PathWord G l x y) :
    (pathWordWalk p).support = List.ofFn p.val := by simp [pathWordWalk]

@[simp] lemma pathWordWalk_length (p : PathWord G l x y) : (pathWordWalk p).length = l := by
  simp [pathWordWalk]

@[simp] lemma pathWordWalk_getVert (p : PathWord G l x y) (i : Fin (l+1)) :
    (pathWordWalk p).getVert i.val = p.val i := by
  rw [Walk.getVert_eq_support_getElem _ (by have := i.isLt; simp; omega)]
  simp only [pathWordWalk_support, List.getElem_ofFn]

/-- Indexed path words are precisely mathlib walks of the indicated length. -/
def pathWordEquivWalk : PathWord G l x y ≃ {w : G.Walk x y // w.length = l} where
  toFun p := ⟨pathWordWalk p, pathWordWalk_length p⟩
  invFun w := ⟨fun i ↦ w.1.getVert i.val, w.1.getVert_zero,
    by simpa only [Fin.val_last, ← w.2] using w.1.getVert_length,
    fun i ↦ w.1.adj_getVert_succ (by rw [w.2]; exact i.isLt)⟩
  left_inv p := Subtype.ext (funext (pathWordWalk_getVert p))
  right_inv w := by
    apply Subtype.ext
    apply Walk.ext_getVert_le_length (by simp [w.2])
    intro i hi
    have hil : i < l + 1 := by simpa using hi
    exact pathWordWalk_getVert _ ⟨i, hil⟩

end Paths

lemma card_pathWord [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (l : ℕ) (x y : V) :
    Fintype.card (PathWord G l x y) = ((G.adjMatrix ℕ)^l) x y := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact Fintype.card_congr pathWordEquivWalk

section Cycles

variable {G} {N : ℕ} [NeZero N]

/-- Read `l` consecutive edges of a cyclic word starting at `i`. -/
def cycleSegment (c : CycleWord G N) (i : Fin N) (l : ℕ) {x y : V}
    (hx : c.1 i = x) (hy : c.1 (i + (l : Fin N)) = y) : PathWord G l x y :=
  ⟨fun t ↦ c.1 (i + (t.val : Fin N)), by simpa using hx, hy, fun t ↦ by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]
      using c.2 (i + (t.val : Fin N))⟩

private lemma closedWord_mod (p : Fin (N + 1) → V) (hp : p 0 = p (Fin.last N))
    (t : Fin (N + 1)) : p ((t.val : Fin N).castSucc) = p t := by
  induction t using Fin.lastCases with
  | last => simpa using hp
  | cast t => simp

/-- Cutting at position zero gives a based closed path, and this is reversible. -/
def cycleWordEquivClosed : CycleWord G N ≃ (Σ x : V, PathWord G N x x) where
  toFun c := ⟨c.1 0, cycleSegment c 0 N rfl (by simp)⟩
  invFun s := ⟨fun i ↦ s.2.1 i.castSucc, fun i ↦ by
    have h := closedWord_mod s.2.1 (s.2.2.1.trans s.2.2.2.1.symm) i.succ
    have e : s.2.1 (i+1).castSucc = s.2.1 i.succ := by simpa using h
    change G.Adj (s.2.1 i.castSucc) (s.2.1 (i+1).castSucc)
    rw [e]
    exact s.2.2.2.2 i⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    simp [cycleSegment]
  right_inv s := by
    rcases s with ⟨x, p, hx, hy, hp⟩
    subst x
    apply Sigma.subtype_ext (by simp)
    funext t
    simpa [cycleSegment] using closedWord_mod p hy.symm t

end Cycles

lemma card_cycleWord [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (N : ℕ) [NeZero N] :
    Fintype.card (CycleWord G N) = ∑ x, ((G.adjMatrix ℕ)^N) x x := by
  rw [Fintype.card_congr (cycleWordEquivClosed (G := G) (N := N)), Fintype.card_sigma]
  simp only [card_pathWord]

section Collisions

variable {N : ℕ} [NeZero N]

/-- Cut a word which repeats its vertex at `i` and `j` into two closed paths. -/
private def collisionCut (i j : Fin N) (a b : ℕ)
    (ha : i + (a : Fin N) = j) (hb : j + (b : Fin N) = i)
    (c : {c : CycleWord G N // c.1 i = c.1 j}) :
    Σ x : V, PathWord G a x x × PathWord G b x x :=
  ⟨c.1.1 i,
    cycleSegment c.1 i a rfl (by rw [ha]; exact c.2.symm),
    cycleSegment c.1 j b c.2.symm (by rw [hb])⟩

private lemma collisionCut_injective (i j : Fin N) (a b : ℕ) (hlen : a + b = N)
    (ha : i + (a : Fin N) = j) (hb : j + (b : Fin N) = i) :
    Function.Injective (collisionCut G i j a b ha hb) := by
  intro c d h
  apply Subtype.ext
  apply Subtype.ext
  funext m
  let n := (m - i).val
  have hn : n < N := (m - i).isLt
  have he : i + (n : Fin N) = m := by simp [n]
  by_cases hn₁ : n ≤ a
  · let t : Fin (a+1) := ⟨n, by omega⟩
    have e := congrArg (fun s : Σ x : V, PathWord G a x x × PathWord G b x x => s.2.1.1 t) h
    change c.1.1 (i + (n : Fin N)) = d.1.1 (i + (n : Fin N)) at e
    rwa [he] at e
  · let t : Fin (b+1) := ⟨n-a, by omega⟩
    have e := congrArg (fun s : Σ x : V, PathWord G a x x × PathWord G b x x => s.2.2.1 t) h
    change c.1.1 (j + ((n-a : ℕ) : Fin N)) = d.1.1 (j + ((n-a : ℕ) : Fin N)) at e
    have he' : j + ((n-a : ℕ) : Fin N) = m := by
      rw [← ha, add_assoc, ← Nat.cast_add, show a+(n-a) = n by omega, he]
    rwa [he'] at e

/-- A collision at two fixed positions can be counted by two shorter rooted closed paths
whose positive lengths sum to the full length. -/
lemma card_collision_le_split [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (i j : Fin N) (hij : i ≠ j) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b = N ∧
      Fintype.card {c : CycleWord G N // c.1 i = c.1 j} ≤
        ∑ x, ((G.adjMatrix ℕ)^a) x x * ((G.adjMatrix ℕ)^b) x x := by
  let a := (j-i).val
  let b := N-a
  have hlt : a < N := (j-i).isLt
  have hlen : a + b = N := by dsimp [b]; omega
  have ha : i + (a : Fin N) = j := by simp [a]
  have hb : j + (b : Fin N) = i := by rw [← ha, add_assoc, ← Nat.cast_add, hlen]; simp
  have hpa : 0 < a := by
    by_contra! hn
    have h₀ : a = 0 := by omega
    exact hij (by simpa [h₀] using ha)
  refine ⟨a, b, hpa, by omega, hlen, ?_⟩
  have h := Fintype.card_le_of_injective _ (collisionCut_injective G i j a b hlen ha hb)
  simpa only [Fintype.card_sigma, Fintype.card_prod, card_pathWord] using h

end Collisions

/-- In a graph of positive minimum degree and maximum degree at most `D`, a specified
collision in a length-`2*k` word costs at most `D` times the previous even mass. -/
lemma card_collision_le_mass [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {k D : ℕ} [NeZero (2*k)] (hpos : ∀ u, 0 < G.degree u) (hD : ∀ u, G.degree u ≤ D)
    (i j : Fin (2*k)) (hij : i ≠ j) :
    Fintype.card {c : CycleWord G (2*k) // c.1 i = c.1 j} ≤
      D * mass (G.adjMatrix ℕ) (k-1) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := card_collision_le_split G i j hij
  have hdeg (u : V) : moment (G.adjMatrix ℕ) u 1 = G.degree u := by
    simpa only [moment, mul_one, pow_two, Nat.cast_id] using G.adjMatrix_mul_self_apply_self (α := ℕ) u
  apply h.trans
  rw [mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  exact (split_bound (G.adjMatrix ℕ) G.isSymm_adjMatrix u (hdeg u ▸ hpos u) (by simp)
    ha hb hab).trans (Nat.mul_le_mul_right _ ((hdeg u).le.trans (hD u)))

end Erdos571.Theta
