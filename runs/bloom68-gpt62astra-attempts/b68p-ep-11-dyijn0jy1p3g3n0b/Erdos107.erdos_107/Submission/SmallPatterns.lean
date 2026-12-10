import Submission.SmallGeometry

/-!
# A finite orientation problem

A cube is a list of prescribed signs of increasing triples. A putative
counterexample must avoid three kinds of cubes: an incorrect anchor sign,
an alternating subpacket, and all the positive cyclic triples of an actual
polygon. Only sufficiency of our list of polygon orders is needed.
-/

open EuclideanGeometry

namespace Erdos107.Small

abbrev Cube := List (Nat × Bool)

def Matches (v : Nat → Bool) (c : Cube) : Prop := ∀ l ∈ c, v l.1 = l.2

def Avoids (v : Nat → Bool) (cs : List Cube) : Prop := ∀ c ∈ cs, ¬ Matches v c

private def encodeTriple {M : ℕ} (t : Fin M × Fin M × Fin M) : ℕ :=
  (finProdFinEquiv (t.1, finProdFinEquiv t.2)).val

private theorem encodeTriple_injective {M : ℕ} : Function.Injective (@encodeTriple M) :=
  Fin.val_injective.comp (finProdFinEquiv.injective.comp
    (Function.Injective.prodMap (fun _ _ h => h : Function.Injective (@id (Fin M)))
      finProdFinEquiv.injective))

private abbrev index {M : ℕ} (i j k : Fin M) := encodeTriple (i,j,k)

private noncomputable def valuation {M : ℕ} (p : Fin M → ℝ²) : ℕ → Bool :=
  Function.extend encodeTriple (fun (i,j,k) => decide (0 < turn (p i) (p j) (p k))) (fun _ => false)

@[simp] private theorem valuation_index {M : ℕ} (p : Fin M → ℝ²) (i j k : Fin M) :
    valuation p (index i j k) = decide (0 < turn (p i) (p j) (p k)) :=
  encodeTriple_injective.extend_apply _ _ (i,j,k)

/-- Literal for a positive orientation in an arbitrary order. -/
private def leftLit {M : ℕ} (i j k : Fin M) : Nat × Bool :=
  if i < j then
    if j < k then (index i j k, true)
    else if i < k then (index i k j, false) else (index k i j, true)
  else if i < k then (index j i k, false)
    else if j < k then (index j k i, true) else (index k j i, false)

private theorem leftLit_sound {M : ℕ} {p : Fin M → ℝ²}
    (hnz : ∀ i j k, i < j → j < k → turn (p i) (p j) (p k) ≠ 0)
    {i j k : Fin M} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h : valuation p (leftLit i j k).1 = (leftLit i j k).2) : 0 < turn (p i) (p j) (p k) := by
  have pos {a b c : Fin M} (h : 0 < turn (p a) (p b) (p c)) :
      0 < turn (p b) (p c) (p a) ∧ 0 < turn (p c) (p a) (p b) := by
    exact ⟨(turn_cycle ..).symm ▸ h, (turn_cycle ..) ▸ h⟩
  have neg {a b c : Fin M} (hab : a < b) (hbc : b < c) (h : ¬ 0 < turn (p a) (p b) (p c)) :
      0 < turn (p a) (p c) (p b) ∧ 0 < turn (p b) (p a) (p c) ∧ 0 < turn (p c) (p b) (p a) := by
    have hn := lt_of_le_of_ne (le_of_not_gt h) (hnz a b c hab hbc)
    have hs : 0 < turn (p a) (p c) (p b) := by rw [turn_swap]; exact neg_pos.mpr hn
    exact ⟨hs, (pos hs).2, (pos hs).1⟩
  unfold leftLit at h
  split_ifs at h <;> simp only [valuation_index, decide_eq_true_eq, decide_eq_false_iff_not] at h
  · exact h
  · exact (neg (by omega) (by omega) h).1
  · exact (pos h).1
  · exact (neg (by omega) (by omega) h).2.1
  · exact (pos h).2
  · exact (neg (by omega) (by omega) h).2.2

/-- Increasing triples of positions in a candidate polygon order. -/
private def triples (n : ℕ) : List (Fin n × Fin n × Fin n) := do
  let i ← List.finRange n
  let j ← List.finRange n
  let k ← List.finRange n
  guard (i < j ∧ j < k)
  return (i,j,k)

private theorem mem_triples {n : ℕ} {i j k : Fin n} (h : i < j) (h' : j < k) :
    (i,j,k) ∈ triples n := by simp [triples, guard, h, h']

private def cycleCube {M n : ℕ} (q : Fin n → Fin M) : Cube :=
  (triples n).map fun (i,j,k) => leftLit (q i) (q j) (q k)

private theorem cycle_sound {M n : ℕ} (hn : 3 ≤ n) (p : Fin M ↪ ℝ²) {P : Set ℝ²}
    (hm : ∀ i, p i ∈ P) (hz : ∀ i j k, i < j → j < k → turn (p i) (p j) (p k) ≠ 0)
    (q : Fin n → Fin M) (hq : Function.Injective q) (h : Matches (valuation p) (cycleCube q)) :
    HasConvexNGon n P := by
  apply ngon_of_cycle hn ((⟨q,hq⟩ : Fin n ↪ Fin M).trans p) (fun _ => hm _)
  intro i j k hij hjk
  apply leftLit_sound hz (hq.ne hij.ne) (hq.ne hjk.ne) (hq.ne (hij.trans hjk).ne)
  exact h _ (List.mem_map_of_mem (f := fun (u : Fin n × Fin n × Fin n) =>
    leftLit (q u.1) (q u.2.1) (q u.2.2)) (mem_triples hij hjk))

/-- Partition the interior indices between the two boundary chains. -/
private def splits {α : Type} : List α → List (List α × List α)
  | [] => [([],[])]
  | a::as => (splits as).flatMap fun (l,r) => [(a::l,r),(l,a::r)]

private def boundaryOrders {α : Type} : List α → List (List α)
  | [] => []
  | a::as => (splits as.dropLast).map fun (l,r) => a :: l ++ [as.getLastD a] ++ r.reverse

private def polygons (N n : ℕ) : List Cube :=
  ((List.finRange (N+1)).sublistsLen n).flatMap fun S => (boundaryOrders S).flatMap fun L =>
    let q (i : Fin n) := L[i.val]?.getD 0
    if Function.Injective q then [cycleCube q] else []

private def alternations (a b c : ℕ) : List Cube :=
  [[(a,true),(b,false),(c,true)], [(a,false),(b,true),(c,false)]]

private def packets (N : ℕ) : List Cube :=
  ((List.finRange N).sublistsLen 4).flatMap fun
  | [a,b,c,d] =>
    if a < b ∧ b < c ∧ c < d then
      let key (i j k : Fin N) := index i.succ j.succ k.succ
      let A := key a b c; let B := key a b d; let C := key a c d; let D := key b c d
      alternations A B C ++ alternations A B D ++ alternations A C D ++ alternations B C D
    else []
  | _ => []

private def anchors (N : ℕ) : List Cube :=
  (List.finRange N).flatMap fun i => (List.finRange N).flatMap fun j =>
    if i < j then [[(index 0 i.succ j.succ, false)]] else []

/-- The counterexample cubes for `N+1` points and target `n`. -/
def cubes (N n : ℕ) := anchors N ++ packets N ++ polygons N n

private theorem avoids_alt {v : ℕ → Bool} {a b c : ℕ}
    (h : Between (v a = true) (v b = true) (v c = true)) : Avoids v (alternations a b c) := by
  simp only [Avoids, alternations, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, Matches] at *
  unfold Between at h
  grind

private theorem avoids_packets {N : ℕ} (p : Fin (N+1) ↪ ℝ²)
    (hp : ∀ a b c d : Fin N, a < b → b < c → c < d →
      let T (i j k : Fin N) := 0 < turn (p i.succ) (p j.succ) (p k.succ)
      Packet (T a b c) (T a b d) (T a c d) (T b c d)) : Avoids (valuation p) (packets N) := by
  intro x hx
  simp only [packets, List.mem_flatMap] at hx
  obtain ⟨s, _, hs⟩ := hx
  split at hs
  next a b c d _ =>
    by_cases hh : a < b ∧ b < c ∧ c < d
    · have H := hp a b c d hh.1 hh.2.1 hh.2.2
      let key (i j k : Fin N) := index i.succ j.succ k.succ
      have H' : Packet (valuation p (key a b c)) (valuation p (key a b d))
          (valuation p (key a c d)) (valuation p (key b c d)) := by simpa [key] using H
      simp [hh] at hs
      rcases hs with h|h|h|h
      · exact avoids_alt H'.1 _ h
      · exact avoids_alt H'.2.1 _ h
      · exact avoids_alt H'.2.2.1 _ h
      · exact avoids_alt H'.2.2.2 _ h
    · simp [hh] at hs
  next => simp at hs

/-- Given a refutation of the finite problem, extract the geometric upper bound. -/
theorem of_refutation {N n : ℕ} (hn : 3 ≤ n) (refute : ∀ v, ¬ Avoids v (cubes N n))
    (P : Finset ℝ²) (hc : P.card = N+1) (hg : NonTrilinear (P : Set ℝ²)) : HasConvexNGon n P := by
  classical
  obtain ⟨p,hm,hz,ha,hp⟩ := enumerate hc hg
  by_contra hbad
  apply refute (valuation p)
  intro c h
  simp only [cubes, List.mem_append] at h
  rcases h with (h|h)|h
  · simp only [anchors, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨i,j,h⟩ := h
    split at h
    next hij =>
      simp only [List.mem_singleton] at h
      subst c
      simpa [Matches] using ha i j hij
    next => simp at h
  · exact avoids_packets p hp _ h
  · simp only [polygons, List.mem_flatMap] at h
    obtain ⟨S, _, L, _, h⟩ := h
    split at h
    next hi =>
      simp only [List.mem_singleton] at h
      subst c
      exact fun hmch => hbad (cycle_sound hn p hm hz _ hi hmch)
    next => simp at h

end Erdos107.Small
