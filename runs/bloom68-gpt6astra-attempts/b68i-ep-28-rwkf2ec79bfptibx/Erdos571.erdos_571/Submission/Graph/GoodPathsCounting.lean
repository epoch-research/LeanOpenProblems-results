import Submission.Graph.GoodPathsPacking

/-! # The second-position count

All density comparisons and all path counts in this file are integral. In
particular the density supplied to `RichForcing` is exactly its stable contract.
-/

namespace Erdos571Proof.GoodPaths

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The elementary dense-row argument, with its density denominator cleared. -/
theorem dense_rows {α β : Type*} (N : Finset α) (Y : Finset β)
    (R : α → Finset β) {C : ℕ} (hR : ∀ x ∈ N, R x ⊆ Y)
    (hdense : 2 * N.card * Y.card < C * ∑ x ∈ N, (R x).card) :
    N.card ≤ C * (N.filter (fun x => Y.card ≤ C * (R x).card)).card := by
  classical
  let X := N.filter (fun x => Y.card ≤ C * (R x).card)
  have hsum : C * ∑ x ∈ N, (R x).card ≤ C * X.card * Y.card + N.card * Y.card := by
    rw [mul_sum, ← sum_filter_add_sum_filter_not N
      (fun x => Y.card ≤ C * (R x).card) (fun x => C * (R x).card)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _x ∈ X, C * Y.card := by
          apply sum_le_sum
          intro x hx
          exact Nat.mul_le_mul_left C (card_le_card (hR x (mem_filter.mp hx).1))
        _ = C * X.card * Y.card := by simp [Nat.mul_left_comm, Nat.mul_assoc]
    · calc
        _ ≤ ∑ _x ∈ N.filter (fun x => ¬ Y.card ≤ C * (R x).card), Y.card := by
          apply sum_le_sum
          intro x hx
          exact le_of_lt (Nat.lt_of_not_ge (mem_filter.mp hx).2)
        _ = (N.filter (fun x => ¬ Y.card ≤ C * (R x).card)).card * Y.card := by simp
        _ ≤ N.card * Y.card := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hp : N.card * Y.card < (C * X.card) * Y.card := by nlinarith
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hp)

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The second vertex of a positive-length path. -/
def second {j : ℕ} (hj : 1 ≤ j) (p : Path G j) : V := p ⟨1, by omega⟩

noncomputable def badPaths (f : ℕ → ℕ) (j : ℕ) : Finset (Path G j) :=
  univ.filter (Bad f)

noncomputable def badAt (f : ℕ → ℕ) {j : ℕ} (hj : 1 ≤ j) (v : V) :
    Finset (Path G j) := (badPaths f j).filter (fun p => second hj p = v)

@[simp] theorem mem_badPaths {f : ℕ → ℕ} {j : ℕ} {p : Path G j} :
    p ∈ badPaths f j ↔ Bad f p := by simp [badPaths]

@[simp] theorem mem_badAt {f : ℕ → ℕ} {j : ℕ} {hj : 1 ≤ j} {v : V} {p : Path G j} :
    p ∈ badAt f hj v ↔ Bad f p ∧ second hj p = v := by simp [badAt]

/-- The first vertex and the suffix determine the entire path. -/
theorem ext_start_suffix {j : ℕ} (hj : 1 ≤ j) {p q : Path G j}
    (hs : p.start = q.start)
    (ht : p.subpath 1 (j - 1) (by omega) = q.subpath 1 (j - 1) (by omega)) : p = q := by
  ext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext (by simpa using hi)
    simpa only [he, Path.start] using hs
  · have he := congrArg (fun t : Path G (j - 1) => t ⟨i.val - 1, by omega⟩) ht
    simpa only [Path.subpath_apply, Nat.add_sub_of_le (by omega : 1 ≤ i.val)] using he

/-- At a fixed second vertex, each ordered endpoint pair occurs at most
`f (j-1)` times, since its suffix is good. -/
theorem card_second_endpoint_fiber_le {f : ℕ → ℕ} {j : ℕ} (hj : 2 ≤ j)
    (v x y : V) (S : Finset (Path G j))
    (hS : ∀ p ∈ S, Admissible f p ∧ second (by omega) p = v) :
    (S.filter (fun p => p.start = x ∧ p.finish = y)).card ≤ f (j - 1) := by
  classical
  let T (p : Path G j) := p.subpath 1 (j - 1) (by omega)
  have hc : (S.filter (fun p => p.start = x ∧ p.finish = y)).card ≤
      (goodFiber (G := G) f (j - 1) v y).card := by
    apply card_le_card_of_injOn T
    · intro p hp
      obtain ⟨hp, hs, ht⟩ := mem_filter.mp hp
      obtain ⟨ha, hv⟩ := hS p hp
      apply mem_goodFiber.mpr
      refine ⟨ha (j - 1) (by omega) (by omega) 1 (by omega), hv, ?_⟩
      simpa [T, Path.finish, Fin.last, Nat.add_sub_of_le (by omega : 1 ≤ j)] using ht
    · intro p hp q hq he
      exact ext_start_suffix (by omega) ((mem_filter.mp hp).2.1.trans
        (mem_filter.mp hq).2.1.symm) he
  exact hc.trans (card_goodFiber_le f (j - 1) v y)

/-- Endpoints of possible suffixes; no good-path condition is imposed here. -/
noncomputable def suffixEnds (G : SimpleGraph V) (r : ℕ) (v : V) : Finset V :=
  (pathsFrom G r v).image Path.finish

theorem finish_mem_suffixEnds {f : ℕ → ℕ} {j : ℕ} (hj : 2 ≤ j) {v : V}
    {p : Path G j} (hp : p ∈ badAt f (by omega) v) :
    p.finish ∈ suffixEnds G (j - 1) v := by
  have hv := (mem_badAt.mp hp).2
  refine mem_image.mpr ⟨p.subpath 1 (j - 1) (by omega), (mem_pathsFrom G).mpr hv, ?_⟩
  simp [Path.finish, Fin.last, Nat.add_sub_of_le (by omega : 1 ≤ j)]

variable [DecidableEq V] [DecidableRel G.Adj]

theorem start_mem_neighbors {f : ℕ → ℕ} {j : ℕ} (hj : 2 ≤ j) {v : V}
    {p : Path G j} (hp : p ∈ badAt f (by omega) v) : p.start ∈ G.neighborFinset v := by
  have hv := (mem_badAt.mp hp).2
  rw [SimpleGraph.mem_neighborFinset, ← hv]
  exact (p.adjacent ⟨0, by omega⟩).symm

/-- Count bad paths by rich endpoint pairs and their bounded suffix fibers. -/
theorem card_badAt_le_rich_rows {f : ℕ → ℕ} {j M : ℕ} (hj : 2 ≤ j)
    (hproper : ∀ a, 1 ≤ a → a < j → f a ≤ f (j - 1))
    (hthreshold : M * (j - 1) ^ 2 * f (j - 1) ^ 2 < f j) (v : V) :
    (badAt (G := G) f (by omega : 1 ≤ j) v).card ≤
      f (j - 1) * ∑ x ∈ G.neighborFinset v,
        ((suffixEnds G (j - 1) v).filter (Rich G j M x)).card := by
  classical
  let S := badAt (G := G) f (by omega : 1 ≤ j) v
  let Y := suffixEnds G (j - 1) v
  let R := fun x => Y.filter (Rich G j M x)
  have hm : ∀ p ∈ S, p.start ∈ G.neighborFinset v := fun _ hp => start_mem_neighbors hj hp
  rw [card_eq_sum_card_fiberwise hm, mul_sum]
  apply sum_le_sum
  intro x hx
  have hmr : ∀ p ∈ S.filter (fun p => p.start = x), p.finish ∈ R x := by
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨finish_mem_suffixEnds hj hp, ?_⟩
    rw [← hs]
    exact rich_of_bad hj hproper hthreshold (mem_badAt.mp hp).1
  rw [card_eq_sum_card_fiberwise hmr]
  calc
    _ ≤ ∑ _y ∈ R x, f (j - 1) := by
      apply sum_le_sum
      intro y hy
      have he : (S.filter (fun p => p.start = x)).filter (fun p => p.finish = y) =
          S.filter (fun p => p.start = x ∧ p.finish = y) := by ext p; simp [and_assoc]
      rw [he]
      have hbound := card_second_endpoint_fiber_le (f := f) hj v x y S (by
        intro p hp
        obtain ⟨hp, hv⟩ := mem_badAt.mp hp
        exact ⟨hp.1, hv⟩)
      convert hbound using 1 <;> congr 1
      ext p
      simp
    _ = f (j - 1) * (R x).card := by simp [Nat.mul_comm]

/-- The integral second-position estimate. The only structural forcing
hypothesis is the corresponding instance of the `RichForcing` contract. -/
theorem card_badAt_scaled_le {U : Type*} (H : SimpleGraph U)
    {n K d j M A : ℕ} {f : ℕ → ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hj : 2 ≤ j) (hK : 1 ≤ K) (hd : 1 ≤ d) (hf : 2 ≤ f (j - 1))
    (hproper : ∀ a, 1 ≤ a → a < j → f a ≤ f (j - 1))
    (hthreshold : M * (j - 1) ^ 2 * f (j - 1) ^ 2 < f j)
    (hA : f (j - 1) ^ 2 * A ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K * d)
    (hfree : H.Free G)
    (hforce : ∀ (v : Fin n) (X Y : Finset (Fin n)),
      X ⊆ G.neighborFinset v → A ≤ X.card →
      d ^ (j - 1) ≤ f (j - 1) ^ 2 * Y.card →
      (∀ x ∈ X, Y.card ≤ f (j - 1) ^ 2 * (Y.filter (Rich G j M x)).card) →
      H.IsContained G)
    (v : Fin n) :
    f (j - 1) * (badAt (G := G) f (by omega : 1 ≤ j) v).card ≤ 2 * (K * d) ^ j := by
  classical
  let b := f (j - 1)
  let N := G.neighborFinset v
  let Y := suffixEnds G (j - 1) v
  let R := fun x => Y.filter (Rich G j M x)
  let X := N.filter (fun x => Y.card ≤ b ^ 2 * (R x).card)
  let S := badAt (G := G) f (by omega : 1 ≤ j) v
  have hR : ∀ x ∈ N, R x ⊆ Y := fun _ _ => filter_subset _ _
  have hrows : S.card ≤ b * ∑ x ∈ N, (R x).card :=
    card_badAt_le_rich_rows hj hproper hthreshold v
  have hN : N.card ≤ K * d := by simpa [N] using hmax v
  have hdN : d ≤ N.card := by simpa [N] using hmin v
  have hY : Y.card ≤ (K * d) ^ (j - 1) := by
    apply le_trans (b := (pathsFrom G (j - 1) v).card)
    · exact @Finset.card_image_le _ _ _ _ (Classical.decEq _)
    · exact card_pathsFrom_le G hmax (j - 1) v
  have hNY : N.card * Y.card ≤ (K * d) ^ j := by
    calc
      _ ≤ (K * d) * (K * d) ^ (j - 1) := Nat.mul_le_mul hN hY
      _ = (K * d) ^ j := by rw [← pow_succ']; congr 1; omega
  have hsmall : S.card ≤ b * (K * d) * Y.card := by
    calc
      _ ≤ b * ∑ x ∈ N, (R x).card := hrows
      _ ≤ b * ∑ _x ∈ N, Y.card := Nat.mul_le_mul_left _
        (sum_le_sum (fun x hx => card_le_card (hR x hx)))
      _ = b * N.card * Y.card := by simp [Nat.mul_assoc]
      _ ≤ b * (K * d) * Y.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)
  by_contra hn
  have hlarge : 2 * (K * d) ^ j < b * S.card := Nat.lt_of_not_ge hn
  have hden : d ^ (j - 1) ≤ b ^ 2 * Y.card := by
    have hdpow : (K * d) * d ^ (j - 1) ≤ (K * d) ^ j := by
      calc
        _ ≤ (K * d) * (K * d) ^ (j - 1) := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by nlinarith : d ≤ K * d) _)
        _ = (K * d) ^ j := by rw [← pow_succ']; congr 1; omega
    have hmul : (K * d) * d ^ (j - 1) ≤ (K * d) * (b ^ 2 * Y.card) := by
      have := Nat.mul_le_mul_left b hsmall
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hdense : 2 * N.card * Y.card < b ^ 2 * ∑ x ∈ N, (R x).card := by
    have := Nat.mul_le_mul_left b hrows
    nlinarith
  have hNX : N.card ≤ b ^ 2 * X.card := dense_rows N Y R hR hdense
  have hAX : A ≤ X.card := by
    have hle : b ^ 2 * A ≤ b ^ 2 * X.card := hA.trans (hdN.trans hNX)
    exact Nat.le_of_mul_le_mul_left hle (by dsimp [b]; positivity)
  apply hfree (hforce v X Y (filter_subset _ _) hAX hden ?_)
  intro x hx
  exact (mem_filter.mp hx).2

/-- Sum the uniquely determined second-vertex fibers, clearing the common
threshold denominator. -/
theorem card_badPaths_scaled_le {f : ℕ → ℕ} {j L B : ℕ} (hj : 1 ≤ j)
    (hL : L ≤ f (j - 1))
    (hsecond : ∀ v : V, f (j - 1) * (badAt (G := G) f hj v).card ≤ B) :
    L * (badPaths (G := G) f j).card ≤ Fintype.card V * B := by
  classical
  have he : (badPaths (G := G) f j).card = ∑ v : V, (badAt (G := G) f hj v).card := by
    convert card_eq_sum_card_fiberwise (s := badPaths (G := G) f j)
      (fun p hp => mem_univ (second hj p)) using 1
    apply sum_congr rfl
    intro v hv
    congr 1
    ext p
    simp [badAt]
  rw [he, mul_sum]
  calc
    _ ≤ ∑ v : V, B := by
      apply sum_le_sum
      intro v hv
      exact (Nat.mul_le_mul_right _ hL).trans (hsecond v)
    _ = Fintype.card V * B := by simp

end Erdos571Proof.GoodPaths
