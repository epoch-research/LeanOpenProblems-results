import Submission.HeavyDefs
import Submission.WeightedBiCore

/-! # A minimum-degree layer at the ends of rich routes -/

namespace Erdos571.Heavy

open Finset

/-- The avoidance budget needed to extract a core; it is independent of the route length. -/
def coreQ (L M : ℕ) : ℕ := 10 * L * (M + 1)

/-- Any finite set containing all penults of realizing routes has more than `Q` elements.
In particular the actual penults are distinct alternatives; no disjoint-prefix assumption
is needed. The penult is internal precisely because the route has at least two edges. -/
theorem Rich.lt_card_penult_cover {V : Type*} {G : SimpleGraph V} {k Q : ℕ} {x y : V}
    (h : Rich G (k + 1) Q x y) (hk : 0 < k) (P : Finset V)
    (hP : ∀ r : Route G (k + 1) x y, r.p (Fin.last k).castSucc ∈ P) : Q < P.card := by
  by_contra! hsmall
  obtain ⟨r, hdis⟩ := h P hsmall
  let i := (Fin.last k).castSucc
  have hi : i ≠ (0 : Fin (k + 2)) := fun e => hk.ne' (congrArg Fin.val e)
  have hz : r.p i ∈ r.inside := by
    simp only [Route.inside, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨i, ⟨hi, Fin.castSucc_ne_last _⟩, rfl⟩
  exact disjoint_left.mp hdis hz (hP r)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Endpoints reachable from `x` by a walk of exactly the given length. Counting just
endpoints, not walks, suffices since each start will have weight at most one at each penult. -/
private def ends (x : V) : ℕ → Finset V
  | 0 => {x}
  | k + 1 => (ends x k).biUnion (fun v => G.neighborFinset v)

private lemma card_ends_le {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ) (x : V) (k : ℕ) :
    (ends G x k).card ≤ Δ ^ k := by
  induction k with
  | zero => simp [ends]
  | succ k ih =>
    rw [ends, pow_succ]
    exact (card_biUnion_le_card_mul _ _ Δ (fun v _ => hdeg v)).trans (Nat.mul_le_mul_right Δ ih)

private lemma last_mem_ends {k : ℕ} (p : Fin (k + 1) → V) (hp : Steps G p) :
    p (Fin.last k) ∈ ends G (p 0) k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih =>
    apply mem_biUnion.mpr
    exact ⟨p (Fin.last k).castSucc, ih (fun i => p i.castSucc) (fun i => hp i.castSucc),
      (G.mem_neighborFinset _ _).mpr (hp (Fin.last k))⟩

/-- The reachable `(j-1)`-endpoints neighboring `y` cover all actual penults. -/
private lemma rich_penults {j Q : ℕ} {x y : V} (hj : 2 ≤ j) (h : Rich G j Q x y) :
    Q < ((ends G x (j - 1)).filter (G.Adj y)).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  apply h.lt_card_penult_cover (by omega)
  intro r
  have hpre := last_mem_ends G (fun l : Fin (k + 1) => r.p l.castSucc) (fun l => r.steps l.castSucc)
  exact mem_filter.mpr ⟨by simpa only [Fin.castSucc_zero, r.fst] using hpre,
    by simpa only [Fin.succ_last, r.lst] using (r.steps (Fin.last k)).symm⟩

/-- Switch from counting starts at each endpoint to endpoints for each start. -/
private lemma sum_start_counts (X : Finset V) (A : V → Finset V) :
    (∑ z, (X.filter (fun x => z ∈ A x)).card) = ∑ x ∈ X, (A x).card := by
  simpa only [bipartiteBelow, bipartiteAbove, filter_mem_eq_inter, univ_inter] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := univ) (fun x z => z ∈ A x)).symm

omit [Fintype V] in
/-- Keeping the columns of relative degree at least `1/(2L)` loses at most half of the
required incidence count. We state the estimate without division. -/
private lemma retained_incidence (X Y : Finset V) (R : V → V → Prop) [DecidableRel R]
    (L D : ℕ) (hvol : X.card * Y.card ≤ D)
    (hpairs : D ≤ ((X ×ˢ Y).filter (fun xy => R xy.1 xy.2)).card * L) :
    let d := fun y => (X.filter (fun x => R x y)).card
    D ≤ 2 * L * ∑ y ∈ Y.filter (fun y => X.card ≤ 2 * L * d y), d y := by
  intro d
  let B := Y.filter (fun y => X.card ≤ 2 * L * d y)
  have hB : B ⊆ Y := filter_subset ..
  have hcount : ((X ×ˢ Y).filter (fun xy => R xy.1 xy.2)).card = ∑ y ∈ Y, d y := by
    dsimp only [d]
    simp_rw [card_filter]
    exact sum_product_right ..
  have hbad (y : V) (hy : y ∈ Y \ B) : 2 * L * d y ≤ X.card := by
    obtain ⟨hyY, hyB⟩ := mem_sdiff.mp hy
    exact (lt_of_not_ge (fun he => hyB (mem_filter.mpr ⟨hyY, he⟩))).le
  have hloss : 2 * L * ∑ y ∈ Y \ B, d y ≤ D := calc
    _ ≤ (Y \ B).card * X.card := by rw [mul_sum]; exact sum_le_card_nsmul _ _ _ hbad
    _ ≤ Y.card * X.card := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    _ ≤ D := by rwa [mul_comm]
  rw [hcount, ← sum_sdiff hB] at hpairs
  change D ≤ 2 * L * ∑ y ∈ B, d y
  linarith only [hpairs, hloss]

/-- A dense relation of rich endpoint pairs gives a nonempty bipartite layer of minimum
degree `M`. Every surviving terminal still has many partners in the *original* set `X`. -/
theorem exists_heavy_core {j Δ M L : ℕ} (hj : 2 ≤ j) (hΔ : 1 ≤ Δ) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hdeg : ∀ v, G.degree v ≤ Δ) (X Y : Finset V) (hX : X.card ≤ Δ) (hY : Y.card ≤ Δ ^ (j - 1))
    (R : V → V → Prop) [DecidableRel R]
    (hpairs : Δ ^ j ≤ ((X ×ˢ Y).filter (fun xy => R xy.1 xy.2)).card * L)
    (hrich : ∀ x ∈ X, ∀ y ∈ Y, R x y → Rich G j (coreQ L M) x y) :
    ∃ Z Y' : Finset V, Y' ⊆ Y ∧ Z.Nonempty ∧ Y'.Nonempty ∧
      (∀ z ∈ Z, M ≤ (Y'.filter (G.Adj z)).card) ∧
      (∀ y ∈ Y', M ≤ (Z.filter (G.Adj y)).card) ∧
      (∀ y ∈ Y', X.card ≤ (2 * L) * (X.filter (fun x => R x y)).card) := by
  let d (y : V) := (X.filter (fun x => R x y)).card
  let B := Y.filter (fun y => X.card ≤ 2 * L * d y)
  have hB : B ⊆ Y := filter_subset ..
  have hpow : Δ * Δ ^ (j - 1) = Δ ^ j := by rw [← pow_succ', show j - 1 + 1 = j by omega]
  have hvol : X.card * Y.card ≤ Δ ^ j := (Nat.mul_le_mul hX hY).trans_eq hpow
  have hkeep : Δ ^ j ≤ 2 * L * ∑ y ∈ B, d y := retained_incidence X Y R L _ hvol hpairs
  -- For each `z` count starts, not prefixes: two different starts can never represent
  -- the same prefix, and multiple prefixes from the same start only need one vote.
  let W (x : V) := ends G x (j - 1)
  let N (x y : V) := (W x).filter (G.Adj y)
  let cap (z : V) := (X.filter (fun x => z ∈ W x)).card
  let mass (z y : V) := (X.filter (fun x => z ∈ N x y)).card
  have hcap (z y : V) : mass z y ≤ cap z :=
    card_le_card (monotone_filter_right _ (fun _ _ hz => (mem_filter.mp hz).1))
  have hleft : ∑ z, cap z ≤ Δ ^ j := calc
    _ = ∑ x ∈ X, (W x).card := sum_start_counts X W
    _ ≤ X.card * Δ ^ (j - 1) := sum_le_card_nsmul _ _ _ (fun x _ => card_ends_le G hdeg x _)
    _ ≤ Δ ^ j := (Nat.mul_le_mul_right _ hX).trans_eq hpow
  have hright : ∑ _y ∈ B, X.card ≤ Δ ^ j := calc
    _ = X.card * B.card := by simp [mul_comm]
    _ ≤ X.card * Y.card := Nat.mul_le_mul_left _ (card_le_card hB)
    _ ≤ Δ ^ j := hvol
  -- Count triples `(x,z,y)` column by column. All rich pairs contribute more than
  -- `coreQ L M` distinct `z`; on each edge `(z,y)` only the starts are counted.
  have hcol (y : V) (hy : y ∈ B) : coreQ L M * d y ≤ ∑ z, mass z y := calc
    _ = ∑ _x ∈ X.filter (fun x => R x y), coreQ L M := by simp [d, mul_comm]
    _ ≤ ∑ x ∈ X.filter (fun x => R x y), (N x y).card := sum_le_sum (fun x hx =>
      (rich_penults G hj (hrich x (mem_filter.mp hx).1 y (hB hy) (mem_filter.mp hx).2)).le)
    _ ≤ ∑ x ∈ X, (N x y).card := sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ z, mass z y := (sum_start_counts X (fun x => N x y)).symm
  have hmass : coreQ L M * ∑ y ∈ B, d y ≤ ∑ z, ∑ y ∈ B, mass z y := calc
    _ ≤ ∑ y ∈ B, ∑ z, mass z y := by rw [mul_sum]; exact sum_le_sum hcol
    _ = _ := sum_comm
  have hpos : 0 < L * ∑ y ∈ B, d y :=
    Nat.mul_pos hL (Nat.pos_of_mul_pos_left ((pow_pos hΔ _).trans_le hkeep))
  have hdense : M * ((∑ z, cap z) + ∑ _y ∈ B, X.card) < ∑ z, ∑ y ∈ B, mass z y := calc
    _ ≤ M * (Δ ^ j + Δ ^ j) := Nat.mul_le_mul_left _ (Nat.add_le_add hleft hright)
    _ = (2 * M) * Δ ^ j := by ring
    _ ≤ (2 * M) * (2 * L * ∑ y ∈ B, d y) := Nat.mul_le_mul_left _ hkeep
    _ = (4 * M) * (L * ∑ y ∈ B, d y) := by ring
    _ < (10 * (M + 1)) * (L * ∑ y ∈ B, d y) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ = coreQ L M * ∑ y ∈ B, d y := by unfold coreQ; ring
    _ ≤ _ := hmass
  obtain ⟨Z, _, Y', hY'B, hZ, hY', hzdeg, hydeg⟩ :=
    Upper.weighted_bipartite_core univ B mass cap (fun _ => X.card) M
      (fun z _ y _ => hcap z y) (fun _ _ _ _ => card_filter_le ..) hdense
  have hadj {z y : V} (h : 0 < mass z y) : G.Adj y z := by
    obtain ⟨x, hx⟩ := card_pos.mp h
    exact (mem_filter.mp (mem_filter.mp hx).2).2
  refine ⟨Z, Y', hY'B.trans hB, hZ, hY', ?_, ?_, fun _ hy => (mem_filter.mp (hY'B hy)).2⟩
  · intro z hz
    exact (hzdeg z hz).trans (card_le_card (monotone_filter_right _ (fun _ _ h => (hadj h).symm)))
  · intro y hy
    exact (hydeg y hy).trans (card_le_card (monotone_filter_right _ (fun _ _ h => hadj h)))

end Erdos571.Heavy
