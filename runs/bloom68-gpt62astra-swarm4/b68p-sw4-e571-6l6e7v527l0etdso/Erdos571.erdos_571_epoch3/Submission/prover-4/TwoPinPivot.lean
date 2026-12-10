import Submission.TwoPinInterface

/-!
# Extracting a rich pivot from a dense family of ample paths

At a fixed second vertex `v`, the suffix of a path starts at `v`. Bounding
suffixes with both endpoints fixed controls the multiplicity of each endpoint
pair, while bounding all walks starting at `v` controls the number of columns.
-/

open Finset Erdos571.UpperPathCount Erdos571.UpperThetaAssembly

namespace Erdos571.TwoPin

variable {V : Type*} [Fintype V]

/-- Removing the first coordinate of a segment gives a segment of the same original family. -/
private theorem tail_mem_segments {m n : ℕ} {P : Finset (Fin (m + 1) → V)}
    {q : Fin (n + 1 + 1) → V} (hq : q ∈ segments P (n + 1)) :
    Fin.tail q ∈ segments P n := by
  have h : Fin.tail q = slice q 1 (j := n) (by omega) := by
    funext i
    apply congrArg q
    exact Fin.ext (Nat.add_comm _ _)
  obtain ⟨p, hp, s, hs, rfl⟩ := mem_segments.mp hq
  rw [h, slice_slice]
  exact mem_segments.mpr ⟨p, hp, s + 1, _, rfl⟩

/-- With the first label fixed, the tail determines the path. If the second and last
labels are also fixed, the shorter segment bound therefore bounds the whole fiber. -/
private theorem pinned_fiber_le {m n L : ℕ} {P : Finset (Fin (m + 1) → V)}
    (T : Finset (Fin (n + 1 + 1) → V)) (hT : T ⊆ segments P (n + 1))
    (hsmall : SegBound P n L) {x v y : V}
    (hlabels : ∀ q ∈ T, q 0 = x ∧ Fin.tail q 0 = v ∧ q (Fin.last (n + 1)) = y) :
    T.card ≤ L := by
  refine (card_le_card_of_injOn (t := ends (segments P n) v y) (fun q => Fin.tail q) ?_ ?_).trans
    (hsmall v y)
  · intro q hq
    exact mem_ends.mpr ⟨tail_mem_segments (hT hq), (hlabels q hq).2⟩
  · intro p hp q hq he
    funext i
    exact Fin.cases ((hlabels p hp).1.trans (hlabels q hq).1.symm) (fun k => congrFun he k) i

open scoped Classical in
/-- A pinned family maps to ample pairs in a rectangle with left part `N(v)` and at most
`Δ^n` columns. Summing over this rectangle costs only `L` paths per pair. -/
private theorem rows_at_pivot (G : SimpleGraph V) [DecidableRel G.Adj] {m n L M : ℕ}
    (P : Finset (Fin (m + 1) → V)) (Q : Finset (Fin (n + 1 + 1) → V)) (v : V)
    (hP : P ⊆ pathSet G m) (hQ : Q ⊆ segments P (n + 1)) (hsmall : SegBound P n L)
    (hample : ∀ q ∈ Q, Ample G (n + 1) M (q 0) (q (Fin.last (n + 1)))) :
    ∃ Y : Finset V, Y.card ≤ G.maxDegree ^ n ∧
      (Q.filter (fun q => Fin.tail q 0 = v)).card ≤
        L * ∑ x ∈ G.neighborFinset v, (Y.filter (Ample G (n + 1) M x)).card := by
  classical
  let T := Q.filter (fun q => Fin.tail q 0 = v)
  let Z := (walkSet G n).filter fun p => p 0 = v
  let Y := Z.image (fun p => p (Fin.last n))
  let row (x : V) := Y.filter (Ample G (n + 1) M x)
  have hwalk {q} (hq : q ∈ Q) : IsWalk G q := by
    obtain ⟨p, hp, s, hs, rfl⟩ := mem_segments.mp (hQ hq)
    exact (((mem_pathSet G).mp (hP hp)).slice s hs).2
  have hstart (q) (hq : q ∈ T) : q 0 ∈ G.neighborFinset v := by
    obtain ⟨hq, hv⟩ := mem_filter.mp hq
    rw [G.mem_neighborFinset, ← hv]
    exact (hwalk hq 0).symm
  have htip (q) (hq : q ∈ T) : q (Fin.last (n + 1)) ∈ row (q 0) := by
    obtain ⟨hq, hv⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨Fin.tail q, mem_filter.mpr ⟨(mem_walkSet G).mpr ?_, hv⟩, rfl⟩,
      hample q hq⟩
    exact fun i => hwalk hq i.succ
  refine ⟨Y, card_image_le.trans (card_walk_pin_le G 0 v), ?_⟩
  change T.card ≤ L * ∑ x ∈ G.neighborFinset v, (row x).card
  calc
    T.card = ∑ x ∈ G.neighborFinset v, (T.filter (fun q => q 0 = x)).card :=
      card_eq_sum_card_fiberwise hstart
    _ ≤ ∑ x ∈ G.neighborFinset v, L * (row x).card := by
      apply sum_le_sum
      intro x _
      apply card_le_mul_card_image_of_maps_to (f := fun q => q (Fin.last (n + 1)))
      · intro q hq
        obtain ⟨hq, hx⟩ := mem_filter.mp hq
        exact hx ▸ htip q hq
      · intro y _
        refine pinned_fiber_le _ ?_ hsmall (x := x) (v := v) (y := y) ?_
        · exact (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans hQ))
        · intro q hq
          obtain ⟨hq, hy⟩ := mem_filter.mp hq
          obtain ⟨hq, hx⟩ := mem_filter.mp hq
          exact ⟨hx, (mem_filter.mp hq).2, hy⟩
    _ = _ := (mul_sum ..).symm

open scoped Classical in
/-- Weighted pigeonhole on the second coordinate; no division or rounding is needed. -/
private theorem choose_pivot {n a B : ℕ} (Q : Finset (Fin (n + 1 + 1) → V))
    (h : Fintype.card V * a < B * Q.card) :
    ∃ v : V, a < B * (Q.filter (fun q => Fin.tail q 0 = v)).card := by
  classical
  obtain ⟨v, _, hv⟩ := exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (s := Q) (t := univ) (f := fun q => Fin.tail q 0) (w := fun _ => B) (b := a)
    (fun _ _ => mem_univ _) (by simpa [Nat.mul_comm] using h)
  exact ⟨v, by simpa [Nat.mul_comm] using hv⟩

/-- In a rectangle of size at most `a × b` with at least `a*b/A` incidences, keep
rows of weight at least `b/(2*A)`. The retained rows number at least `a/(2*A)`. -/
private theorem popular_rows {α : Type*} (U : Finset α) (w : α → ℕ) {a b A : ℕ}
    (hU : U.card ≤ a) (hb : 0 < b) (hw : ∀ x ∈ U, w x ≤ b)
    (hd : a * b ≤ A * ∑ x ∈ U, w x) :
    ∃ X ⊆ U, a ≤ 2 * A * X.card ∧ ∀ x ∈ X, b ≤ 2 * A * w x := by
  let X := U.filter (fun x => b ≤ 2 * A * w x)
  have hsum : 2 * A * ∑ x ∈ U, w x ≤ a * b + (2 * A * X.card) * b := calc
    _ = ∑ x ∈ U, 2 * A * w x := mul_sum ..
    _ ≤ ∑ x ∈ U, (b + if b ≤ 2 * A * w x then 2 * A * b else 0) := by
      apply sum_le_sum
      intro x hx
      split_ifs with h
      · exact (Nat.mul_le_mul_left _ (hw x hx)).trans (Nat.le_add_left ..)
      · omega
    _ = U.card * b + (2 * A * X.card) * b := by
      simp [X, sum_add_distrib, sum_ite, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hU) _
  rw [Nat.mul_assoc 2 A] at hsum
  exact ⟨X, filter_subset .., Nat.le_of_mul_le_mul_right (by omega) hb,
    fun x hx => (mem_filter.mp hx).2⟩

/-- A positive-density family of ample segments whose one-step-shorter suffix fibers
are bounded supplies a rich pivot. The reciprocal density `c` depends only on
`j, K, B, L`; in particular the demand `M` is chosen *after* `c`. -/
theorem pivot (j K B L : ℕ) (hj : 2 ≤ j) (hK : 0 < K) (hB : 0 < B) :
    ∃ c : ℕ, 0 < c ∧ ∀ {V : Type*} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {m d M : ℕ}
      (P : Finset (Fin (m + 1) → V)) (Q : Finset (Fin (j + 1) → V)),
      0 < d → G.maxDegree ≤ K * d → P ⊆ pathSet G m → Q ⊆ segments P j →
      SegBound P (j - 1) L → (∀ q ∈ Q, Ample G j M (q 0) (q (Fin.last j))) →
      Fintype.card V * d ^ j < B * Q.card → Rich G j d c M := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let A := K ^ (n + 1) * (B * (L + 1))
  refine ⟨2 * A, by dsimp [A]; positivity, ?_⟩
  intro V _ _ G _ m d M P Q hd hΔ hP hQ hsmall hample hmany
  obtain ⟨v, hv⟩ := choose_pivot Q hmany
  obtain ⟨Y, hY, hrows⟩ := rows_at_pivot G P Q v hP hQ hsmall hample
  let U := G.neighborFinset v
  let w (x : V) := (Y.filter (Ample G (n + 1) M x)).card
  have hedges : d ^ (n + 1) ≤ (B * (L + 1)) * ∑ x ∈ U, w x := calc
    _ ≤ B * (Q.filter (fun q => Fin.tail q 0 = v)).card := hv.le
    _ ≤ B * (L * ∑ x ∈ U, w x) := Nat.mul_le_mul_left B hrows
    _ ≤ B * ((L + 1) * ∑ x ∈ U, w x) :=
      Nat.mul_le_mul_left B (Nat.mul_le_mul_right _ (Nat.le_succ L))
    _ = _ := (Nat.mul_assoc ..).symm
  -- Normalize against the upper bounds Kd and (Kd)^n on the two sides.
  have hmass : (K * d) * (K * d) ^ n ≤ A * ∑ x ∈ U, w x := by
    rw [← pow_succ', mul_pow]
    simpa only [A, Nat.mul_assoc] using Nat.mul_le_mul_left (K ^ (n + 1)) hedges
  have hU : U.card ≤ K * d := (G.degree_le_maxDegree v).trans hΔ
  have hY' := hY.trans (Nat.pow_le_pow_left hΔ n)
  have hw (x : V) : w x ≤ Y.card := card_filter_le ..
  obtain ⟨X, hXU, hX, hgood⟩ := popular_rows U w hU (Nat.pow_pos (Nat.mul_pos hK hd))
    (fun x _ => (hw x).trans hY') hmass
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hK hd).trans_le hX))
  have hd' := Nat.le_mul_of_pos_left d hK
  exact ⟨v, X, Y, fun z hz => (G.mem_neighborFinset v z).mp (hXU hz), hd'.trans hX,
    (Nat.pow_le_pow_left hd' n).trans ((hgood x hx).trans (Nat.mul_le_mul_left _ (hw x))),
    fun z hz => hY'.trans (hgood z hz)⟩

end Erdos571.TwoPin
