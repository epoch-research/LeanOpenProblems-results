import Submission.PackDefs

/-! The singleton law counts a vertex with weight its degree plus one. The pair law
counts each oriented edge once. Both laws extend the labels by the fixed default. -/

open SimpleGraph
open scoped BigOperators

namespace Erdos548.Pack

variable {V W : Type*}

private def DefaultOff (z : W) (s : Finset V) (f : V → W) : Prop :=
  ∀ i ∉ s, f i = z

/-- Initial weights on default-extended labellings. The pairwise condition tests
adjacency without choosing an order on the two positions of a pair. -/
noncomputable def baseLaw {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph W) (z : W) (s : Finset V) : (V → W) → ℚ := by
  classical
  exact fun f =>
    if DefaultOff z s f ∧ (s : Set V).Pairwise (fun i j => G.Adj (f i) (f j)) then
      if s.card = 1 then ∑ i ∈ s, ((G.degree (f i) : ℚ) + 1)
      else if s.card = 2 then 1 else 0
    else 0

variable [Fintype V] [Fintype W] [DecidableEq V]

private theorem base_nonneg (G : SimpleGraph W) (z : W) (s : Finset V) (f : V → W) :
    0 ≤ baseLaw G z s f := by
  classical
  unfold baseLaw
  split_ifs <;> positivity

private theorem base_fits (T : SimpleGraph V) (G : SimpleGraph W) (z : W) (s : Finset V)
    (f : V → W) (hf : baseLaw G z s f ≠ 0) : Fits T G s z f := by
  classical
  have h : DefaultOff z s f ∧ (s : Set V).Pairwise (fun i j => G.Adj (f i) (f j)) := by
    by_contra hn
    exact hf (by simp [baseLaw, hn])
  refine ⟨h.1, ?_, fun _ hi _ hj hadj => h.2 hi hj hadj.ne⟩
  intro i hi j hj he
  by_contra hn
  exact (h.2 hi hj hn).ne he

open Classical in
private theorem law_singleton (G : SimpleGraph W) (z : W) (a : V) (f : V → W) :
    baseLaw G z {a} f = if DefaultOff z {a} f then (G.degree (f a) : ℚ) + 1 else 0 := by
  simp [baseLaw]

open Classical in
private theorem law_pair (G : SimpleGraph W) (z : W) {a b : V} (hab : a ≠ b) (f : V → W) :
    baseLaw G z {a, b} f =
      if DefaultOff z {a, b} f then (if G.Adj (f a) (f b) then 1 else 0) else 0 := by
  have hp : (({a, b} : Finset V) : Set V).Pairwise (fun i j => G.Adj (f i) (f j)) ↔
      G.Adj (f a) (f b) := by simp [Set.pairwise_pair, hab, G.adj_comm]
  simp only [baseLaw, hp, Finset.card_pair hab]
  by_cases h : DefaultOff z {a, b} f <;> simp [h]

open Classical in
/-- Count only the default extensions: `read` remembers the free coordinates,
and `write` fills all other coordinates with the default. -/
private theorem sum_defaulted {A : Type*} [Fintype A] {s : Finset V} {z : W}
    (read : (V → W) → A) (write : A → V → W) (weight : A → ℚ)
    (hr : Function.LeftInverse read write) (ho : ∀ x, DefaultOff z s (write x))
    (hw : ∀ f, DefaultOff z s f → write (read f) = f) :
    (∑ f, if DefaultOff z s f then weight (read f) else 0) = ∑ x, weight x := by
  refine (Fintype.sum_of_injective write hr.injective _ _ ?_ ?_).symm
  · intro f hf
    have hn : ¬ DefaultOff z s f := fun h => hf ⟨read f, hw f h⟩
    exact if_neg hn
  · intro x
    simp only [if_pos (ho x), hr x]

open Classical in
private theorem degree_sum (G : SimpleGraph W) :
    (∑ x, (G.degree x : ℚ)) = 2 * (G.edgeSet.ncard : ℚ) := by
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card,
    Set.fintypeCard_eq_ncard]
  norm_cast

open Classical in
private theorem sum_arcs_from (G : SimpleGraph W) (x : W) :
    (∑ y, if G.Adj x y then (1 : ℚ) else 0) = G.degree x := by
  rw [Finset.sum_boole, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]

/-- The mass on a singleton is the degree sum plus one for every vertex. -/
theorem base_one (T : SimpleGraph V) (G : SimpleGraph W) (z : W) (s : Finset V)
    (hs : s.card = 1) : LawOn T G s z (2 * (G.edgeSet.ncard : ℚ) + (Fintype.card W : ℚ))
      (baseLaw G z s) := by
  classical
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  refine ⟨base_nonneg G z _, base_fits T G z _, ?_⟩
  calc
    _ = ∑ x : W, ((G.degree x : ℚ) + 1) := by
      simp_rw [law_singleton]
      let write (x : W) (i : V) := if i = a then x else z
      apply sum_defaulted (fun f => f a) write (fun x => (G.degree x : ℚ) + 1)
      · intro x; simp [write]
      · intro x i hi; simp_all [write]
      · intro f hf; funext i
        dsimp [write]; split_ifs with hi
        · rw [hi]
        · exact (hf i (by simpa using hi)).symm
    _ = _ := by simp [Finset.sum_add_distrib, degree_sum]

/-- The mass on a pair is the number of ordered arcs. -/
theorem base_two (T : SimpleGraph V) (G : SimpleGraph W) (z : W) (s : Finset V)
    (hs : s.card = 2) : LawOn T G s z (2 * (G.edgeSet.ncard : ℚ)) (baseLaw G z s) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  refine ⟨base_nonneg G z _, base_fits T G z _, ?_⟩
  calc
    _ = ∑ p : W × W, (if G.Adj p.1 p.2 then (1 : ℚ) else 0) := by
      simp_rw [law_pair G z hab]
      let write (p : W × W) (i : V) := if i = a then p.1 else if i = b then p.2 else z
      apply sum_defaulted (fun f => (f a, f b)) write
        (fun p => if G.Adj p.1 p.2 then (1 : ℚ) else 0)
      · intro p; simp [write, hab.symm]
      · intro p i hi; simp_all [write]
      · intro f hf; funext i
        dsimp [write]; split_ifs with ha hb
        · rw [ha]
        · rw [hb]
        · exact (hf i (by simp [ha, hb])).symm
    _ = _ := by simp only [Fintype.sum_prod_type, sum_arcs_from, degree_sum]

/-- Over a fixed surviving position there are degree-many arcs and every
individual arc costs at most one more unit of the singleton weight. -/
theorem base_cap (G : SimpleGraph W) (z : W) (s : Finset V) {i : V}
    (hs : s.card = 2) (hi : i ∈ s) : Cap z i (baseLaw G z s) (baseLaw G z (s.erase i)) := by
  classical
  have hc : (s.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, hs]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hij : i ≠ j := by simpa [hj] using Finset.notMem_erase i s
  have he : s = {i, j} := by rw [← hj, Finset.insert_erase hi]
  rw [hj, he]
  intro f y
  have outside (x : W) : DefaultOff z {i, j} (Function.update f i x) ↔ DefaultOff z {i, j} f := by
    unfold DefaultOff
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    have hki : k ≠ i := by rintro rfl; exact hk (by simp)
    rw [Function.update_of_ne hki]
  have fiber (x : W) : baseLaw G z {i, j} (Function.update f i x) =
      if DefaultOff z {i, j} f then (if G.Adj (f j) x then 1 else 0) else 0 := by
    rw [law_pair G z hij, outside, Function.update_self, Function.update_of_ne hij.symm,
      G.adj_comm x (f j)]
  by_cases hf : DefaultOff z {i, j} f
  · have hp : DefaultOff z {j} (Function.update f i z) := by
      intro k hk
      by_cases hki : k = i
      · simp [hki]
      · rw [Function.update_of_ne hki]; exact hf k (by simp_all)
    simp only [fiber, if_pos hf, sum_arcs_from, law_singleton, if_pos hp]
    rw [Function.update_of_ne hij.symm]
    split_ifs <;> simp
  · simp only [fiber, if_neg hf, Finset.sum_const_zero, add_zero]
    exact base_nonneg G z _ _

end Erdos548.Pack
