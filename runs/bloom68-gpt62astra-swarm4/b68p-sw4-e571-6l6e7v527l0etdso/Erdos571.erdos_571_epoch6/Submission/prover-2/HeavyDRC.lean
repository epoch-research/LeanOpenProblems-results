import FormalConjecturesUtil

/-!
# A finite rich biclique in a dense relation

Discard columns of low degree. Among the surviving columns, repeatedly take a
row of maximum degree, keep its neighbors, and erase the row. A degree reserve
at each column pays for all the erasures, so each step keeps a fixed fraction.
-/

open Finset

namespace Erdos571.Heavy

universe u v

open scoped Classical in
private lemma card_interedges_eq_sum {V W : Type*} (R : V → W → Prop)
    (X : Finset V) (Y : Finset W) :
    #(Rel.interedges R X Y) = ∑ y ∈ Y, #(X.bipartiteBelow R y) := by
  rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
  simp only [Rel.interedges, bipartiteAbove, card_eq_sum_ones, sum_filter, sum_product]

open scoped Classical in
/-- The columns of degree at least `d / (2 * E * B)` are numerous. -/
private lemma dense_columns {V W : Type*} (R : V → W → Prop) (X : Finset V) (Y : Finset W)
    {d b K B E : ℕ} (hd : 0 < d) (hB : 0 < B) (hx : #X ≤ K * d) (hy : #Y ≤ B * b)
    (he : d * b ≤ E * #(Rel.interedges R X Y)) :
    ∃ T ⊆ Y, b ≤ 2 * E * K * #T ∧
      ∀ y ∈ T, d ≤ (2 * E * B) * #(X.bipartiteBelow R y) := by
  let n := fun y => #(X.bipartiteBelow R y)
  let A := 2 * E * B
  let T := Y.filter fun y => d ≤ A * n y
  refine ⟨T, filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
  have hsum : A * #(Rel.interedges R X Y) ≤ #Y * d + #T * (A * #X) := calc
    _ = ∑ y ∈ Y, A * n y := by rw [card_interedges_eq_sum, mul_sum]
    _ ≤ ∑ y ∈ Y, (d + if d ≤ A * n y then A * #X else 0) := by
      refine sum_le_sum fun y _ => ?_
      split_ifs with h
      · exact (Nat.mul_le_mul_left A (card_filter_le X _)).trans (Nat.le_add_left ..)
      · omega
    _ = _ := by simp [sum_add_distrib, ← sum_filter, T]
  have hbig : (2 * B) * (d * b) ≤ (B * b) * d + #T * (A * (K * d)) := calc
    _ ≤ (2 * B) * (E * #(Rel.interedges R X Y)) := Nat.mul_le_mul_left _ he
    _ = A * #(Rel.interedges R X Y) := by dsimp [A]; ring
    _ ≤ _ := hsum.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hy)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left A hx)))
  apply Nat.le_of_mul_le_mul_left (c := B * d) _ (Nat.mul_pos hB hd)
  dsimp [A] at hbig
  nlinarith only [hbig]

open scoped Classical in
/-- One averaging step among columns of large degree. -/
private lemma large_row {V W : Type*} (R : V → W → Prop) (X : Finset V) (Y : Finset W)
    {d K L : ℕ} (hd : 0 < d) (hx : #X ≤ K * d) (hy : Y.Nonempty)
    (hdeg : ∀ y ∈ Y, d ≤ L * #(X.bipartiteBelow R y)) :
    ∃ x ∈ X, #Y ≤ (L * K) * #(Y.bipartiteAbove R x) := by
  have hX : X.Nonempty := by
    obtain ⟨y, hy⟩ := hy
    exact (card_pos.mp (Nat.pos_of_mul_pos_left (hd.trans_le (hdeg y hy)))).mono (filter_subset _ _)
  obtain ⟨x, hxX, hmax⟩ := X.exists_max_image (fun z => #(Y.bipartiteAbove R z)) hX
  refine ⟨x, hxX, Nat.le_of_mul_le_mul_left (c := d) ?_ hd⟩
  calc
    d * #Y = ∑ _y ∈ Y, d := by simp [mul_comm]
    _ ≤ ∑ y ∈ Y, L * #(X.bipartiteBelow R y) := sum_le_sum hdeg
    _ = L * (∑ z ∈ X, #(Y.bipartiteAbove R z)) := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R]
    _ ≤ L * (#X * #(Y.bipartiteAbove R x)) :=
      Nat.mul_le_mul_left L (X.sum_le_card_nsmul _ _ hmax)
    _ ≤ L * ((K * d) * #(Y.bipartiteAbove R x)) :=
      Nat.mul_le_mul_left L (Nat.mul_le_mul_right _ hx)
    _ = _ := by ring

open scoped Classical in
/-- The reserve `L * m` allows erasing all `m` rows as they are chosen. -/
private lemma extract_rows {V W : Type*} (R : V → W → Prop) {d K L : ℕ} (hd : 0 < d)
    (m : ℕ) (X : Finset V) (Y : Finset W) (hx : #X ≤ K * d) (hy : Y.Nonempty)
    (hdeg : ∀ y ∈ Y, d + L * m ≤ L * #(X.bipartiteBelow R y)) :
    ∃ S ⊆ X, #S = m ∧ ∃ T ⊆ Y, #Y ≤ (L * K) ^ m * #T ∧ ∀ x ∈ S, ∀ y ∈ T, R x y := by
  induction m generalizing X Y with
  | zero => exact ⟨∅, empty_subset _, rfl, Y, Subset.rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨x, hxX, hrow⟩ := large_row R X Y hd hx hy
      (fun y hy => (Nat.le_add_right ..).trans (hdeg y hy))
    let N := Y.bipartiteAbove R x
    have hN : N.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hy.card_pos.trans_le hrow))
    have herase : ∀ y ∈ N, d + L * m ≤ L * #((X.erase x).bipartiteBelow R y) := by
      intro y hyN
      obtain ⟨hyY, hxy⟩ := (mem_bipartiteAbove R).mp hyN
      have hcard : #((X.erase x).bipartiteBelow R y) + 1 = #(X.bipartiteBelow R y) := by
        simp only [bipartiteBelow, filter_erase]
        exact card_erase_add_one (mem_filter.mpr ⟨hxX, hxy⟩)
      have hh := hdeg y hyY
      rw [← hcard] at hh
      simp only [Nat.mul_succ] at hh
      omega
    obtain ⟨S, hS, hSc, T, hT, hTc, hST⟩ := ih (X.erase x) N
      ((card_le_card (erase_subset x X)).trans hx) hN herase
    have hnot : x ∉ S := fun h => notMem_erase x X (hS h)
    refine ⟨insert x S, insert_subset hxX (hS.trans (erase_subset x X)), by simp [hnot, hSc],
      T, hT.trans (filter_subset _ _), ?_, ?_⟩
    · calc
        #Y ≤ (L * K) * #N := hrow
        _ ≤ (L * K) * ((L * K) ^ m * #T) := Nat.mul_le_mul_left _ hTc
        _ = _ := by rw [pow_succ']; ac_rfl
    · intro z hz y hyT
      rcases mem_insert.mp hz with rfl | hz
      · exact ((mem_bipartiteAbove R).mp (hT hyT)).2
      · exact hST z hz y hyT

open scoped Classical in
/-- Dense relations at scales `d` and `d^(h-1)` contain a complete rectangle
with `M` distinct rows and at least `d^(h-1) / C` columns. Both constants are
uniform in the host types, sets, relation, and `d`. -/
theorem rich_biclique (K K2 E h M : ℕ) (hh : 1 ≤ h) :
    ∃ C d0 : ℕ, 0 < C ∧ ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] {d : ℕ},
      d0 ≤ d → (X : Finset V) → (Y : Finset W) → (R : V → W → Prop) →
      #X ≤ K * d → #Y ≤ K2 * d ^ (h - 1) → d ^ h ≤ E * #(Rel.interedges R X Y) →
      ∃ X0 ⊆ X, #X0 = M ∧ ∃ Y' ⊆ Y, d ^ (h - 1) ≤ C * #Y' ∧ ∀ x ∈ X0, ∀ y ∈ Y', R x y := by
  let B := K2 + 1
  let A := 2 * E * B
  let L := 2 * A
  let F := (2 * E * K) * (L * K) ^ M
  refine ⟨F + 1, L * M + 1, Nat.succ_pos _, ?_⟩
  intro V W _ _ d hd0 X Y R hx hy he
  have hd : 0 < d := by omega
  have hpow : d * d ^ (h - 1) = d ^ h := by rw [← pow_succ', Nat.sub_add_cancel hh]
  obtain ⟨T, hTY, hT, hdeg⟩ := dense_columns R X Y hd (Nat.succ_pos K2) hx
    (hy.trans (Nat.mul_le_mul_right _ (Nat.le_succ K2))) (hpow.le.trans he)
  have hne : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hd _).trans_le hT))
  have hreserve (y) (hy : y ∈ T) : d + L * M ≤ L * #(X.bipartiteBelow R y) := calc
    _ ≤ d + d := Nat.add_le_add_left (by omega) _
    _ ≤ A * #(X.bipartiteBelow R y) + A * #(X.bipartiteBelow R y) :=
      Nat.add_le_add (hdeg y hy) (hdeg y hy)
    _ = _ := by dsimp [L]; ring
  obtain ⟨X0, hX0, hM, Y', hY', hcard, hR⟩ := extract_rows R hd M X T hx hne hreserve
  refine ⟨X0, hX0, hM, Y', hY'.trans hTY, hT.trans ?_, hR⟩
  calc
    _ ≤ (2 * E * K) * ((L * K) ^ M * #Y') := Nat.mul_le_mul_left _ hcard
    _ = F * #Y' := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ F)

open scoped Classical in
/-- The same extraction with real size bounds and edge-density coefficient `ε`. -/
theorem rich_biclique_real (K K2 ε : ℝ) (h M : ℕ) (hε : 0 < ε) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∃ d0 : ℕ, ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W] {d : ℕ},
      d0 ≤ d → (X : Finset V) → (Y : Finset W) → (R : V → W → Prop) →
      (#X : ℝ) ≤ K * d → (#Y : ℝ) ≤ K2 * (d : ℝ) ^ (h - 1) →
      ε * (d : ℝ) ^ h ≤ (#(Rel.interedges R X Y) : ℝ) →
      ∃ X0 ⊆ X, #X0 = M ∧ ∃ Y' ⊆ Y, c * (d : ℝ) ^ (h - 1) ≤ (#Y' : ℝ) ∧
        ∀ x ∈ X0, ∀ y ∈ Y', R x y := by
  obtain ⟨C, d0, hC, H⟩ := rich_biclique.{u,v} ⌈K⌉₊ ⌈K2⌉₊ ⌈ε⁻¹⌉₊ h M hh
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hC', d0, ?_⟩
  intro V W _ _ d hd X Y R hx hy he
  have hx' : #X ≤ ⌈K⌉₊ * d := by
    exact_mod_cast hx.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Nat.cast_nonneg d))
  have hy' : #Y ≤ ⌈K2⌉₊ * d ^ (h - 1) := by
    exact_mod_cast hy.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K2) (by positivity))
  have he' : d ^ h ≤ ⌈ε⁻¹⌉₊ * #(Rel.interedges R X Y) := by
    exact_mod_cast ((le_inv_mul_iff₀ hε).mpr he).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil ε⁻¹) (Nat.cast_nonneg _))
  obtain ⟨X0, hX0, hM, Y', hY', hcard, hR⟩ := H hd X Y R hx' hy' he'
  exact ⟨X0, hX0, hM, Y', hY', (inv_mul_le_iff₀ hC').mpr (by exact_mod_cast hcard), hR⟩

end Erdos571.Heavy
