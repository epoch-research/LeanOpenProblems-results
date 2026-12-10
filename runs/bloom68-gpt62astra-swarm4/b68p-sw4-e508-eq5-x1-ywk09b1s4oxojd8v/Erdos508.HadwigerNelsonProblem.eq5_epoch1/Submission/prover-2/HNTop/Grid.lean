import Submission.HNTop.Interface

namespace HNTop

private def horiz (t : ℕ → unitInterval) (w : Square → Square → ZMod 2)
    (i j : ℕ) : ZMod 2 :=
  w (t i, t j) (t (i + 1), t j)

private def vert (t : ℕ → unitInterval) (w : Square → Square → ZMod 2)
    (i j : ℕ) : ZMod 2 :=
  w (t i, t j) (t i, t (j + 1))

/-- Use the Lebesgue-number subdivision of the square, so that both triangles of each
cell lie in a single member of the open cover. Subtract their equations to cancel the diagonal. -/
private theorem exists_parity_mesh (w : Square → Square → ZMod 2)
    (wsymm : ∀ x y, w x y = w y x)
    (hloc : ∀ x : Square, ∃ U : Set Square, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, w a b + w b d + w d a = 0) :
    ∃ (t : ℕ → unitInterval) (N : ℕ), t 0 = 0 ∧ t N = 1 ∧
      ∀ i j, horiz t w i (j + 1) - horiz t w i j = vert t w (i + 1) j - vert t w i j := by
  choose U hopen hmem htri using hloc
  have hcover : (Set.univ : Set Square) ⊆ ⋃ x, U x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨t, h0, ht, ⟨N, hN⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hopen hcover
  refine ⟨t, N, h0, hN N le_rfl, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := hcell i j
  let A : Square := (t i, t j)
  let B : Square := (t (i + 1), t j)
  let C : Square := (t (i + 1), t (j + 1))
  let D : Square := (t i, t (j + 1))
  have hi := ht (Nat.le_succ i)
  have hj := ht (Nat.le_succ j)
  have ha : A ∈ U k := hk ⟨⟨le_rfl, hi⟩, ⟨le_rfl, hj⟩⟩
  have hb : B ∈ U k := hk ⟨⟨hi, le_rfl⟩, ⟨le_rfl, hj⟩⟩
  have hc : C ∈ U k := hk ⟨⟨hi, le_rfl⟩, ⟨hj, le_rfl⟩⟩
  have hd : D ∈ U k := hk ⟨⟨le_rfl, hi⟩, ⟨hj, le_rfl⟩⟩
  have h₁ := htri k A ha B hb C hc
  have h₂ := htri k C hc D hd A ha
  rw [wsymm C D, wsymm D A, wsymm A C] at h₂
  change w D C - w A B = w B C - w A D
  linear_combination h₂ - h₁

open Finset in
/-- Telescope across each row of cells, then telescope the resulting identities up the grid. -/
private theorem grid_boundary {G : Type*} [AddCommGroup G] (H V : ℕ → ℕ → G) (N : ℕ)
    (hcell : ∀ i j, H i (j + 1) - H i j = V (i + 1) j - V i j) :
    (∑ i ∈ range N, H i N) - (∑ i ∈ range N, H i 0) =
      (∑ j ∈ range N, V N j) - (∑ j ∈ range N, V 0 j) := by
  let row (j : ℕ) := ∑ i ∈ range N, H i j
  have hrow (j : ℕ) : row (j + 1) - row j = V N j - V 0 j := calc
    _ = ∑ i ∈ range N, (H i (j + 1) - H i j) := (sum_sub_distrib _ _).symm
    _ = ∑ i ∈ range N, (V (i + 1) j - V i j) := sum_congr rfl fun i _ ↦ hcell i j
    _ = _ := sum_range_sub (fun i ↦ V i j) N
  calc
    _ = ∑ j ∈ range N, (row (j + 1) - row j) := (sum_range_sub row N).symm
    _ = ∑ j ∈ range N, (V N j - V 0 j) := sum_congr rfl fun j _ ↦ hrow j
    _ = _ := sum_sub_distrib _ _

private def bit (a : Fin 3) : ZMod 2 := if a = 1 then 1 else 0

private theorem weight_bit_diff : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
    weight a b = bit b - bit a := by decide

open Finset in
/-- On the bottom edge the labels avoid 2, so every transition weight is the difference
of endpoint bits in `ZMod 2`. Their sum depends only on the two corner labels. -/
private theorem bottom_parity (s : ℕ → Fin 3) (N : ℕ) (hbot : ∀ i, s i ≠ 2)
    (hl : s 0 ≠ 1) (hr : s N ≠ 0) :
    (∑ i ∈ range N, weight (s i) (s (i + 1))) = 1 := by
  have hone : s N = 1 :=
    (by decide : ∀ a : Fin 3, a ≠ 0 → a ≠ 2 → a = 1) _ hr (hbot N)
  calc
    _ = ∑ i ∈ range N, (bit (s (i + 1)) - bit (s i)) :=
      sum_congr rfl fun i _ ↦ weight_bit_diff _ _ (hbot i) (hbot (i + 1))
    _ = bit (s N) - bit (s 0) := sum_range_sub (fun i ↦ bit (s i)) N
    _ = 1 := by simp [bit, hone, hl]

open Finset in
theorem no_local_parity (c : Square → Fin 3) (hside : ∀ x, SideOK x (c x))
    (w : Square → Square → ZMod 2) (wsymm : ∀ x y, w x y = w y x)
    (hbdy : ∀ x y, OnBoundary x → OnBoundary y → w x y = weight (c x) (c y))
    (hloc : ∀ x : Square, ∃ U : Set Square, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, ∀ d ∈ U, w a b + w b d + w d a = 0) : False := by
  obtain ⟨t, N, h0, hN, hcell⟩ := exists_parity_mesh w wsymm hloc
  have bottom : (∑ i ∈ range N, horiz t w i 0) = 1 := calc
    _ = ∑ i ∈ range N, weight (c (t i, 0)) (c (t (i + 1), 0)) := by
      apply sum_congr rfl
      intro i _
      rw [horiz, h0]
      exact hbdy _ _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inl rfl)))
    _ = 1 := bottom_parity (fun i ↦ c (t i, 0)) N (fun i ↦ (hside (t i, 0)).bottom rfl)
      ((hside (t 0, 0)).left (by simp [h0])) ((hside (t N, 0)).right (by simp [hN]))
  have left (j : ℕ) : vert t w 0 j = 0 := by
    rw [vert, h0, hbdy _ _ (.inl rfl) (.inl rfl)]
    simp [weight, (hside (0, t j)).left rfl, (hside (0, t (j + 1))).left rfl]
  have right (j : ℕ) : vert t w N j = 0 := by
    rw [vert, hN, hbdy _ _ (.inr (.inl rfl)) (.inr (.inl rfl))]
    simp [weight, (hside (1, t j)).right rfl, (hside (1, t (j + 1))).right rfl]
  have top (i : ℕ) : horiz t w i N = 0 := by
    rw [horiz, hN, hbdy _ _ (.inr (.inr (.inr rfl))) (.inr (.inr (.inr rfl)))]
    simp [weight, (hside (t i, 1)).top rfl, (hside (t (i + 1), 1)).top rfl]
  simpa [bottom, left, right, top] using grid_boundary (horiz t w) (vert t w) N hcell

end HNTop
