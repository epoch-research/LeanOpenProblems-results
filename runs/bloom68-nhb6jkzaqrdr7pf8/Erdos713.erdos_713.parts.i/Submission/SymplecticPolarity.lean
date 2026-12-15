import FormalConjecturesUtil

/-!
# The Counterexample Graph `G'_{15}` and the Symplectic Polarity Graph
-/

open SimpleGraph Finset

namespace Erdos713

/-- The 22 undirected edges of `G15` on `Fin 15`:
  Vertices `0, 1, 2, 3` are `p₁, p₂, p₃, p₄`.
  Vertices `4, 5, 6` are `d₁, d₂, d₃`.
  Vertices `7, 8, 9, 10, 11, 12` are `ℓ₁₂, ℓ₃₄, ℓ₁₃, ℓ₂₄, ℓ₁₄, ℓ₂₃`.
  Vertices `13, 14` are `ℓ*₁, ℓ*₂`. -/
def g15Edges : List (Fin 15 × Fin 15) :=
  [ (0, 7), (1, 7),   -- p₁, p₂ ~ ℓ₁₂
    (2, 8), (3, 8),   -- p₃, p₄ ~ ℓ₃₄
    (0, 9), (2, 9),   -- p₁, p₃ ~ ℓ₁₃
    (1, 10), (3, 10), -- p₂, p₄ ~ ℓ₂₄
    (0, 11), (3, 11), -- p₁, p₄ ~ ℓ₁₄
    (1, 12), (2, 12), -- p₂, p₃ ~ ℓ₂₃
    (4, 7), (4, 8),   -- d₁ ~ ℓ₁₂, ℓ₃₄
    (5, 9), (5, 10),  -- d₂ ~ ℓ₁₃, ℓ₂₄
    (6, 11), (6, 12), -- d₃ ~ ℓ₁₄, ℓ₂₃
    (4, 13), (5, 13), -- d₁, d₂ ~ ℓ*₁
    (5, 14), (6, 14)  -- d₂, d₃ ~ ℓ*₂
  ]

/-- Adjacency predicate of `G15`. -/
def g15Adj (u v : Fin 15) : Bool :=
  (u, v) ∈ g15Edges || (v, u) ∈ g15Edges

theorem g15Adj_symm : ∀ u v : Fin 15, g15Adj u v = true → g15Adj v u = true := by
  decide

theorem g15Adj_irrefl : ∀ u : Fin 15, ¬(g15Adj u u = true) := by
  decide

/-- The 15-vertex, 22-edge bipartite graph `G'_{15}`. -/
def G15 : SimpleGraph (Fin 15) where
  Adj u v := g15Adj u v = true
  symm := ⟨fun u v h => g15Adj_symm u v h⟩
  loopless := ⟨fun u h => g15Adj_irrefl u h⟩

instance : DecidableRel G15.Adj := fun u v =>
  inferInstanceAs (Decidable (g15Adj u v = true))

theorem G15_card_edgeFinset : G15.edgeFinset.card = 22 := by decide

theorem G15_two_le_card_edgeFinset : 2 ≤ G15.edgeFinset.card := by
  rw [G15_card_edgeFinset]; decide

theorem g15_bipartite_aux :
    ∀ u v : Fin 15, G15.Adj u v →
      ((if u.val < 7 then (0 : Fin 2) else 1) ≠ (if v.val < 7 then 0 else 1)) := by
  decide

/-- `G15` is bipartite, with parts `{0..6}` and `{7..14}`. -/
theorem G15_isBipartite : G15.IsBipartite := by
  refine ⟨⟨fun u => if u.val < 7 then 0 else 1, ?_⟩⟩
  intro u v h
  exact g15_bipartite_aux u v h

/-
## The Affine Symplectic Polarity Graph in Characteristic 2
-/

section SymplecticGraph

variable {F : Type*} [Field F] [CharP F 2]

/-- The symplectic bilinear form `ω(u, v) = u.1 * v.2 + u.2 * v.1` on `F × F`. -/
def sympForm (u v : F × F) : F :=
  u.1 * v.2 + u.2 * v.1

omit [CharP F 2] in
theorem sympForm_comm (u v : F × F) : sympForm u v = sympForm v u := by
  unfold sympForm; ring

theorem sympForm_self (u : F × F) : sympForm u u = 0 := by
  unfold sympForm
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc u.1 * u.2 + u.2 * u.1 = 2 * (u.1 * u.2) := by ring
    _ = 0 * (u.1 * u.2) := by rw [h2]
    _ = 0 := by ring

theorem add_self_eq_zero_of_char_two (x : F) : x + x = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc x + x = 2 * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := by ring

theorem prod_add_self (u : F × F) : u + u = 0 := by
  ext <;> exact add_self_eq_zero_of_char_two _

theorem eq_of_add_eq_zero_of_char_two {x y : F} (h : x + y = 0) : x = y := by
  have h1 : (x + y) + y = 0 + y := congrArg (· + y) h
  rw [add_assoc, add_self_eq_zero_of_char_two, add_zero, zero_add] at h1
  exact h1

theorem prod_eq_of_add_eq_zero {u v : F × F} (h : u + v = 0) : u = v := by
  ext
  · exact eq_of_add_eq_zero_of_char_two (congrArg Prod.fst h)
  · exact eq_of_add_eq_zero_of_char_two (congrArg Prod.snd h)

/-- Cramér's identity in characteristic 2:
    `ω(u, v) • w = ω(w, v) • u + ω(u, w) • v`. -/
theorem cramer_symp (u v w : F × F) :
    sympForm u v • w = sympForm w v • u + sympForm u w • v := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext
  · dsimp [sympForm]
    calc (u.1 * v.2 + u.2 * v.1) * w.1
        = (w.1 * v.2 + w.2 * v.1) * u.1 + (u.1 * w.2 + u.2 * w.1) * v.1
          - 2 * (u.1 * v.1 * w.2) := by ring
      _ = (w.1 * v.2 + w.2 * v.1) * u.1 + (u.1 * w.2 + u.2 * w.1) * v.1 := by
          rw [h2]; ring
  · dsimp [sympForm]
    calc (u.1 * v.2 + u.2 * v.1) * w.2
        = (w.1 * v.2 + w.2 * v.1) * u.2 + (u.1 * w.2 + u.2 * w.1) * v.2
          - 2 * (u.2 * v.2 * w.1) := by ring
      _ = (w.1 * v.2 + w.2 * v.1) * u.2 + (u.1 * w.2 + u.2 * w.1) * v.2 := by
          rw [h2]; ring

/-- If `w` is a common neighbor of `u` and `v` (`ω(u, w) = 1` and `ω(w, v) = 1`),
    then `ω(u, v) • w = u + v`. -/
theorem common_neighbor_eq (u v w : F × F)
    (huw : sympForm u w = 1) (hwv : sympForm w v = 1) :
    sympForm u v • w = u + v := by
  rw [cramer_symp u v w, hwv, huw, one_smul, one_smul, add_comm]

/-- `C₄`-freeness: Any two distinct vertices `u ≠ v` have at most one common neighbor. -/
theorem unique_common_neighbor {u v w₁ w₂ : F × F} (huv : u ≠ v)
    (huw₁ : sympForm u w₁ = 1) (hw₁v : sympForm w₁ v = 1)
    (huw₂ : sympForm u w₂ = 1) (hw₂v : sympForm w₂ v = 1) :
    w₁ = w₂ := by
  have h1 := common_neighbor_eq u v w₁ huw₁ hw₁v
  have h2 := common_neighbor_eq u v w₂ huw₂ hw₂v
  have hne : sympForm u v ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h1
    exact huv (prod_eq_of_add_eq_zero h1.symm)
  have h3 : sympForm u v • w₁ = sympForm u v • w₂ := h1.trans h2.symm
  exact smul_right_injective (F × F) hne h3

/-- The affine symplectic polarity graph on `F × F`. -/
def sympGraph (F : Type*) [Field F] [CharP F 2] : SimpleGraph (F × F) where
  Adj u v := sympForm u v = 1
  symm := ⟨fun u v h => by rw [sympForm_comm]; exact h⟩
  loopless := ⟨fun u h => by rw [sympForm_self] at h; exact zero_ne_one h⟩

/-- Division-free identity for the three diagonal points `d₁, d₂, d₃` of a quadrangle `p₁, p₂, p₃, p₄`:
    Setting `D₁ = ω(p₁ + p₂, p₃ + p₄)`, `D₂ = ω(p₁ + p₃, p₂ + p₄)`, `D₃ = ω(p₁ + p₄, p₂ + p₃)`,
    we have `D₁ + D₂ + D₃ = 0`. -/
theorem diag_denom_sum_zero (p₁ p₂ p₃ p₄ : F × F) :
    sympForm (p₁ + p₂) (p₃ + p₄) +
    sympForm (p₁ + p₃) (p₂ + p₄) +
    sympForm (p₁ + p₄) (p₂ + p₃) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  dsimp [sympForm]
  calc ((p₁.1 + p₂.1) * (p₃.2 + p₄.2) + (p₁.2 + p₂.2) * (p₃.1 + p₄.1)) +
       ((p₁.1 + p₃.1) * (p₂.2 + p₄.2) + (p₁.2 + p₃.2) * (p₂.1 + p₄.1)) +
       ((p₁.1 + p₄.1) * (p₂.2 + p₃.2) + (p₁.2 + p₄.2) * (p₂.1 + p₃.1))
      = 2 * (p₁.1 * p₂.2 + p₁.1 * p₃.2 + p₁.1 * p₄.2 +
             p₂.1 * p₁.2 + p₂.1 * p₃.2 + p₂.1 * p₄.2 +
             p₃.1 * p₁.2 + p₃.1 * p₂.2 + p₃.1 * p₄.2 +
             p₄.1 * p₁.2 + p₄.1 * p₂.2 + p₄.1 * p₃.2) := by ring
    _ = 0 := by rw [h2]; ring

/-- Division-free identity for the numerators `N₁ + N₂ + N₃ = 0`. -/
theorem diag_num_sum_zero (p₁ p₂ p₃ p₄ : F × F) :
    (sympForm p₃ p₄ • (p₁ + p₂) + sympForm p₁ p₂ • (p₃ + p₄)) +
    (sympForm p₂ p₄ • (p₁ + p₃) + sympForm p₁ p₃ • (p₂ + p₄)) +
    (sympForm p₂ p₃ • (p₁ + p₄) + sympForm p₁ p₄ • (p₂ + p₃)) = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  ext
  · dsimp [sympForm]
    calc ((p₃.1 * p₄.2 + p₃.2 * p₄.1) * (p₁.1 + p₂.1) + (p₁.1 * p₂.2 + p₁.2 * p₂.1) * (p₃.1 + p₄.1)) +
         ((p₂.1 * p₄.2 + p₂.2 * p₄.1) * (p₁.1 + p₃.1) + (p₁.1 * p₃.2 + p₁.2 * p₃.1) * (p₂.1 + p₄.1)) +
         ((p₂.1 * p₃.2 + p₂.2 * p₃.1) * (p₁.1 + p₄.1) + (p₁.1 * p₄.2 + p₁.2 * p₄.1) * (p₂.1 + p₃.1))
        = 2 * (p₃.1 * p₄.2 * p₁.1 + p₃.1 * p₄.2 * p₂.1 + p₃.1 * p₄.1 * p₂.2 + p₃.1 * p₄.1 * p₁.2 +
               p₃.1 * p₁.1 * p₂.2 + p₃.1 * p₂.1 * p₁.2 + p₄.2 * p₁.1 * p₂.1 + p₃.2 * p₄.1 * p₁.1 +
               p₃.2 * p₄.1 * p₂.1 + p₃.2 * p₁.1 * p₂.1 + p₄.1 * p₁.1 * p₂.2 + p₄.1 * p₂.1 * p₁.2) := by ring
      _ = 0 := by rw [h2]; ring
  · dsimp [sympForm]
    calc ((p₃.1 * p₄.2 + p₃.2 * p₄.1) * (p₁.2 + p₂.2) + (p₁.1 * p₂.2 + p₁.2 * p₂.1) * (p₃.2 + p₄.2)) +
         ((p₂.1 * p₄.2 + p₂.2 * p₄.1) * (p₁.2 + p₃.2) + (p₁.1 * p₃.2 + p₁.2 * p₃.1) * (p₂.2 + p₄.2)) +
         ((p₂.1 * p₃.2 + p₂.2 * p₃.1) * (p₁.2 + p₄.2) + (p₁.1 * p₄.2 + p₁.2 * p₄.1) * (p₂.2 + p₃.2))
        = 2 * (p₃.1 * p₄.2 * p₁.2 + p₃.1 * p₄.2 * p₂.2 + p₃.1 * p₁.2 * p₂.2 + p₄.2 * p₃.2 * p₁.1 +
               p₄.2 * p₃.2 * p₂.1 + p₄.2 * p₁.2 * p₂.1 + p₄.2 * p₂.2 * p₁.1 + p₃.2 * p₄.1 * p₁.2 +
               p₃.2 * p₄.1 * p₂.2 + p₃.2 * p₁.2 * p₂.1 + p₃.2 * p₂.2 * p₁.1 + p₄.1 * p₁.2 * p₂.2) := by ring
      _ = 0 := by rw [h2]; ring

omit [CharP F 2] in
/-- Bilinearity helper: `ω(s₁ • l₁, s₂ • l₂) = s₁ * s₂ * ω(l₁, l₂)`. -/
theorem sympForm_smul_smul (s₁ s₂ : F) (l₁ l₂ : F × F) :
    sympForm (s₁ • l₁) (s₂ • l₂) = s₁ * s₂ * sympForm l₁ l₂ := by
  dsimp [sympForm]; ring

omit [CharP F 2] in
/-- Bilinearity helper: `ω(u + v, w) = ω(u, w) + ω(v, w)`. -/
theorem sympForm_add_left (u v w : F × F) :
    sympForm (u + v) w = sympForm u w + sympForm v w := by
  dsimp [sympForm]; ring

omit [CharP F 2] in
/-- Bilinearity helper: `ω(u, v + w) = ω(u, v) + ω(u, w)`. -/
theorem sympForm_add_right (u v w : F × F) :
    sympForm u (v + w) = sympForm u v + sympForm u w := by
  dsimp [sympForm]; ring

omit [CharP F 2] in
/-- Bilinearity helper: `ω(s • u, v) = s * ω(u, v)`. -/
theorem sympForm_smul_left (s : F) (u v : F × F) :
    sympForm (s • u) v = s * sympForm u v := by
  dsimp [sympForm]; ring

omit [CharP F 2] in
/-- Bilinearity helper: `ω(u, s • v) = s * ω(u, v)`. -/
theorem sympForm_smul_right (s : F) (u v : F × F) :
    sympForm u (s • v) = s * sympForm u v := by
  dsimp [sympForm]; ring

/-- For a diagonal point `d` of `(p₁, p₂)` via `ℓ₁₂` and `(p₃, p₄)` via `ℓ₃₄`:
    `ω(p₁ + p₂, p₃ + p₄) • d = ω(p₃, p₄) • (p₁ + p₂) + ω(p₁, p₂) • (p₃ + p₄)`. -/
theorem diag_point_eq (p₁ p₂ p₃ p₄ ℓ₁₂ ℓ₃₄ d : F × F)
    (h1 : sympForm p₁ ℓ₁₂ = 1) (h2 : sympForm ℓ₁₂ p₂ = 1)
    (h3 : sympForm p₃ ℓ₃₄ = 1) (h4 : sympForm ℓ₃₄ p₄ = 1)
    (hd1 : sympForm ℓ₁₂ d = 1) (hd2 : sympForm d ℓ₃₄ = 1) :
    sympForm (p₁ + p₂) (p₃ + p₄) • d =
      sympForm p₃ p₄ • (p₁ + p₂) + sympForm p₁ p₂ • (p₃ + p₄) := by
  have hl12 : sympForm p₁ p₂ • ℓ₁₂ = p₁ + p₂ := common_neighbor_eq p₁ p₂ ℓ₁₂ h1 h2
  have hl34 : sympForm p₃ p₄ • ℓ₃₄ = p₃ + p₄ := common_neighbor_eq p₃ p₄ ℓ₃₄ h3 h4
  have hd : sympForm ℓ₁₂ ℓ₃₄ • d = ℓ₁₂ + ℓ₃₄ := common_neighbor_eq ℓ₁₂ ℓ₃₄ d hd1 hd2
  have hD : sympForm (p₁ + p₂) (p₃ + p₄) =
      sympForm p₁ p₂ * sympForm p₃ p₄ * sympForm ℓ₁₂ ℓ₃₄ := by
    rw [← hl12, ← hl34, sympForm_smul_smul]
  rw [hD, mul_smul, hd, smul_add,
      mul_comm (sympForm p₁ p₂) (sympForm p₃ p₄), mul_smul, hl12,
      mul_comm (sympForm p₃ p₄) (sympForm p₁ p₂), mul_smul, hl34]

/-- Moreover, if `ℓ₁₂ ≠ ℓ₃₄` and `p₁ ≠ p₂`, `p₃ ≠ p₄`, then `ω(p₁ + p₂, p₃ + p₄) ≠ 0`. -/
theorem diag_denom_ne_zero {p₁ p₂ p₃ p₄ ℓ₁₂ ℓ₃₄ d : F × F}
    (hp12 : p₁ ≠ p₂) (hp34 : p₃ ≠ p₄) (hl : ℓ₁₂ ≠ ℓ₃₄)
    (h1 : sympForm p₁ ℓ₁₂ = 1) (h2 : sympForm ℓ₁₂ p₂ = 1)
    (h3 : sympForm p₃ ℓ₃₄ = 1) (h4 : sympForm ℓ₃₄ p₄ = 1)
    (hd1 : sympForm ℓ₁₂ d = 1) (hd2 : sympForm d ℓ₃₄ = 1) :
    sympForm (p₁ + p₂) (p₃ + p₄) ≠ 0 := by
  have hl12 : sympForm p₁ p₂ • ℓ₁₂ = p₁ + p₂ := common_neighbor_eq p₁ p₂ ℓ₁₂ h1 h2
  have hl34 : sympForm p₃ p₄ • ℓ₃₄ = p₃ + p₄ := common_neighbor_eq p₃ p₄ ℓ₃₄ h3 h4
  have hd : sympForm ℓ₁₂ ℓ₃₄ • d = ℓ₁₂ + ℓ₃₄ := common_neighbor_eq ℓ₁₂ ℓ₃₄ d hd1 hd2
  rw [← hl12, ← hl34, sympForm_smul_smul]
  have hs12 : sympForm p₁ p₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hl12; exact hp12 (prod_eq_of_add_eq_zero hl12.symm)
  have hs34 : sympForm p₃ p₄ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hl34; exact hp34 (prod_eq_of_add_eq_zero hl34.symm)
  have hsl : sympForm ℓ₁₂ ℓ₃₄ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hd; exact hl (prod_eq_of_add_eq_zero hd.symm)
  exact mul_ne_zero (mul_ne_zero hs12 hs34) hsl

/-- If `D₁ + D₂ + D₃ = 0` and `D₁ • d₁ + D₂ • d₂ + D₃ • d₃ = 0`, then
    `D₁ • (d₁ + d₂) = D₃ • (d₂ + d₃)`. -/
theorem diag_collinear_rel {D₁ D₂ D₃ : F} {d₁ d₂ d₃ : F × F}
    (hD : D₁ + D₂ + D₃ = 0)
    (hN : D₁ • d₁ + D₂ • d₂ + D₃ • d₃ = 0) :
    D₁ • (d₁ + d₂) = D₃ • (d₂ + d₃) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hD2 : D₂ = D₁ + D₃ := by
    apply eq_of_add_eq_zero_of_char_two
    calc D₂ + (D₁ + D₃) = D₁ + D₂ + D₃ := by ring
      _ = 0 := hD
  apply prod_eq_of_add_eq_zero
  rw [hD2] at hN
  ext
  · have hN1 := congrArg Prod.fst hN
    dsimp at hN1 ⊢
    calc D₁ * (d₁.1 + d₂.1) + D₃ * (d₂.1 + d₃.1)
        = D₁ * d₁.1 + (D₁ + D₃) * d₂.1 + D₃ * d₃.1 := by ring
      _ = 0 := hN1
  · have hN2 := congrArg Prod.snd hN
    dsimp at hN2 ⊢
    calc D₁ * (d₁.2 + d₂.2) + D₃ * (d₂.2 + d₃.2)
        = D₁ * d₁.2 + (D₁ + D₃) * d₂.2 + D₃ * d₃.2 := by ring
      _ = 0 := hN2

/-- `sympGraph F` is `G15`-free for every field `F` of characteristic 2. -/
theorem sympGraph_free_G15 : G15.Free (sympGraph F) := by
  rintro ⟨f, hf⟩
  have adj (i j : Fin 15) (h : G15.Adj i j) : sympForm (f i) (f j) = 1 :=
    f.map_rel' h
  have ne (i j : Fin 15) (h : i ≠ j) : f i ≠ f j := fun heq => h (hf heq)
  let p₁ := f 0; let p₂ := f 1; let p₃ := f 2; let p₄ := f 3
  let d₁ := f 4; let d₂ := f 5; let d₃ := f 6
  let ℓ₁₂ := f 7; let ℓ₃₄ := f 8; let ℓ₁₃ := f 9; let ℓ₂₄ := f 10
  let ℓ₁₄ := f 11; let ℓ₂₃ := f 12; let ℓs₁ := f 13; let ℓs₂ := f 14
  have hD1 := diag_point_eq p₁ p₂ p₃ p₄ ℓ₁₂ ℓ₃₄ d₁
    (adj 0 7 (by decide)) (adj 7 1 (by decide))
    (adj 2 8 (by decide)) (adj 8 3 (by decide))
    (adj 7 4 (by decide)) (adj 4 8 (by decide))
  have hD2 := diag_point_eq p₁ p₃ p₂ p₄ ℓ₁₃ ℓ₂₄ d₂
    (adj 0 9 (by decide)) (adj 9 2 (by decide))
    (adj 1 10 (by decide)) (adj 10 3 (by decide))
    (adj 9 5 (by decide)) (adj 5 10 (by decide))
  have hD3 := diag_point_eq p₁ p₄ p₂ p₃ ℓ₁₄ ℓ₂₃ d₃
    (adj 0 11 (by decide)) (adj 11 3 (by decide))
    (adj 1 12 (by decide)) (adj 12 2 (by decide))
    (adj 11 6 (by decide)) (adj 6 12 (by decide))
  let D₁ := sympForm (p₁ + p₂) (p₃ + p₄)
  let D₂ := sympForm (p₁ + p₃) (p₂ + p₄)
  let D₃ := sympForm (p₁ + p₄) (p₂ + p₃)
  have hDsum : D₁ + D₂ + D₃ = 0 := diag_denom_sum_zero p₁ p₂ p₃ p₄
  have hNsum : D₁ • d₁ + D₂ • d₂ + D₃ • d₃ = 0 := by
    rw [hD1, hD2, hD3]
    exact diag_num_sum_zero p₁ p₂ p₃ p₄
  have hcol : D₁ • (d₁ + d₂) = D₃ • (d₂ + d₃) :=
    diag_collinear_rel hDsum hNsum
  have hls1 : sympForm d₁ d₂ • ℓs₁ = d₁ + d₂ :=
    common_neighbor_eq d₁ d₂ ℓs₁ (adj 4 13 (by decide)) (adj 13 5 (by decide))
  have hls2 : sympForm d₂ d₃ • ℓs₂ = d₂ + d₃ :=
    common_neighbor_eq d₂ d₃ ℓs₂ (adj 5 14 (by decide)) (adj 14 6 (by decide))
  have hcol_ls : (D₁ * sympForm d₁ d₂) • ℓs₁ = (D₃ * sympForm d₂ d₃) • ℓs₂ := by
    rw [mul_smul, hls1, mul_smul, hls2, hcol]
  have h_om : D₁ * sympForm d₁ d₂ = D₃ * sympForm d₂ d₃ := by
    have := congrArg (sympForm d₂) hcol_ls
    rw [sympForm_smul_right, sympForm_smul_right,
        adj 5 13 (by decide), adj 5 14 (by decide), mul_one, mul_one] at this
    exact this
  have hD1_ne : D₁ ≠ 0 := diag_denom_ne_zero
    (ne 0 1 (by decide)) (ne 2 3 (by decide)) (ne 7 8 (by decide))
    (adj 0 7 (by decide)) (adj 7 1 (by decide))
    (adj 2 8 (by decide)) (adj 8 3 (by decide))
    (adj 7 4 (by decide)) (adj 4 8 (by decide))
  have hd12_ne : sympForm d₁ d₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hls1
    exact (ne 4 5 (by decide)) (prod_eq_of_add_eq_zero hls1.symm)
  have hcoef_ne : D₁ * sympForm d₁ d₂ ≠ 0 := mul_ne_zero hD1_ne hd12_ne
  rw [← h_om] at hcol_ls
  have hls_eq : ℓs₁ = ℓs₂ := smul_right_injective (F × F) hcoef_ne hcol_ls
  exact (ne 13 14 (by decide)) hls_eq

section DegreeAndEdges

variable [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem sympGraph_adj (u v : F × F) : (sympGraph F).Adj u v ↔ sympForm u v = 1 := Iff.rfl

instance : DecidableRel (sympGraph F).Adj := fun u v =>
  inferInstanceAs (Decidable (sympForm u v = 1))

theorem sympGraph_neighborFinset_zero :
    (sympGraph F).neighborFinset (0, 0) = ∅ := by
  ext v
  simp [SimpleGraph.mem_neighborFinset, sympForm]

theorem sympGraph_degree_zero :
    (sympGraph F).degree (0, 0) = 0 := by
  rw [SimpleGraph.degree, sympGraph_neighborFinset_zero, Finset.card_empty]

theorem sympGraph_neighborFinset_fst_ne_zero {a b : F} (ha : a ≠ 0) :
    (sympGraph F).neighborFinset (a, b) =
      Finset.univ.image (fun t : F => (t, a⁻¹ * (1 + b * t))) := by
  ext ⟨v₁, v₂⟩
  simp only [SimpleGraph.mem_neighborFinset, sympGraph_adj, sympForm,
    Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨v₁, rfl, ?_⟩
    have h1 : a * v₂ = 1 + b * v₁ := by
      apply eq_of_add_eq_zero_of_char_two
      calc a * v₂ + (1 + b * v₁) = (a * v₂ + b * v₁) + 1 := by ring
        _ = 1 + 1 := by rw [h]
        _ = 0 := add_self_eq_zero_of_char_two 1
    calc a⁻¹ * (1 + b * v₁) = a⁻¹ * (a * v₂) := by rw [← h1]
      _ = (a⁻¹ * a) * v₂ := by ring
      _ = 1 * v₂ := by rw [inv_mul_cancel₀ ha]
      _ = v₂ := one_mul v₂
  · rintro ⟨t, rfl, rfl⟩
    calc a * (a⁻¹ * (1 + b * t)) + b * t
        = (a * a⁻¹) * (1 + b * t) + b * t := by ring
      _ = 1 * (1 + b * t) + b * t := by rw [mul_inv_cancel₀ ha]
      _ = 1 + (b * t + b * t) := by ring
      _ = 1 + 0 := by rw [add_self_eq_zero_of_char_two]
      _ = 1 := add_zero 1

theorem sympGraph_neighborFinset_fst_zero {b : F} (hb : b ≠ 0) :
    (sympGraph F).neighborFinset (0, b) =
      Finset.univ.image (fun t : F => (b⁻¹, t)) := by
  ext ⟨v₁, v₂⟩
  simp only [SimpleGraph.mem_neighborFinset, sympGraph_adj, sympForm,
    Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨v₂, ?_, rfl⟩
    have h1 : b * v₁ = 1 := by linear_combination h
    calc b⁻¹ = b⁻¹ * 1 := (mul_one _).symm
      _ = b⁻¹ * (b * v₁) := by rw [← h1]
      _ = (b⁻¹ * b) * v₁ := by ring
      _ = 1 * v₁ := by rw [inv_mul_cancel₀ hb]
      _ = v₁ := one_mul v₁
  · rintro ⟨t, rfl, rfl⟩
    calc 0 * t + b * b⁻¹ = b * b⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hb

theorem sympGraph_degree_of_ne_zero {u : F × F} (hu : u ≠ (0, 0)) :
    (sympGraph F).degree u = Fintype.card F := by
  rcases u with ⟨a, b⟩
  rw [SimpleGraph.degree]
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun hb => hu (by subst hb; rfl)
    rw [sympGraph_neighborFinset_fst_zero hb, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro x y hxy
      exact (Prod.mk.injEq _ _ _ _).mp hxy |>.2
  · rw [sympGraph_neighborFinset_fst_ne_zero ha, Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro x y hxy
      exact (Prod.mk.injEq _ _ _ _).mp hxy |>.1

theorem sympGraph_twice_card_edges :
    2 * (sympGraph F).edgeFinset.card =
      (Fintype.card F * Fintype.card F - 1) * Fintype.card F := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : F × F,
      (sympGraph F).degree u = if u = (0, 0) then 0 else Fintype.card F := by
    intro u
    split_ifs with hu
    · subst hu; exact sympGraph_degree_zero
    · exact sympGraph_degree_of_ne_zero hu
  simp_rw [hdeg]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hfilter : (Finset.univ.filter (fun u : F × F => ¬u = (0, 0))).card =
      Fintype.card F * Fintype.card F - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod]
  rw [hfilter]

end DegreeAndEdges

end SymplecticGraph

section LowerBound

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- For every `k ≥ 1`, `2 * ex(4^k; G15) ≥ (4^k - 1) * 2^k`. -/
theorem two_mul_extremalNumber_G15_ge (k : ℕ) (hk : k ≠ 0) :
    (4 ^ k - 1) * 2 ^ k ≤ 2 * extremalNumber (4 ^ k) G15 := by
  let F := GaloisField 2 k
  let _ : Fintype F := Fintype.ofFinite F
  let _ : DecidableEq F := Classical.decEq F
  have hcardF : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 k hk]
  have hcardV : Fintype.card (F × F) = 4 ^ k := by
    rw [Fintype.card_prod, hcardF]
    calc 2 ^ k * 2 ^ k = (2 * 2) ^ k := (mul_pow 2 2 k).symm
      _ = 4 ^ k := by norm_num
  have hle := SimpleGraph.card_edgeFinset_le_extremalNumber (sympGraph_free_G15 (F := F))
  rw [hcardV] at hle
  have h2 := sympGraph_twice_card_edges (F := F)
  rw [hcardF] at h2
  have h4 : 2 ^ k * 2 ^ k = 4 ^ k := by
    calc 2 ^ k * 2 ^ k = (2 * 2) ^ k := (mul_pow 2 2 k).symm
      _ = 4 ^ k := by norm_num
  rw [h4] at h2
  omega

end LowerBound

end Erdos713
