import Mathlib
import Submission.E101.Extract.JensenSelection

/-!
# Instantiation on integer dyadic rank boards

An atom `(x,y)` represents the half-open unit square with this lower left corner.
`dyadic board j` groups *atoms*, not rank vertices counted on both sides of an edge.
It uses the two natural-division keys `(x / 2^j, y / 2^j)` and also works for a
clipped board. On `squareBoard L` these are full aligned squares when `j ≤ L`.
The bill functions are the raw bit and flag count per unit cell (cast counts to `ℝ`).

Apply `exists_block_top (dyadic_mono board)` to a finite endpoint schedule on the
board, with last endpoint at most `L` on `squareBoard L`. A part `H` is a finset of
unit cells, so its cardinality is exactly the area used in both the top-mean and the
failed-fraction conclusions. `ban J` can be empty, or can contain the tops meeting a
domain boundary if their total area is at most `(d/2) * board.card`. The Jensen
selection does not count boundary strips or assert a fatness test on enlarged squares.
-/

namespace E101.Jensen

noncomputable section

open Finset

/-- Group equal keys on an arbitrary finite board, ignoring unused keys. -/
def byKey {α κ : Type*} [DecidableEq α] (board : Finset α) (key : α → κ) : Finpartition board := by
  classical exact Finpartition.ofSetSetoid (Setoid.ker key) board

lemma mem_byKey_part {α κ : Type*} [DecidableEq α] {board : Finset α} {key : α → κ} {x y : α} :
    y ∈ (byKey board key).part x ↔ x ∈ board ∧ y ∈ board ∧ key x = key y := by
  classical exact Finpartition.mem_part_ofSetSetoid_iff_rel board

/-- To prove refinement of key partitions it suffices that the coarser key is
constant on equal finer keys. -/
lemma byKey_le {α κ κ' : Type*} [DecidableEq α] {board : Finset α} {f : α → κ} {g : α → κ'}
    (h : ∀ x ∈ board, ∀ y ∈ board, f x = f y → g x = g y) : byKey board f ≤ byKey board g := by
  intro S hS
  obtain ⟨x, hx⟩ := (byKey board f).nonempty_of_mem_parts hS
  have hx' := (byKey board f).le hS hx
  refine ⟨(byKey board g).part x, (byKey board g).part_mem.mpr hx', ?_⟩
  intro y hy
  have hy' : y ∈ (byKey board f).part x := by rwa [(byKey board f).part_eq_of_mem hS hx]
  obtain ⟨_, hyb, hf⟩ := mem_byKey_part.mp hy'
  exact mem_byKey_part.mpr ⟨hx', hyb, h x hx' y hyb hf⟩

/-- The padded board `[0,2^L) × [0,2^L)` in lower-left-corner coordinates. -/
def squareBoard (L : ℕ) : Finset (ℕ × ℕ) := range (2^L) ×ˢ range (2^L)

/-- Address of the level-`j` square containing a unit cell. -/
def address (j : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / 2^j, x.2 / 2^j)

/-- The partition into aligned side-`2^j` squares, intersected with `board`. -/
def dyadic (board : Finset (ℕ × ℕ)) (j : ℕ) : Finpartition board := byKey board (address j)

lemma address_add (j k : ℕ) (x : ℕ × ℕ) : address (j+k) x = address k (address j x) := by
  simp only [address, pow_add, Nat.div_div_eq_div_mul]

lemma dyadic_mono (board : Finset (ℕ × ℕ)) : Monotone (dyadic board) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact byKey_le fun x _ y _ hxy => by rw [address_add, address_add, hxy]

/-- The full side-`2^j` tile with quotient address `a`. -/
def tile (j : ℕ) (a : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Ico (a.1 * 2^j) (a.1 * 2^j + 2^j) ×ˢ Ico (a.2 * 2^j) (a.2 * 2^j + 2^j)

lemma mem_tile {j : ℕ} {a y : ℕ × ℕ} : y ∈ tile j a ↔ address j y = a := by
  have hs : 0 < 2^j := by positivity
  have coord (t c : ℕ) : (c * 2^j ≤ t ∧ t < c * 2^j + 2^j) ↔ t / 2^j = c := by
    rw [Nat.div_eq_iff hs]; omega
  simp only [tile, mem_product, mem_Ico, coord, Prod.ext_iff, address]

lemma tile_card (j : ℕ) (a : ℕ × ℕ) : (tile j a).card = (2^j)^2 := by
  simp [tile, Nat.card_Ico, sq]

lemma mem_squareBoard {L : ℕ} {x : ℕ × ℕ} : x ∈ squareBoard L ↔ address L x = (0,0) := by
  have hs : 0 < 2^L := by positivity
  simp only [squareBoard, mem_product, mem_range, Prod.ext_iff, address, Nat.div_eq_zero_iff_lt hs]

/-- On the padded board and below its top exponent the parts are *full* squares,
not clipped edge fragments. -/
lemma dyadic_part_eq_tile {j L : ℕ} (hj : j ≤ L) {x : ℕ × ℕ} (hx : x ∈ squareBoard L) :
    (dyadic (squareBoard L) j).part x = tile j (address j x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  ext y
  rw [dyadic, mem_byKey_part, mem_tile]
  refine ⟨fun h => h.2.2.symm, fun hy => ⟨hx, mem_squareBoard.mpr ?_, hy.symm⟩⟩
  rw [address_add, hy, ← address_add]
  exact mem_squareBoard.mp hx

lemma dyadic_part_card {j L : ℕ} (hj : j ≤ L) {H : Finset (ℕ × ℕ)}
    (hH : H ∈ (dyadic (squareBoard L) j).parts) : H.card = (2^j)^2 := by
  obtain ⟨x, hx⟩ := (dyadic _ _).nonempty_of_mem_parts hH
  have h := dyadic_part_eq_tile hj ((dyadic _ _).le hH hx)
  rw [(dyadic _ _).part_eq_of_mem hH hx] at h
  rw [h, tile_card]

/-- Concrete unbanned version of joint block/top selection on a square board.
The top has exactly the requested side at the chosen block, not merely at least one atom. -/
theorem exists_square_block {L M : ℕ} {b w : ℕ × ℕ → ℝ} {d U ε : ℝ}
    (h : Bounds (squareBoard L) b w d U) (cut : ℕ → ℕ) (hc : Monotone cut) (hL : cut M ≤ L)
    (hε : 0 ≤ ε) (hM : 2 ≤ M * (rate d U * ε * (d/2))) :
    ∃ i < M, ∃ H ∈ (dyadic (squareBoard L) (cut (i+1))).parts, H.card = (2^(cut (i+1)))^2 ∧
      Buffered H b w d U ∧ (bad (dyadic (squareBoard L)) (cut i) (cut (i+1)) H b w d U).card ≤ ε * H.card := by
  have hs : (squareBoard L).Nonempty := ⟨(0,0), by simp [squareBoard]⟩
  have hd := h.density_pos
  obtain ⟨i, hi, H, hH, _, hok, hb⟩ := exists_block_top (dyadic_mono _) hs h cut
    (fun i _ => hc (Nat.le_succ i)) hε hM (fun _ => ∅) (by intro _ _; simp [area]; positivity)
  exact ⟨i, hi, H, hH, dyadic_part_card ((hc (Nat.succ_le_of_lt hi)).trans hL) hH, hok, hb⟩

end

end E101.Jensen
