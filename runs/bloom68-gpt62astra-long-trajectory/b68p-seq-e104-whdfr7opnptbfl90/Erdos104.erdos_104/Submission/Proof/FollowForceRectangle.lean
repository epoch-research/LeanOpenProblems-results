import Submission.Proof.FollowLocalBar

/-!
# The hereditary rectangle input and cancellation on its actual four cells

`RectangleInput` is a finite threshold interface. It asks for just *one*
extracted full block in each sufficiently large sublist of the chosen side.
It says nothing about other blocks, about unwitnessed turns, or about how the
extraction is achieved. Heights are the unnormalized whole-curve pole degrees.
-/
namespace Audit104.FollowForce
open Audit104.Height Audit104.FollowLocal Finset
open scoped Classical
noncomputable section
variable {I E : Type*} {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The cells are original sites. In particular the turns are not choices of
roots furnished by a distance matrix. Physical row and column lists are sets. -/
structure Block (row col : E → I) (G : Finset E) where
  rows : Finset I
  cols : Finset I
  i₀ : rows
  j₀ : cols
  cell : rows → cols → E
  mem : ∀ i j, cell i j ∈ G
  row_eq : ∀ i j, row (cell i j) = i
  col_eq : ∀ i j, col (cell i j) = j

def chord (p q : Point F) : F := (p.x-q.x)*(p.y-q.y)
def sideRatio (row col : E → I) (pin : I → Point F) (site : E → Point F) (e : E) : F :=
  spoke (pin (row e)) (site e) / spoke (pin (col e)) (site e)

def crossRatio (a b c d : F) : F := a*b/(c*d)

variable {row col : E → I} {G : Finset E}

def Block.cross (B : Block row col G) (z : E → F) (i s : B.rows) (j t : B.cols) : F :=
  crossRatio (z (B.cell i j)) (z (B.cell s t)) (z (B.cell i t)) (z (B.cell s j))

def Block.maxDist (B : Block row col G) (k : Type*) [Field k] [Algebra k F] (pin : I → Point F) : ℕ :=
  let L := B.rows ∪ B.cols
  (L ×ˢ L).sup fun ij ↦ height k (chord (pin ij.1) (pin ij.2))

def Block.maxCross (B : Block row col G) (k : Type*) [Field k] [Algebra k F] (z : E → F) : ℕ :=
  univ.sup fun u : (B.rows × B.cols) × (B.rows × B.cols) ↦ height k (B.cross z u.1.1 u.2.1 u.1.2 u.2.2)

/-- Use `b = (ε/2)n²` for the measured side. Equivalently one can threshold
its projected physical edges, since that projection is injective on sites. -/
def RectangleInput (k : Type*) [Field k] [Algebra k F] (row col : E → I) (pin : I → Point F)
    (site : E → Point F) (b K : ℝ) : Prop :=
  ∀ G : Finset E, b ≤ G.card → ∃ B : Block row col G,
    (B.maxDist k pin : ℝ) ≤ K * (B.maxCross k (sideRatio row col pin site) : ℝ)

/-- Adapter for a projection-counted, *fixed-base-corner* comparison. This
is sufficient even if the upstream minor only supplies `ij × i₀j₀` turns.
There is no cardinality loss from counting the actual side edges. -/
theorem rectangleInput_of_corner (row col : E → I) (pin : I → Point F) (site : E → Point F)
    {b K : ℝ} (hK : 0 ≤ K) (inj : Function.Injective (fun e ↦ (row e,col e)))
    (h : ∀ G : Finset E, b ≤ (G.image fun e ↦ (row e,col e)).card → ∃ B : Block row col G,
      (B.maxDist k pin : ℝ) ≤ K * ((univ.sup fun ij : B.rows × B.cols ↦
        height k (B.cross (sideRatio row col pin site) ij.1 B.i₀ ij.2 B.j₀)) : ℕ)) :
    RectangleInput k row col pin site b K := by
  intro G hG
  obtain ⟨B,hB⟩ := h G (by rwa [card_image_of_injective _ inj])
  refine ⟨B,hB.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hK)⟩
  apply Finset.sup_le; intro ij _
  exact le_sup (s := univ) (b := (ij,(B.i₀,B.j₀))) (f := fun u : (B.rows × B.cols) × (B.rows × B.cols) ↦
    height k (B.cross (sideRatio row col pin site) u.1.1 u.2.1 u.1.2 u.2.2)) (mem_univ _)

/-- Even arbitrary signed row/column prices cancel. No divisor, product
formula, algebraicity or positivity is required of the prices. -/
theorem signed_rectangle (a b c d u v x y : ℝ) :
    |a+b-c-d| ≤ |a-(u-x)| + |b-(v-y)| + |c-(u-y)| + |d-(v-x)| := by
  rw [show a+b-c-d = (a-(u-x))+(b-(v-y))-(c-(u-y))-(d-(v-x)) by ring]
  exact (abs_sub ..).trans <| add_le_add ((abs_sub ..).trans <|
    add_le_add (abs_add_le ..) le_rfl) le_rfl

/-- More generally any *signed* zero-margin array of multipliers annihilates
row-minus-column prices; the four unit coefficients are just a special case. -/
theorem balanced_weights {R C : Type*} [Fintype R] [Fintype C] (w : R → C → ℝ)
    (hr : ∀ i, ∑ j, w i j = 0) (hc : ∀ j, ∑ i, w i j = 0) (u : R → ℝ) (v : C → ℝ) :
    ∑ i, ∑ j, w i j * (u i - v j) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hr, zero_mul, zero_sub, sum_neg_distrib, neg_eq_zero]
  rw [sum_comm]; simp [← sum_mul, hc]

theorem ord_cross (P : Place k F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    P.ord (crossRatio a b c d) = P.ord a + P.ord b - P.ord c - P.ord d := by
  rw [crossRatio, P.ord_div (mul_ne_zero ha hb) (mul_ne_zero hc hd), P.ord_mul ha hb, P.ord_mul hc hd]; ring

/-- `V` need only support the *orders of the measured ratios*. The two
histories are real and can be unrelated at different places. -/
def sideCost (V : Finset (Place k F)) (row col : E → I) (z : E → F) (U W : V → I → ℝ) (e : E) : ℝ :=
  ∑ v : V, |(v.1.ord (z e) : ℝ) - (U v (row e) - W v (col e))|

theorem cross_height_le (B : Block row col G) (V : Finset (Place k F)) (z : E → F)
    (hnz : ∀ e, z e ≠ 0) (hoff : ∀ v ∉ V, ∀ e, v.ord (z e) = 0) (U W : V → I → ℝ)
    (i s : B.rows) (j t : B.cols) :
    (height k (B.cross z i s j t) : ℝ) ≤
      sideCost V row col z U W (B.cell i j) + sideCost V row col z U W (B.cell s t) +
      sideCost V row col z U W (B.cell i t) + sideCost V row col z U W (B.cell s j) := by
  have horder (P : Place k F) := ord_cross P (hnz (B.cell i j)) (hnz (B.cell s t))
    (hnz (B.cell i t)) (hnz (B.cell s j))
  change ∀ P : Place k F, P.ord (B.cross z i s j t) = _ at horder
  have hs : Function.support (fun v : Place k F ↦ v.pole (B.cross z i s j t)) ⊆ ↑V := by
    intro v hv; by_contra hout; apply hv; simp [Place.pole, horder, hoff v hout]
  rw [height, finsum_eq_sum_of_support_subset _ hs, ← sum_coe_sort, Nat.cast_sum]
  simp only [sideCost, ← sum_add_distrib]; apply sum_le_sum; intro v _
  simp only [B.row_eq, B.col_eq]
  calc
    _ ≤ |(v.1.ord (B.cross z i s j t) : ℝ)| := by
      exact_mod_cast (show (v.1.pole (B.cross z i s j t) : ℤ) ≤ |v.1.ord (B.cross z i s j t)| by
        have h₁ := abs_nonneg (v.1.ord (B.cross z i s j t))
        have h₂ := neg_le_abs (v.1.ord (B.cross z i s j t))
        unfold Place.pole; omega)
    _ ≤ _ := by rw [horder]; push_cast; apply signed_rectangle

/-- If every retained side is cheap relative to one pair of signed histories,
*all* rectangles on the block are cheap. One witnessed side on the block is
already expensive in distance. -/
theorem block_obstruction (B : Block row col G) (V : Finset (Place k F)) (pin : I → Point F)
    (site : E → Point F) (U W : V → I → ℝ) {K J t : ℝ} (hK : 0 ≤ K)
    (hnz : ∀ e, sideRatio row col pin site e ≠ 0)
    (hoff : ∀ v ∉ V, ∀ e, v.ord (sideRatio row col pin site e) = 0)
    (hfloor : ∀ e, J ≤ (height k (chord (pin (row e)) (pin (col e))) : ℝ))
    (hB : (B.maxDist k pin : ℝ) ≤ K * (B.maxCross k (sideRatio row col pin site) : ℝ))
    (hcost : ∀ e ∈ G, sideCost V row col (sideRatio row col pin site) U W e ≤ t) : J ≤ K*(4*t) := by
  let z := sideRatio row col pin site
  have hd := hfloor (B.cell B.i₀ B.j₀)
  rw [B.row_eq,B.col_eq] at hd
  have hh : height k (chord (pin B.i₀) (pin B.j₀)) ≤ B.maxDist k pin :=
    le_sup (s := (B.rows ∪ B.cols) ×ˢ (B.rows ∪ B.cols)) (b := ((B.i₀:I),(B.j₀:I))) (f := fun ij : I × I ↦ height k (chord (pin ij.1) (pin ij.2)))
      (mem_product.mpr ⟨mem_union_left _ B.i₀.2, mem_union_right _ B.j₀.2⟩)
  apply (hd.trans (Nat.cast_le.mpr hh)).trans (hB.trans (mul_le_mul_of_nonneg_left ?_ hK))
  obtain ⟨u,_,hu⟩ := exists_mem_eq_sup univ ⟨((B.i₀,B.j₀),(B.i₀,B.j₀)),mem_univ _⟩
    (fun a : (B.rows × B.cols) × (B.rows × B.cols) ↦ height k (B.cross z a.1.1 a.2.1 a.1.2 a.2.2))
  change (B.maxCross k z : ℝ) ≤ _; unfold Block.maxCross; rw [hu]
  apply (cross_height_le B V z hnz hoff U W u.1.1 u.2.1 u.1.2 u.2.2).trans
  rw [show 4*t = t+t+t+t by ring]
  exact add_le_add (add_le_add (add_le_add (hcost _ (B.mem u.1.1 u.1.2)) (hcost _ (B.mem u.2.1 u.2.2)))
    (hcost _ (B.mem u.1.1 u.2.2))) (hcost _ (B.mem u.2.1 u.1.2))

/-- The whole-table lower bound for *any* fixed signed histories. The
rectangle input is called only at the displayed physical threshold `b`. -/
theorem rectangle_forces_cost [Fintype E] (V : Finset (Place k F)) (pin : I → Point F)
    (site : E → Point F) (U W : V → I → ℝ) {K J b t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hgap : K*(4*t) < J) (hdens : 2*b ≤ Fintype.card E)
    (hnz : ∀ e, sideRatio row col pin site e ≠ 0)
    (hoff : ∀ v ∉ V, ∀ e, v.ord (sideRatio row col pin site e) = 0)
    (hfloor : ∀ e, J ≤ (height k (chord (pin (row e)) (pin (col e))) : ℝ))
    (rect : RectangleInput k row col pin site b K) :
    b*t ≤ ∑ e, sideCost V row col (sideRatio row col pin site) U W e := by
  let cost := sideCost V row col (sideRatio row col pin site) U W
  let G := univ.filter fun e ↦ cost e ≤ t
  have hg : (G.card : ℝ) < b := by
    by_contra! h; obtain ⟨B,hB⟩ := rect G h
    exact hgap.not_ge (block_obstruction B V pin site U W hK hnz hoff hfloor hB fun e he ↦ (mem_filter.mp he).2)
  have hh := card_sdiff_add_card_eq_card (subset_univ G)
  rw [card_univ] at hh
  have hh' : ((univ \ G).card : ℝ) + G.card = Fintype.card E := by exact_mod_cast hh
  calc
    b*t ≤ ((univ \ G).card : ℝ)*t := mul_le_mul_of_nonneg_right (by linarith) ht
    _ = ∑ _e ∈ univ \ G, t := by simp
    _ ≤ ∑ e ∈ univ \ G, cost e := sum_le_sum fun e he ↦ le_of_not_ge fun h ↦
      (mem_sdiff.mp he).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

end
end Audit104.FollowForce
