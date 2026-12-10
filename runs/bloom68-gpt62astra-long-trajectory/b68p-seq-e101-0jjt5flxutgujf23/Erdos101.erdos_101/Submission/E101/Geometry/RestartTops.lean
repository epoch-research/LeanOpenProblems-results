import Submission.E101.Geometry.RestartSource
import Submission.E101.Extract.JensenFixedBottom

/-! # Fixed bottom, unbounded tops strictly clear of the padded region

It is not affordable to ban the entire padding. Ban tops covered by two
narrow strips around the last knots. A buffered top contains a bit; if
its far vertex overshoots a last knot, the *whole top* is in those strips.
The two low edges need no exception, since knot zero is at address zero.
-/
namespace E101.Restart
noncomputable section
open Finset RankBill RankTree
open RankLocal (siteBit)
open scoped Classical

/-- Width at most `2*h` in each of the two transverse directions. -/
def strips (P h x y : ℕ) : Finset Addr :=
  (Ico (x-h) (x+h) ×ˢ range P) ∪ (range P ×ˢ Ico (y-h) (y+h))

def ban (N J x y : ℕ) : Finset (Finset Addr) :=
  (Jensen.dyadic (Jensen.squareBoard N) J).parts.filter (· ⊆ strips (2^N) (2^J) x y)

theorem ban_area (N J x y : ℕ) : Jensen.area (ban N J x y) ≤ 4 * (2:ℝ)^J * (2:ℝ)^N := by
  let P := 2^N
  let h := 2^J
  have sub : (ban N J x y).biUnion id ⊆ strips P h x y := by
    intro p hp
    obtain ⟨H, hH, hp⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hH).2 hp
  have count : (strips P h x y).card ≤ 4*h*P := calc
    _ ≤ _ := card_union_le ..
    _ ≤ (2*h)*P + P*(2*h) := by
      simp only [card_product, Nat.card_Ico, card_range]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have subparts : ban N J x y ⊆ (Jensen.dyadic (Jensen.squareBoard N) J).parts := filter_subset ..
  rw [Jensen.area_eq_card_union subparts]
  exact_mod_cast (card_le_card sub).trans count

private theorem extent_of_hit {S : Node} {N x y : ℕ}
    (part : S.cells ∈ (Jensen.dyadic (Jensen.squareBoard N) S.lev).parts)
    (free : S.cells ∉ ban N S.lev x y) {p} (hp : p ∈ S.cells) (hx : p.1 ≤ x) (hy : p.2 ≤ y) :
    S.rect.xHi ≤ x ∧ S.rect.yHi ≤ y := by
  by_contra out
  apply free (mem_filter.mpr ⟨part, ?_⟩)
  intro z hz
  have hzB := (Jensen.dyadic _ _).le part hz
  obtain ⟨z₁,z₂⟩ : z.1 < 2^N ∧ z.2 < 2^N := by simpa [Jensen.squareBoard] using hzB
  have pos := Rect.mem_cells.mp hp
  have bp := Rect.mem_cells.mp hz
  simp only [Node.rect, Rect.square] at pos bp out
  change z ∈ strips (2^N) S.side x y
  simp only [strips, mem_union, mem_product, mem_Ico, mem_range]; omega

private theorem exists_hit_of_buffered {sites H : Finset Addr} {w : Addr → ℝ} {d U : ℝ} (hd : 0 < d)
    (buf : Jensen.Buffered H (siteBit sites) w d U) : ∃ p ∈ H, p ∈ sites := by
  by_contra! none
  have zero : Jensen.mean H (siteBit sites) = 0 := by
    unfold Jensen.mean siteBit; rw [sum_eq_zero fun p hp => if_neg (none p hp), zero_div]
  linarith only [zero, buf.1, hd]

/-- Interior extent concerns the **far vertices**, not just the last cells.
Use it on the address returned by `harvest_of_top`. -/
structure GoodTop {W R : Type*} [Fintype W] {D : FourDiagram W R} {A : Finset R} {gap : ℝ}
    (T : Table D A gap) (δ ε : ℝ) (j J : ℕ) (H : Finset Addr) : Prop where
  fits : J ≤ height (Fintype.card W)
  part : H ∈ (Jensen.dyadic (Jensen.squareBoard (height (Fintype.card W))) J).parts
  extent : ∀ a, (Node.mk J a).cells = H →
    (Node.mk J a).rect.xHi ≤ T.G.o.1 + T.G.n ∧ (Node.mk J a).rect.yHi ≤ T.G.o.2 + T.G.m
  buffered : Jensen.Buffered H (siteBit T.sites) T.tariff (lower δ) (cap δ)
  failure : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard (height (Fintype.card W)))) j J H
    (siteBit T.sites) T.tariff (lower δ) (cap δ)).card ≤ ε*H.card

/-- For a *finite* list of requested levels, get one late board on which
both the height and the whole excluded area satisfy the fixed-bottom test. -/
private theorem room (n x y : ℕ → ℕ) (grow : ∀ i, i ≤ n i) {d : ℝ} (hd : 0 < d) (T K : ℕ) :
    ∃ i ≥ K, T ≤ height (n i) ∧ ∀ J ≤ T,
      Jensen.area (ban (height (n i)) J (x i) (y i)) ≤ (d/2)*(Jensen.squareBoard (height (n i))).card := by
  let i := max K (max (2^T) ⌈8*(2:ℝ)^T/d⌉₊)
  let N := height (n i)
  have hi : i ≤ 2^N := (grow i).trans ((Nat.le_add_right _ 2).trans (paddedSide_bounds _).1)
  have hT : 2^T ≤ 2^N := ((le_max_left ..).trans (le_max_right ..)).trans hi
  have hcost : ⌈8*(2:ℝ)^T/d⌉₊ ≤ 2^N := ((le_max_right ..).trans (le_max_right ..)).trans hi
  have h : 8*(2:ℝ)^T ≤ (2:ℝ)^N * d := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by exact_mod_cast hcost))
  refine ⟨i, le_max_left .., (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hT, fun J hJ => ?_⟩
  rw [board_card]; push_cast
  calc
    _ ≤ 4 * (2:ℝ)^J * (2:ℝ)^N := ban_area ..
    _ ≤ 4 * (2:ℝ)^T * (2:ℝ)^N := by gcongr; norm_num
    _ ≤ d/2 * ((2:ℝ)^N)^2 := by nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^N by positivity)]

variable {gap δ : ℝ}

/-- Choose one bottom exponent, *after* the tolerance. No condition on
spacing of successive arities: the enumerated boards need only dominate
their indices (reindex any unbounded input this way). -/
theorem exists_fixed_top (S : ℕ → Source gap δ) (T : ∀ i, Table (S i).D (S i).rows gap)
    (grow : ∀ i, i+2 ≤ (S i).numW) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ K : ℕ, ∃ i ≥ K, ∃ J ≥ max (j+1) K, ∃ H, GoodTop (T i) δ ε j J H := by
  have hd : 0 < lower δ := by unfold lower; positivity
  obtain ⟨j, hj⟩ := Jensen.exists_fixed_bottom
    (P := fun i => Jensen.dyadic (Jensen.squareBoard (height (S i).numW)))
    (fun i => Jensen.dyadic_mono _) (fun i => board_nonempty _)
    (fun i => (T i).bounds hδ ((Nat.le_add_left 2 i).trans (grow i)) (S i).dense) hε
    (fun i => height (S i).numW) (fun i J => ban (height (S i).numW) J (T i).G.n (T i).G.m)
    (room _ _ _ (fun i => (Nat.le_add_right i 2).trans (grow i)) hd)
  refine ⟨j, fun K => ?_⟩
  obtain ⟨i, hi, J, hJ, fit, H, part, free, buf, bad⟩ := hj K
  obtain ⟨p, hp, hs⟩ := exists_hit_of_buffered hd buf
  obtain ⟨hx, hy⟩ := (T i).site_extent hs
  refine ⟨i, hi, J, hJ, H, fit, part, fun a he => ?_, buf, bad⟩
  rw [(T i).origin, Prod.fst_zero, Prod.snd_zero, zero_add, zero_add]
  exact extent_of_hit (S := ⟨J,a⟩) (he ▸ part) (he ▸ free) (he ▸ hp) hx hy

end
end E101.Restart
