import Submission.D25.Defect25
import Submission.D25.Carrier25

/-!
# Walk-current meshes on the closed unit square

The mesh edges carry walks in unions of local graphs over straight segments.
Their endpoint divergences cancel around each cell. On the outer boundary,
the coarse `0 → 1` side evaluation is the change of the color-`1` indicator
along the bottom side, hence is exactly one.
-/

noncomputable section

namespace MeshSquare25

open Set FC25
open scoped BigOperators

/-- The parameter square, with the standard (sup) product metric. -/
abbrev X := unitInterval × unitInterval

/-- The four sides of the parameter square, including their corners. -/
def boundary : Set X := {x | x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1}

theorem isClosed_boundary : IsClosed boundary :=
  (isClosed_eq continuous_fst continuous_const).union <|
    (isClosed_eq continuous_fst continuous_const).union <|
      (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)

/-- Coordinates are clipped at the last grid point, so the grid is total on `ℕ × ℕ`. -/
def coord (n i : ℕ) : unitInterval :=
  ⟨(min i n : ℕ) / (n : ℝ), unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast min_le_right i n)⟩

@[simp] theorem coord_zero (n : ℕ) : coord n 0 = 0 := by
  apply Subtype.ext
  simp [coord]

@[simp] theorem coord_last {n : ℕ} (hn : 0 < n) : coord n n = 1 := by
  apply Subtype.ext
  simp [coord, Nat.ne_of_gt hn]

theorem coord_mono (n : ℕ) : Monotone (coord n) := by
  intro i j hij
  change ((min i n : ℕ) : ℝ) / n ≤ ((min j n : ℕ) : ℝ) / n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast min_le_min_right n hij

theorem dist_coord_succ {i n : ℕ} (hi : i < n) :
    dist (coord n i) (coord n (i+1)) = 1 / (n : ℝ) := by
  have h : ((coord n i : unitInterval) : ℝ) ≤ coord n (i+1) := coord_mono n (Nat.le_succ i)
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
  simp [coord, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), Nat.cast_add, add_div]

/-- Lower-left corner of cell `(i,j)` (also defined at outer vertices). -/
def grid (n i j : ℕ) : X := (coord n i, coord n j)

private theorem grid_le_east (n i j : ℕ) : grid n i j ≤ grid n (i+1) j :=
  ⟨coord_mono n (Nat.le_succ i), le_rfl⟩

private theorem grid_le_north (n i j : ℕ) : grid n i j ≤ grid n i (j+1) :=
  ⟨le_rfl, coord_mono n (Nat.le_succ j)⟩

theorem dist_grid_east {n i : ℕ} (hi : i < n) (j : ℕ) :
    dist (grid n i j) (grid n (i+1) j) = 1 / (n : ℝ) := by
  simp only [grid, dist_prod_same_right, dist_coord_succ hi]

theorem dist_grid_north {n j : ℕ} (hj : j < n) (i : ℕ) :
    dist (grid n i j) (grid n i (j+1)) = 1 / (n : ℝ) := by
  simp only [grid, dist_prod_same_left, dist_coord_succ hj]

/-- For neighboring vertices of the grid one factor is a singleton: this box
is precisely the horizontal or vertical closed straight segment. -/
private def box (x y : X) : Set X := Icc x.1 y.1 ×ˢ Icc x.2 y.2

private theorem box_preconnected (x y : X) : IsPreconnected (box x y) :=
  isPreconnected_Icc.prod isPreconnected_Icc

private theorem box_start {x y : X} (h : x ≤ y) : x ∈ box x y :=
  ⟨⟨le_rfl, h.1⟩, ⟨le_rfl, h.2⟩⟩

private theorem box_end {x y : X} (h : x ≤ y) : y ∈ box x y :=
  ⟨⟨h.1, le_rfl⟩, ⟨h.2, le_rfl⟩⟩

private theorem dist_le_of_mem_interval {a b t : unitInterval} (ht : t ∈ Icc a b) :
    dist t a ≤ dist a b := by
  have hat : (a : ℝ) ≤ t := ht.1
  have htb : (t : ℝ) ≤ b := ht.2
  rw [dist_comm a b, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hat), abs_of_nonneg (sub_nonneg.mpr (hat.trans htb))]
  exact sub_le_sub_right htb _

private theorem dist_le_of_mem_box {x y z : X} (hz : z ∈ box x y) :
    dist z x ≤ dist x y := by
  rw [Prod.dist_eq, Prod.dist_eq (x := x) (y := y)]
  exact max_le_max (dist_le_of_mem_interval hz.1) (dist_le_of_mem_interval hz.2)

private theorem east_snd {n i j : ℕ} {z : X}
    (hz : z ∈ box (grid n i j) (grid n (i+1) j)) : z.2 = coord n j :=
  le_antisymm hz.2.2 hz.2.1

private theorem north_fst {n i j : ℕ} {z : X}
    (hz : z ∈ box (grid n i j) (grid n i (j+1))) : z.1 = coord n i :=
  le_antisymm hz.1.2 hz.1.1

variable {W : Type*} [Fintype W]

/-- A walk between the chosen endpoint labels. Every label in the walk has a
witness on the same geometric edge, including when the walk is empty. -/
private structure EdgeWalk (G : X → SimpleGraph W) (K : W → Set X) (label : X → W) (x y : X) where
  walk : (Carrier25.unionGraph (box x y) G).Walk (label x) (label y)
  covered : ∀ v ∈ walk.support, ∃ z ∈ box x y, z ∈ K v

private def makeEdge {G : X → SimpleGraph W} {K : W → Set X} {label : X → W}
    (hK : ∀ v, IsClosed (K v)) (hlabel : ∀ x, x ∈ K (label x))
    (hlocal : ∀ z a b, z ∈ K a → z ∈ K b → (G z).Reachable a b)
    (hinternal : ∀ z ⦃a b⦄, (G z).Adj a b → z ∈ K a ∩ K b)
    (x y : X) (hxy : x ≤ y) : EdgeWalk G K label x y := by
  have hr : (Carrier25.unionGraph (box x y) G).Reachable (label x) (label y) :=
    Carrier25.unionGraph_reachable hK (box_preconnected x y)
      (fun z _ ↦ mem_iUnion.mpr ⟨label z, hlabel z⟩) (fun z _ ↦ hlocal z)
      (box_start hxy) (box_end hxy) (hlabel x) (hlabel y)
  let p := Classical.choice hr
  refine ⟨p, Carrier25.walk_support_covered ?_ p ⟨x, box_start hxy, hlabel x⟩⟩
  exact Carrier25.unionGraph_edge_witness (fun z _ ↦ hinternal z)

section EdgeFacts

variable {G : X → SimpleGraph W} {K : W → Set X} {label : X → W} {x y : X}
    (e : EdgeWalk G K label x y) [DecidableEq W]

omit [Fintype W] in
private theorem edge_witness (a b : W) (h : walkCurrent e.walk a b ≠ 0) :
    ∃ z, (G z).Adj a b ∧ dist z x ≤ dist x y := by
  have hab : (Carrier25.unionGraph (box x y) G).Adj a b := by
    by_contra hnon
    exact h (walkCurrent_supported e.walk a b hnon)
  obtain ⟨z, hz, hadj⟩ := Carrier25.unionGraph_adj.mp hab
  exact ⟨z, hadj, dist_le_of_mem_box hz⟩

omit [Fintype W] [DecidableEq W] in
private theorem support_avoids (q : W → Fin 3) (c : Fin 3)
    (h : ∀ z ∈ box x y, ∀ v, z ∈ K v → q v ≠ c) : ∀ v ∈ e.walk.support, q v ≠ c := by
  intro v hv
  obtain ⟨z, hz, hzv⟩ := e.covered v hv
  exact h z hz v hzv

private theorem chi_two_colors (q : W → Fin 3)
    (h : ∀ z ∈ box x y, ∀ v, z ∈ K v → q v ≠ 2) :
    χ q (walkCurrent e.walk) =
      (if q (label y) = 1 then 1 else 0) - (if q (label x) = 1 then 1 else 0) := by
  apply χ_walkCurrent_of_two_colors
  intro v hv
  exact (show ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 by decide) _ (support_avoids e q 2 h v hv)

private theorem chi_missing (q : W → Fin 3)
    (h : (∀ z ∈ box x y, ∀ v, z ∈ K v → q v ≠ 0) ∨ (∀ z ∈ box x y, ∀ v, z ∈ K v → q v ≠ 1)) :
    χ q (walkCurrent e.walk) = 0 :=
  χ_walkCurrent_eq_zero_of_missing_color q e.walk (h.imp (support_avoids e q 0) (support_avoids e q 1))

end EdgeFacts

omit [Fintype W] in
private theorem curl_skew (H V : ℕ → ℕ → Current W)
    (hH : ∀ i j, Antisymmetric (H i j)) (hV : ∀ i j, Antisymmetric (V i j)) (i j : ℕ) :
    Antisymmetric (GS25.curl H V i j) := by
  intro a b
  simp only [GS25.curl, Pi.add_apply, Pi.sub_apply]
  rw [hH i j a b, hV (i+1) j a b, hH i (j+1) a b, hV i j a b]
  abel

/-- Each of the four vertex terms occurs once with each sign. -/
private theorem curl_closed (H V : ℕ → ℕ → Current W) (d : ℕ → ℕ → W → ℤ)
    (hH : ∀ i j a, divergence (H i j) a = d i j a - d (i+1) j a)
    (hV : ∀ i j a, divergence (V i j) a = d i j a - d i (j+1) a) (i j : ℕ) (a : W) :
    divergence (GS25.curl H V i j) a = 0 := by
  simp only [GS25.curl, divergence, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  change divergence (H i j) a + divergence (V (i+1) j) a - divergence (H i (j+1)) a -
      divergence (V i j) a = 0
  rw [hH, hV, hH, hV]
  abel

/-- Side evaluation is an additive character on integer currents. -/
private def chiHom (q : W → Fin 3) : Current W →+ ℤ where
  toFun := χ q
  map_zero' := by simp [χ]
  map_add' := by simp [χ, Finset.sum_add_distrib]

private theorem chiHom_apply (q : W → Fin 3) (F : Current W) : chiHom q F = χ q F := rfl

private theorem chi_boundary (q : W → Fin 3) (n : ℕ) (H V : ℕ → ℕ → Current W) (f : ℕ → ℤ)
    (bottom : ∀ i, χ q (H i 0) = f (i+1) - f i) (top : ∀ i, χ q (H i n) = 0)
    (left : ∀ j, χ q (V 0 j) = 0) (right : ∀ j, χ q (V n j) = 0) :
    χ q (GS25.boundary n H V) = f n - f 0 := by
  change chiHom q (GS25.boundary n H V) = _
  simp only [GS25.boundary, map_add, map_sum, map_sub, chiHom_apply, bottom, top, left, right,
    sub_zero, sub_self, Finset.sum_const_zero, add_zero]
  exact Finset.sum_range_sub f n

section Construction

variable (G : X → SimpleGraph W) (K : W → Set X) (q : W → Fin 3)
    (hK : ∀ v, IsClosed (K v)) (hcover : ∀ x, ∃ v, x ∈ K v)
    (hlocal : ∀ x a b, x ∈ K a → x ∈ K b → (G x).Reachable a b)
    (hinternal : ∀ x ⦃a b⦄, (G x).Adj a b → x ∈ K a ∩ K b)
    (hbottom : ∀ x v, x ∈ K v → x.2 = 0 → q v ≠ 2)
    (hleft : ∀ x v, x ∈ K v → x.1 = 0 → q v ≠ 1)
    (htop : ∀ x v, x ∈ K v → x.2 = 1 → q v ≠ 0)
    (hright : ∀ x v, x ∈ K v → x.1 = 1 → q v ≠ 0)

include hK hcover hlocal hinternal hbottom hleft htop hright

/-- Construct the mesh on a prescribed positive `n × n` grid. In fact the
coarse side evaluation of its counterclockwise boundary is exactly `+1`. -/
theorem exists_mesh_of_spacing (n : ℕ) (hn : 0 < n) {r : ℝ} (hstep : 1 / (n : ℝ) < r) :
    ∃ M : Defect25.Mesh G boundary r, M.n = n ∧ M.loc = grid n ∧
      χ q (GS25.boundary M.n M.H M.V) = 1 := by
  classical
  choose label hlabel using hcover
  let east (i j : ℕ) := makeEdge hK hlabel hlocal hinternal _ _ (grid_le_east n i j)
  let north (i j : ℕ) := makeEdge hK hlabel hlocal hinternal _ _ (grid_le_north n i j)
  let H (i j : ℕ) := walkCurrent (east i j).walk
  let V (i j : ℕ) := walkCurrent (north i j).walk
  have nearE (i : ℕ) (hi : i < n) (j : ℕ) : dist (grid n i j) (grid n (i+1) j) < r := by
    rwa [dist_grid_east hi]
  have nearN (i j : ℕ) (hj : j < n) : dist (grid n i j) (grid n i (j+1)) < r := by
    rwa [dist_grid_north hj]
  -- The exact evaluation on each bottom edge is the change of this indicator;
  -- the other three sides all miss one end color of the evaluated simplex side.
  let f (i : ℕ) : ℤ := if q (label (grid n i 0)) = 1 then 1 else 0
  have bot (i : ℕ) : χ q (H i 0) = f (i+1) - f i :=
    chi_two_colors (east i 0) q (fun z hz v hv ↦ hbottom z v hv ((east_snd hz).trans (coord_zero n)))
  have top (i : ℕ) : χ q (H i n) = 0 := chi_missing (east i n) q <|
    Or.inl fun z hz v hv ↦ htop z v hv ((east_snd hz).trans (coord_last hn))
  have left (j : ℕ) : χ q (V 0 j) = 0 := chi_missing (north 0 j) q <|
    Or.inr fun z hz v hv ↦ hleft z v hv ((north_fst hz).trans (coord_zero n))
  have right (j : ℕ) : χ q (V n j) = 0 := chi_missing (north n j) q <|
    Or.inl fun z hz v hv ↦ hright z v hv ((north_fst hz).trans (coord_last hn))
  have hf0 : f 0 = 0 := by
    simp [f, hleft (grid n 0 0) _ (hlabel _) (coord_zero n)]
  have hfn : f n = 1 := by
    have h₀ := hright (grid n n 0) _ (hlabel _) (coord_last hn)
    have h₂ := hbottom (grid n n 0) _ (hlabel _) (coord_zero n)
    have h₁ := (show ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1 by decide) _ h₀ h₂
    simp [f, h₁]
  have total : χ q (GS25.boundary n H V) = 1 := by
    rw [chi_boundary q n H V f bot top left right, hfn, hf0, sub_zero]
  let M : Defect25.Mesh G boundary r := {
    n := n, loc := grid n, H := H, V := V
    nearH := fun i hi j _ ↦ nearE i hi j
    nearV := fun i _ j hj ↦ nearN i j hj
    edgeH := by
      intro i hi j _ a b hab
      obtain ⟨z, hG, hz⟩ := edge_witness (east i j) a b hab
      exact ⟨z, hG, hz.trans_lt (nearE i hi j)⟩
    edgeV := by
      intro i _ j hj a b hab
      obtain ⟨z, hG, hz⟩ := edge_witness (north i j) a b hab
      exact ⟨z, hG, hz.trans_lt (nearN i j hj)⟩
    perimH := by intro i _; simp [boundary, grid, hn]
    perimV := by intro j _; simp [boundary, grid, hn]
    skew := fun i _ j _ ↦ curl_skew H V (fun k l ↦ walkCurrent_antisymmetric (east k l).walk)
      (fun k l ↦ walkCurrent_antisymmetric (north k l).walk) i j
    closed := fun i _ j _ a ↦ curl_closed H V (fun k l b ↦ if b = label (grid n k l) then 1 else 0)
      (fun k l ↦ divergence_walkCurrent (east k l).walk) (fun k l ↦ divergence_walkCurrent (north k l).walk) i j a
    outgoing := by
      intro heq
      simp [heq, χ] at total }
  exact ⟨M, rfl, rfl, total⟩

/-- There is a mesh on the square for every strictly positive radius. -/
theorem exists_mesh {r : ℝ} (hr : 0 < r) : Nonempty (Defect25.Mesh G boundary r) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  have hstep : 1 / ((k+1 : ℕ) : ℝ) < r := by simpa only [Nat.cast_add, Nat.cast_one] using hk
  obtain ⟨M, _⟩ := exists_mesh_of_spacing G K q hK hcover hlocal hinternal hbottom hleft htop hright
    (k+1) (Nat.succ_pos _) hstep
  exact ⟨M⟩

end Construction

end MeshSquare25
