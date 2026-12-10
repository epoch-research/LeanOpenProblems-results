import Submission.CaptureFinite

/-! # Uniform soft square capture for `E713.H`

* `highRoot` and `dispersed` are the two finite embedding tests. Use `pinReady_of_rich`
  for a rich subgraph as in §2; no bounds on codegrees outside the root are needed in 2a.
* `soft_capture` is uniform in the host and `soft_capture_limsup` gives (1) for sequences
  of increasing orders. Neither theorem assumes any embedding tests or a rich core.
-/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

/-- Ordered simple two-paths `((x,y),v)` with at least one square completion `w`
for which both ambient diagonal codegrees are strictly less than `t`. -/
def softPaths {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) : Finset (Path V) :=
  univ.filter fun ⟨⟨x,y⟩,v⟩ => ∃ w, x ≠ y ∧ v ≠ w ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj w x ∧ G.Adj w y ∧
    (cg G x y : ℝ) < t ∧ (cg G v w : ℝ) < t

lemma softPaths_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) :
    softPaths G t ⊆ paths G G ⌊t⌋₊ := by
  rintro ⟨⟨x,y⟩,v⟩ h
  obtain ⟨w,hxy,hvw,e1,e2,e3,e4,h1,h2⟩ := (mem_filter.mp h).2
  exact mem_paths.mpr ⟨w,hxy,hvw,e1,e2,e3,e4,Nat.le_floor h1.le,Nat.le_floor h2.le⟩

/-- In a fixed trim, uniformly for `0 ≤ b ≤ b₀` and all sufficiently large orders,
fewer than `ε n²` paths have a square completion with neither diagonal of codegree
at least `b √n`. This counts paths once, not squares with multiplicities. -/
theorem soft_capture (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ),
      0 ≤ b → b ≤ b₀ → N₀ ≤ Fintype.card V → H.Free G →
      (∀ x, ((N G x).card : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      ((softPaths G (b * Real.sqrt (Fintype.card V))).card : ℝ) < ε*(Fintype.card V : ℝ)^2 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  have qe : 1 < (q:ℝ)*ε := (div_lt_iff₀ hε).mp hq
  have qp : 0 < (q:ℝ) := lt_trans (div_pos one_pos hε) hq
  obtain ⟨B,N₀,hB,cap⟩ := capture_nat q ⌈D^2⌉₊
  have br : 0 < Real.sqrt (B:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hB)
  refine ⟨(Real.sqrt (B:ℝ))⁻¹,inv_pos.mpr br,N₀,?_⟩
  intro V _ G b hb hsmall size free deg
  let n := Fintype.card V
  let s := Real.sqrt (n:ℝ)
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  let M := ⌊D*s⌋₊
  let a := ⌊b*s⌋₊
  have maxdeg (x : V) : (N G x).card ≤ M := Nat.le_floor (deg x)
  have mreal : (M:ℝ) ≤ D*s := Nat.floor_le (mul_nonneg hD sn)
  have trim : M^2 ≤ ⌈D^2⌉₊*n := by
    have h : (M:ℝ)^2 ≤ (⌈D^2⌉₊:ℝ)*(n:ℝ) := calc
      _ ≤ (D*s)^2 := by gcongr
      _ = _ := by rw [mul_pow,ss]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil (D^2)) (by positivity)
    exact_mod_cast h
  have ar : (a:ℝ) ≤ b*s := Nat.floor_le (mul_nonneg hb sn)
  have ba : Real.sqrt (B:ℝ)*(a:ℝ) ≤ s := calc
    _ ≤ Real.sqrt (B:ℝ)*((Real.sqrt (B:ℝ))⁻¹*s) :=
      mul_le_mul_of_nonneg_left (ar.trans (mul_le_mul_of_nonneg_right hsmall sn)) br.le
    _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ br.ne',one_mul]
  have small : B*a^2 ≤ n := by
    have h : (Real.sqrt (B:ℝ)*(a:ℝ))^2 ≤ s^2 := by gcongr
    rw [mul_pow,Real.sq_sqrt (by positivity),ss] at h; exact_mod_cast h
  have c := cap G M a free maxdeg trim size small
  let J := (softPaths G (b*s)).card
  have cnat : q*J < n^2 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (softPaths_subset G (b*s)))) c
  have cr : (q:ℝ)*(J:ℝ) < (n:ℝ)^2 := by exact_mod_cast cnat
  apply lt_of_mul_lt_mul_left (a := (q:ℝ)) _ qp.le
  change (q:ℝ)*(J:ℝ) < (q:ℝ)*(ε*(n:ℝ)^2)
  exact cr.trans_le (by rw [← mul_assoc]; simpa using mul_le_mul_of_nonneg_right qe.le (sq_nonneg (n:ℝ)))

/-- Normalization for (1), with the order including all isolated labels. -/
def pathRatio {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℝ) : ℝ :=
  ((softPaths G (b * Real.sqrt (Fintype.card V))).card : ℝ) / (Fintype.card V : ℝ)^2

open Filter Topology in
/-- The iterated limit of §3, along any sequence of orders tending to infinity. -/
theorem soft_capture_limsup {V : ℕ → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (D : ℝ) (hD : 0 ≤ D) (order : Tendsto (fun i => Fintype.card (V i)) atTop atTop)
    (free : ∀ i, H.Free (G i)) (trim : ∀ i x, ((N (G i) x).card : ℝ) ≤ D * Real.sqrt (Fintype.card (V i))) :
    Tendsto (fun b => limsup (fun i => pathRatio (G i) b) atTop) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b₀,hb₀,N₀,cap⟩ := soft_capture D (ε/2) hD (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hb₀] with b hb
  let u (i : ℕ) := pathRatio (G i) b
  have nn : ∀ᶠ i in atTop, 0 ≤ u i := Eventually.of_forall fun i => by dsimp [u,pathRatio]; positivity
  have ev : ∀ᶠ i in atTop, u i ≤ ε/2 := by
    filter_upwards [order.eventually (eventually_ge_atTop (max 1 N₀))] with i hi
    change max 1 N₀ ≤ Fintype.card (V i) at hi
    have hp : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast (show 0 < Fintype.card (V i) by omega)
    exact ((div_lt_iff₀ (sq_pos_of_pos hp)).mpr (cap (G i) b hb.1.le hb.2.le (by omega) (free i) (trim i))).le
  have lo := le_limsup_of_frequently_le nn.frequently (isBoundedUnder_of_eventually_le ev)
  have up := limsup_le_of_le (IsCoboundedUnder.of_frequently_ge nn.frequently) ev
  change dist (limsup u atTop) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lo]; exact up.trans_lt (half_lt_self hε)

end
end E713.Capture
