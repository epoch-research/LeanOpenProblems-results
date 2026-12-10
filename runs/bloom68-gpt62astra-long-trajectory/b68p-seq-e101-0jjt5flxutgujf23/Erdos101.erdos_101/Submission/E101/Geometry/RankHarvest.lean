import Submission.E101.Geometry.RankHarvestPacking
import Submission.E101.Geometry.RankHarvestGreedy

/-!
# A separated crop of actual sites from one RankTree harvest

`separated_sites` keeps original occupied addresses in the half-open cells
of `Q`. `separated_sites_of_top` composes it with `RankTree.harvest_of_top`.
With `k = 2^(j+e)`, `L = Q.side` and `D = diam G Q > 0`, the crop has

* between `density ρ κ * (L/k)²` and `(L/k)²` sites, with `density ρ κ > 0`;
* physical spacing at least `κ * (k/L) * D` (e.g. take `κ = 1`);
* all positions in one closed sup ball of radius `D/2`.

The only loss relative to the comparable leaves is the local occupancy
bound `load ρ κ`. Neither this load nor the density depends on `L,k,D`.
`select_leaves` exposes the representatives of *every* candidate and the
subfamily kept by thinning. `Patch.loc` uses precisely the shifted address
needed for the flag bill, also for a source indexed by names rather than
addresses (`separated_rows`).
-/
namespace E101.RankHarvest
noncomputable section
open Finset RankTree
open RankLocal (Chart Speeds)
open scoped Classical

/-- RankTree count coefficient divided by the maximum local population. -/
def density (ρ : Rates) (κ : ℝ) := (ρ.γ/(4*ρ.B)) / load ρ κ

theorem density_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < density ρ κ := div_pos (div_pos (gamma_pos hc) (mul_pos (by norm_num) (bandMax_pos hc hf)))
      (load_pos hc hf hκ)

/-- The geometric crop on original names, with the root scale left intact.
`pos` may be `G.point`, the identity on actual physical sites, or (for
example) the position table of a `FourDiagram`. -/
structure Patch {ι : Type*} (n : ℕ) (G : Chart) (Q : Node) (ρ : Rates) (κ : ℝ)
    (pos : ι → ℝ × ℝ) (A : Finset ι) : Prop where
  diam_pos : 0 < diam G Q
  loc : ∀ i ∈ A, G.o + G.A.knotAddress G.B (pos i) ∈ Q.cells
  count : density ρ κ * ((Q.side : ℝ)/(2:ℝ)^n)^2 ≤ A.card
  count_le : (A.card : ℝ) ≤ ((Q.side : ℝ)/(2:ℝ)^n)^2
  separated : (A : Set ι).Pairwise fun i j => κ * scale n G Q ≤ dist (pos i) (pos j)
  disk : ∃ o, ∀ i ∈ A, pos i ∈ Metric.closedBall o (diam G Q/2)

namespace Patch
variable {ι : Type*} {n G Q ρ κ} {pos : ι → ℝ × ℝ} {A : Finset ι}

theorem diam_le (P : Patch n G Q ρ κ pos A) : Metric.diam (pos '' (A : Set ι)) ≤ diam G Q := by
  obtain ⟨o, ho⟩ := P.disk
  have sub : pos '' (A : Set ι) ⊆ Metric.closedBall o (diam G Q/2) :=
    Set.image_subset_iff.mpr fun i hi => ho i hi
  exact (Metric.diam_le_of_subset_closedBall (half_pos P.diam_pos).le sub).trans_eq (by ring)

/-- The cardinality estimate also counts *distinct physical points*. -/
theorem card_points (P : Patch n G Q ρ κ pos A) (hκ : 0 < κ) : (A.image pos).card = A.card := by
  apply card_image_of_injOn
  intro i hi j hj he
  by_contra ne
  have hs : κ * scale n G Q ≤ dist (pos i) (pos j) := P.separated hi hj ne
  rw [he, dist_self] at hs
  exact (not_le_of_gt (mul_pos hκ (scale_pos n P.diam_pos))) hs

/-- A single translation and positive dilation for the whole crop. The
normalized ball has diameter one and the separation is `κ * k/L`. -/
theorem rescale (P : Patch n G Q ρ κ pos A) : ∃ o : ℝ × ℝ,
    let u := fun i => (diam G Q)⁻¹ • (pos i - o)
    (∀ i ∈ A, u i ∈ Metric.closedBall 0 (1/2)) ∧
      (A : Set ι).Pairwise (fun i j => κ * step n Q ≤ dist (u i) (u j)) := by
  obtain ⟨o, ho⟩ := P.disk
  refine ⟨o, ?_⟩
  dsimp only
  have norm_inv := Real.norm_of_nonneg (inv_nonneg.mpr P.diam_pos.le)
  constructor
  · intro i hi
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, inv_mul_le_iff₀ P.diam_pos, ← dist_eq_norm]
    simpa only [div_eq_mul_inv, one_mul] using Metric.mem_closedBall.mp (ho i hi)
  · intro i hi j hj ne
    rw [dist_smul₀, norm_inv, sub_eq_add_neg, sub_eq_add_neg, dist_add_right, le_inv_mul_iff₀ P.diam_pos]
    simpa only [scale, mul_left_comm, mul_assoc, mul_comm] using P.separated hi hj ne

/-- Read an address crop back in a source name table. No injectivity of the
rank chart away from designated sites is needed. The address image is
*exactly* `A`, so names (and any witnesses attached to them) are not replaced. -/
theorem on_names {A : Finset Addr} (P : Patch n G Q ρ κ G.point A) (rows : Finset ι)
    (pos : ι → ℝ × ℝ) (addr : ι → Addr) (inj : Set.InjOn pos rows)
    (read : ∀ i ∈ rows, G.point (addr i) = pos i) (src : A ⊆ rows.image addr) :
    ∃ T ⊆ rows, T.image addr = A ∧ Patch n G Q ρ κ pos T := by
  let T := rows.filter fun i => addr i ∈ A
  have sub : T ⊆ rows := filter_subset ..
  have maps {i} (hi : i ∈ T) : addr i ∈ A := (mem_filter.mp hi).2
  have one : Set.InjOn addr T := fun i hi j hj he => inj (sub hi) (sub hj)
    ((read i (sub hi)).symm.trans ((congrArg G.point he).trans (read j (sub hj))))
  have onto : T.image addr = A := by
    apply Subset.antisymm (image_subset_iff.mpr fun _ hi => maps hi)
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (src ha)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi, ha⟩)
  have card : T.card = A.card := (card_image_of_injOn one).symm.trans (congrArg Finset.card onto)
  refine ⟨T, sub, onto, P.diam_pos, ?_, by rw [card]; exact P.count, by rw [card]; exact P.count_le, ?_, ?_⟩
  · intro i hi; rw [← read i (sub hi)]; exact P.loc _ (maps hi)
  · intro i hi j hj ne; rw [← read i (sub hi), ← read j (sub hj)]
    exact P.separated (maps hi) (maps hj) (fun he => ne (one hi hj he))
  · obtain ⟨o, ho⟩ := P.disk
    exact ⟨o, fun i hi => read i (sub hi) ▸ ho _ (maps hi)⟩

end Patch

variable {e j : ℕ} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ} {d U ε : ℝ}
  {ρ : Rates} {Q : Node} {F : Finset Node} {κ : ℝ}
local notation "K" => candidates (j+e) G Q F ρ

/-- Keep one representative per leaf of `T`, with `#K ≤ #T * load`.
`cert` is a per-input-bit site certificate, not a spacing/packing premise. -/
theorem select_leaves (h : Harvest e j G sites w d U ε ρ Q F) (hc : 0 < ρ.c) (hf : 0 < ρ.f)
    (cert : ∀ a ∈ sites, G.Site a) (hκ : 0 < κ) :
    ∃ p, Represents sites K p ∧ ∃ T ⊆ K, ((K).card : ℝ) ≤ T.card * load ρ κ ∧
      Patch (j+e) G Q ρ κ G.point (T.image p) := by
  obtain ⟨p, hp⟩ := representatives h
  obtain ⟨T, sub, sep, pay⟩ := greedy_thin (fun S => G.point (p S))
    (mul_nonneg hκ.le (scale_pos (j+e) h.root.diam_pos).le) K (fun o => occupancy h hc hf hp o hκ.le)
  have cell {S : Node} (hs : S ∈ T) : p S ∈ Q.cells :=
    h.tree.partition.subset (mem_candidates.mp (sub hs)).1 (hp.cell (sub hs))
  have card : (T.image p).card = T.card := card_image_of_injOn ((rep_injOn h hp).mono sub)
  refine ⟨p, hp, T, sub, pay, h.root.diam_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    rw [(G.site_spec (cert _ (hp S (sub hs)).1)).2]; exact cell hs
  · rw [card]
    unfold density
    rw [div_mul_eq_mul_div, div_le_iff₀ (load_pos hc hf hκ.le)]
    exact h.count.trans pay
  · rw [card]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (card_candidates_le h)
  · intro a ha b hb ne
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    obtain ⟨S', hs', rfl⟩ := mem_image.mp hb
    exact (sep hs hs' (fun he => ne (congrArg p he))).le
  · obtain ⟨o, ho⟩ := regions_in_disk h
    refine ⟨o, fun a ha => ?_⟩
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    exact ho S (sub hs) (point_mem_region (hp.cell (sub hs)))

/-- Integrated address interface. All locations, the lower count, the
separation and the enclosing disk concern the *same subset of the input*. -/
theorem separated_sites (h : Harvest e j G sites w d U ε ρ Q F) (hc : 0 < ρ.c) (hf : 0 < ρ.f)
    (cert : ∀ a ∈ sites, G.Site a) (hκ : 0 < κ) :
    ∃ A ⊆ sites, A ⊆ Q.cells ∧ Patch (j+e) G Q ρ κ G.point A := by
  obtain ⟨p, hp, T, sub, _, P⟩ := select_leaves h hc hf cert hκ
  exact ⟨_, image_subset_iff.mpr (fun S hs => (hp S (sub hs)).1), image_subset_iff.mpr
    (fun _ hs => h.tree.partition.subset (mem_candidates.mp (sub hs)).1 (hp.cell (sub hs))), P⟩

/-- Directly from the Jensen part and the same inputs as `harvest_of_top`.
The only new parameter is the desired positive separation multiplier. -/
theorem separated_sites_of_top {N j l m : ℕ} {H : Finset Addr} {V s : ℝ}
    (height : l+2 ≤ N) (room : j+(m+2) ≤ l)
    (part : H ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts)
    (bad : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) H (RankLocal.siteBit sites) w d U).card ≤ ε*H.card)
    (res : Resolution m d U) (speed : Speeds G V s) (tol : (rates m V s).Admits (m+2) ε)
    (cert : ∀ a ∈ sites, G.Site a) (dom : ∀ z ∈ H, (RankBill.bill G.count z : ℝ) ≤ w z) (hκ : 0 < κ) :
    ∃ a, (top l a).cells = H ∧ ∃ A ⊆ sites, A ⊆ (Node.quarter l a).cells ∧
      Patch (j+(m+2)) G (Node.quarter l a) (rates m V s) κ G.point A := by
  obtain ⟨a, he, F, h⟩ := harvest_of_top height room part bad res speed tol cert dom
  obtain ⟨hc, hf⟩ := rates_pos speed m
  exact ⟨a, he, separated_sites h hc hf cert hκ⟩

/-- Physical source interface, e.g. `pos = D.pos`, `inj = D.pos_inj.injOn`.
The bitset here is RankBill's padded image of the designated positions. Only
the original three hits and the position table are used to read the names. -/
theorem separated_rows {ι : Type*} (rows : Finset ι) (pos : ι → ℝ × ℝ) (inj : Set.InjOn pos rows)
    (hits : ∀ i ∈ rows, G.A.Hits (pos i) ∧ G.B.Hits (pos i) ∧ G.C.Hits (pos i))
    (h : Harvest e j G (G.A.paddedSites G.B G.o (rows.image pos)) w d U ε ρ Q F)
    (hc : 0 < ρ.c) (hf : 0 < ρ.f) (hκ : 0 < κ) :
    ∃ T ⊆ rows, Patch (j+e) G Q ρ κ pos T := by
  let addr (i : ι) := G.o + G.A.knotAddress G.B (pos i)
  have read (i) (hi : i ∈ rows) : G.point (addr i) = pos i :=
    G.point_address (hits i hi).1 (hits i hi).2.1
  have src : G.A.paddedSites G.B G.o (rows.image pos) = rows.image addr := by
    rw [WireBank.paddedSites, image_image]; rfl
  rw [src] at h
  have cert (a) (ha : a ∈ rows.image addr) : G.Site a := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨ha, hb, hc⟩ := hits i hi
    exact ⟨pos i, ha, hb, hc, rfl⟩
  obtain ⟨A, sub, _, P⟩ := separated_sites h hc hf cert hκ
  obtain ⟨T, ht, _, patch⟩ := P.on_names rows pos addr inj read sub
  exact ⟨T, ht, patch⟩

end
end E101.RankHarvest
