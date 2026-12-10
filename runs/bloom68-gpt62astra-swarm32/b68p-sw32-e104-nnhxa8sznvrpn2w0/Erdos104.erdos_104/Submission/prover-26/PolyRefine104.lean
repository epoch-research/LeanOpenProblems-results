import Submission.ArcGraph104
import Submission.SheetCells104
import Submission.BezoutPlane104
import Submission.ArcBins104

/-!
# Refining the occupied cells of a real plane polynomial wall

The wall tests below depend only on the input polynomial. For each irreducible
factor (with multiplicity) they include the factor and one nonzero partial.
Thus a full ternary sign component either misses the wall or has a globally
injective coordinate, including components in the singular locus.

`refineWall P Z hp hk hpart` constructs a `Refinement` with finite occupied
addresses, at most `k` samples per address, and at most `P.card / k` actual
threshold points. `ArcBins.exists_arc_bins` puts cuts in gaps of the sorted
sample coordinates, avoiding all the forbidden coordinates. No existence
theorem for the input partition and no sheet-visit estimate is assumed here.
-/

noncomputable section

namespace Erdos104.PolyRefine

open Set MvPolynomial SheetCells
open scoped Classical

abbrev Point := ArcGraph104.Point
abbrev Poly := ArcGraph104.Poly

/-- The real zero set of a nonzero polynomial is the union of the zero sets of
an indexed family of irreducibles with exactly the original total degree sum.
The family is empty for a unit and may contain repetitions. -/
theorem exists_factor_tests (p : Poly) (hp : p ≠ 0) :
    ∃ m, ∃ f : Fin m → Poly, (∀ i, Irreducible (f i)) ∧
      (∑ i, (f i).totalDegree) = p.totalDegree ∧
      ∀ x : Point, eval x p = 0 ↔ ∃ i, eval x (f i) = 0 := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit u hu =>
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩
    · simp [((isUnit_iff_totalDegree_of_isReduced).mp hu).2]
    · intro x
      simp [(hu.map (eval x)).ne_zero]
  | mul a i ha hi ih =>
    obtain ⟨m, f, hf, hd, hz⟩ := ih ha
    refine ⟨m + 1, Fin.cons i f, Fin.cases hi hf, ?_, ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hd,
        totalDegree_mul_of_isDomain hi.ne_zero ha]
    · intro x
      simp only [map_mul, mul_eq_zero, hz, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]

/-- A real irreducible admits a nonzero, relatively prime partial. -/
theorem exists_coprime_partial {f : Poly} (hf : Irreducible f) :
    ∃ j : Fin 2, pderiv j f ≠ 0 ∧ IsRelPrime f (pderiv j f) := by
  have hd : f.totalDegree ≠ 0 := by
    intro hd
    have he := totalDegree_eq_zero_iff_eq_C.mp hd
    have hn : f.coeff 0 ≠ 0 := fun hz => hf.ne_zero (by simpa [hz] using he)
    apply hf.not_isUnit
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hn).map C
  have hex : ∃ j : Fin 2, pderiv j f ≠ 0 := by
    by_contra! h
    apply hd
    apply totalDegree_eq_zero_iff_eq_C.mpr
    ext m
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hmj := Finsupp.mem_support_iff.mp hj
    have he := coeff_pderiv (i := j) f (m - Finsupp.single j 1)
    rw [h j, coeff_zero, Finsupp.sub_add_single_one_cancel hmj] at he
    rw [coeff_C, if_neg (Ne.symm hm)]
    exact (mul_eq_zero.mp he.symm).resolve_right (by positivity)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, hf.isRelPrime_iff_not_dvd.mpr (fun h => ?_)⟩
  have hle := totalDegree_le_of_dvd_of_isDomain h hj
  have hlt := SignMax104.totalDegree_pderiv_le f j
  omega

/-- Every test has constant vanishing status on the entire coarse cell. -/
theorem cell_zero_iff {I : Type*} (H : I → Poly) {x y : Point} (hy : y ∈ cell H x) (i : I) :
    eval y (H i) = 0 ↔ eval x (H i) = 0 := by
  have h : y ∈ SignCount.signCell H x := connectedComponentIn_subset _ _ hy
  rw [← sign_eq_zero_iff (a := eval y (H i)), h i, sign_eq_zero_iff]

/-- Geometry independent of the samples and the cap. Every cell either entirely
misses `p = 0` or admits a coordinate injective on *all* its points. -/
theorem exists_wall_tests (p : Poly) (hp : p ≠ 0) :
    ∃ n, ∃ H : Fin n → Poly, (∑ i, (H i).totalDegree) ≤ 2 * p.totalDegree ∧
      ∀ a : Point, (∀ x ∈ cell H a, eval x p ≠ 0) ∨
        ∃ j : Fin 2, InjOn (fun x : Point => x j) (cell H a) := by
  obtain ⟨m, f, hf, hd, hz⟩ := exists_factor_tests p hp
  choose j hj hrel using fun i => exists_coprime_partial (hf i)
  let D (i : Fin m) := pderiv (j i) (f i)
  let H := Fin.append f D
  refine ⟨m + m, H, ?_, fun a => ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [H, Fin.append_left, Fin.append_right]
    have hD : (∑ i, (D i).totalDegree) ≤ ∑ i, (f i).totalDegree :=
      Finset.sum_le_sum fun i _ => (SignMax104.totalDegree_pderiv_le (f i) (j i)).trans (Nat.sub_le ..)
    omega
  · have hfzero {x : Point} (hx : x ∈ cell H a) (i : Fin m) :
        eval x (f i) = 0 ↔ eval a (f i) = 0 := by
      simpa only [H, Fin.append_left] using cell_zero_iff H hx (i.castAdd m)
    have hDzero {x : Point} (hx : x ∈ cell H a) (i : Fin m) :
        eval x (D i) = 0 ↔ eval a (D i) = 0 := by
      simpa only [H, Fin.append_right] using cell_zero_iff H hx (Fin.natAdd m i)
    by_cases ha : eval a p = 0
    · right
      obtain ⟨i, hi⟩ := (hz a).mp ha
      have hF (x : Point) (hx : x ∈ cell H a) := (hfzero hx i).mpr hi
      refine ⟨(j i).rev, ?_⟩
      by_cases hda : eval a (D i) = 0
      · have hfin : (cell H a).Finite :=
          (BezoutPlane.finite_commonZeros (hf i).ne_zero (hj i) (hrel i)).subset fun x hx =>
            ⟨hF x hx, (hDzero hx i).mpr hda⟩
        exact ((preconnected_cell H a).isDiscrete_iff_subsingleton.mp hfin.isDiscrete).injOn _
      · exact ArcGraph104.injOn_rev_of_eval_zero_pderiv_ne (f i) (j i) hF
          (fun _ hx he => hda ((hDzero hx i).mp he)) (preconnected_cell H a)
    · left
      intro x hx he
      obtain ⟨i, hi⟩ := (hz x).mp he
      exact ha ((hz a).mpr ⟨i, (hfzero hx i).mp hi⟩)

/-- The sample belonging to the coarse label `C` (empty for a spurious label). -/
def cellData {I : Type*} (H : I → Poly) (P : Finset Point) (C : Set Point) : Finset Point :=
  P.filter (fun x => cell H x = C)

theorem cellData_subset {I : Type*} (H : I → Poly) (P : Finset Point) (C : Set Point) :
    (cellData H P C : Set Point) ⊆ C := by
  intro x hx
  exact (Finset.mem_filter.mp hx).2 ▸ mem_cell H x

theorem cellData_eq_filter {I : Type*} (H : I → Poly) (P : Finset Point) (a : Point) :
    cellData H P (cell H a) = P.filter (· ∈ cell H a) := by
  apply Finset.filter_congr
  intro x _
  exact ⟨fun he => he ▸ mem_cell H x, cell_eq_of_mem⟩

/-- The capacity assumption on the input wall, with no construction of that wall required. -/
abbrev PartitionCap (P : Finset Point) (p : Poly) (k : ℕ) : Prop :=
  ∀ X : Set Point, IsPreconnected X → (∀ x ∈ X, eval x p ≠ 0) →
    (P.filter (· ∈ X)).card ≤ k

/-- The only coarse labels that can be overloaded are globally graphs in one coordinate. -/
theorem exists_tests_of_capacity (P : Finset Point) {p : Poly} (hp : p ≠ 0) {k : ℕ}
    (hpart : PartitionCap P p k) :
    ∃ n, ∃ H : Fin n → Poly, (∑ i, (H i).totalDegree) ≤ 2 * p.totalDegree ∧
      ∀ C : Set Point, k < (cellData H P C).card → ∃ j : Fin 2, InjOn (fun x : Point => x j) C := by
  obtain ⟨n, H, hd, hgeo⟩ := exists_wall_tests p hp
  refine ⟨n, H, hd, fun C hload => ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hload)
  obtain ⟨_, rfl⟩ := Finset.mem_filter.mp ha
  rcases hgeo a with hoff | hinj
  · rw [cellData_eq_filter] at hload
    exact (hload.not_ge (hpart _ (preconnected_cell H a) hoff)).elim
  · exact hinj

/-- Choose the finite rank cuts on one label. For small labels, including ones
not occupied by any sample at all, take no cuts; injectivity is not assumed there. -/
theorem exists_cell_cuts {I : Type*} (H : I → Poly) (P Z : Finset Point) {k : ℕ}
    (hk : 0 < k) (C : Set Point)
    (hgraph : k < (cellData H P C).card → ∃ j : Fin 2, InjOn (fun x : Point => x j) C) :
    ∃ j : Fin 2, ∃ S : Finset ℝ,
      ((cellData H P C).card ≤ k → S = ∅) ∧
      (S.Nonempty → InjOn (fun x : Point => x j) C) ∧
      ArcBins.IsBinning (cellData H P C) (fun x => x j) ((P ∪ Z).image (fun x => x j)) k S := by
  by_cases hsmall : (cellData H P C).card ≤ k
  · refine ⟨0, ∅, fun _ => rfl, fun hn => (Finset.not_nonempty_empty hn).elim,
      ⟨by simp, by simp, by simp, fun r => (Finset.card_filter_le ..).trans hsmall⟩⟩
  · obtain ⟨j, hinj⟩ := hgraph (lt_of_not_ge hsmall)
    obtain ⟨S, hS⟩ := ArcBins.exists_arc_bins _ (fun x : Point => x j)
      (hinj.mono (cellData_subset H P C)) ((P ∪ Z).image (fun x => x j)) hk
    exact ⟨j, S, fun h => (hsmall h).elim, fun _ => hinj, hS⟩

/-- A wall refinement on the actual data. The fields in `binning` include the
per-cell budget, rank-fiber cap and true sample gaps. `axis` and `cuts` are
total functions on labels, so no representative or occupancy proofs are
needed when using them. -/
structure Refinement (P Z : Finset Point) (p : Poly) (k : ℕ) where
  n : ℕ
  H : Fin n → Poly
  degree_le : (∑ i, (H i).totalDegree) ≤ 2 * p.totalDegree
  cap_pos : 0 < k
  axis : Set Point → Fin 2
  cuts : Set Point → Finset ℝ
  empty_of_small : ∀ C, (cellData H P C).card ≤ k → cuts C = ∅
  injOn_of_nonempty : ∀ C, (cuts C).Nonempty → InjOn (fun x : Point => x (axis C)) C
  binning : ∀ C, ArcBins.IsBinning (cellData H P C) (fun x => x (axis C))
    ((P ∪ Z).image (fun x => x (axis C))) k (cuts C)

/-- Existence of the complete refinement, conditional only on the supplied wall. -/
theorem exists_refinement (P Z : Finset Point) {p : Poly} (hp : p ≠ 0) {k : ℕ}
    (hk : 0 < k) (hpart : PartitionCap P p k) : Nonempty (Refinement P Z p k) := by
  obtain ⟨n, H, hd, hgraph⟩ := exists_tests_of_capacity P hp hpart
  choose axis cuts hempty hinj hbins using fun C => exists_cell_cuts H P Z hk C (hgraph C)
  exact ⟨⟨n, H, hd, hk, axis, cuts, hempty, hinj, hbins⟩⟩

/-- Construct a reusable package from a supplied polynomial partition. -/
def refineWall (P Z : Finset Point) {p : Poly} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k)
    (hpart : PartitionCap P p k) : Refinement P Z p k :=
  Classical.choice (exists_refinement P Z hp hk hpart)

namespace Refinement

variable {P Z : Finset Point} {p : Poly} {k : ℕ} (R : Refinement P Z p k)

/-- Spurious labels and unoccupied genuine components both carry no cuts. -/
theorem inactive (C : Set Point) (hC : C ∉ P.image (cell R.H)) : R.cuts C = ∅ := by
  apply R.empty_of_small
  have he : cellData R.H P C = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx he =>
    hC (he ▸ Finset.mem_image_of_mem (cell R.H) hx)
  simp [he]

/-- Even the coordinates of forbidden points *outside* `C` are avoided. -/
theorem avoids (C : Set Point) {z : Point} (hz : z ∈ P ∪ Z) : z (R.axis C) ∉ R.cuts C :=
  fun he => Finset.disjoint_left.mp (R.binning C).avoid he
    (Finset.mem_image_of_mem (fun x : Point => x (R.axis C)) hz)

/-- Thresholds are charged once to the disjoint sample fibers of the coarse labels. -/
theorem total_cuts_le : (∑ C ∈ P.image (cell R.H), (R.cuts C).card) ≤ P.card / k := by
  apply (Nat.le_div_iff_mul_le R.cap_pos).mpr
  rw [Nat.mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun C _ => (R.binning C).budget).trans_eq
    (Finset.card_eq_sum_card_image (cell R.H) P).symm

/-- Literal capacity of every coarse-label / strict-rank pair, including
all unoccupied labels and ranks. -/
theorem fiber_le (C : Set Point) (r : ℕ) :
    (P.filter fun a => cell R.H a = C ∧ ((R.cuts C).filter (· < a (R.axis C))).card = r).card ≤ k := by
  rw [← Finset.filter_filter]
  exact (R.binning C).fiber_le r

/-- The actual endpoint address: a canonical coarse component and a strict cut rank. -/
def address (a : Point) : Set Point × ℕ :=
  let C := cell R.H a
  (C, ArcBins.rank (R.cuts C) (a (R.axis C)))

theorem address_eq_iff (a : Point) (C : Set Point) (r : ℕ) :
    R.address a = (C, r) ↔ cell R.H a = C ∧ ((R.cuts C).filter (· < a (R.axis C))).card = r := by
  constructor
  · intro h
    have he : cell R.H a = C := congrArg Prod.fst h
    subst C
    exact ⟨rfl, congrArg Prod.snd h⟩
  · rintro ⟨rfl, h⟩
    exact Prod.ext rfl h

/-- The finite set of addresses actually occupied by samples. -/
def addresses : Finset (Set Point × ℕ) := P.image R.address

/-- Label a sample by an element of the finite type of occupied addresses. -/
def dataAddress (a : P) : R.addresses :=
  ⟨R.address a.val, Finset.mem_image_of_mem R.address a.property⟩

/-- The actual finite endpoint sample at an address. -/
def endpointCell (u : Set Point × ℕ) : Finset Point := P.filter (R.address · = u)

theorem card_endpointCell_le (u : Set Point × ℕ) : (R.endpointCell u).card ≤ k := by
  rcases u with ⟨C, r⟩
  unfold endpointCell
  rw [Finset.filter_congr (fun a _ => R.address_eq_iff a C r)]
  exact R.fiber_le C r

/-- Number of occupied endpoint addresses: one base label per occupied coarse
component, plus at most one more label per threshold. -/
theorem card_addresses_le : R.addresses.card ≤ (P.image (cell R.H)).card + P.card / k := by
  let I := P.image (cell R.H)
  let keys (C : Set Point) := (Finset.range ((R.cuts C).card + 1)).image (fun r => (C, r))
  have hcover : R.addresses ⊆ I.biUnion keys := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_biUnion.mpr ⟨cell R.H a, Finset.mem_image_of_mem _ ha, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (ArcBins.rank_le _ _)))
  calc
    _ ≤ (I.biUnion keys).card := Finset.card_le_card hcover
    _ ≤ ∑ C ∈ I, (keys C).card := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ I, ((R.cuts C).card + 1) := Finset.sum_le_sum fun C _ =>
      Finset.card_image_le.trans_eq (Finset.card_range _)
    _ = I.card + ∑ C ∈ I, (R.cuts C).card := by simp [Finset.sum_add_distrib, Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_left R.total_cuts_le _

/-- An endpoint-address bound in terms of the input parameters alone. -/
theorem card_addresses_le_degree : R.addresses.card ≤ (4 + 8 * p.totalDegree)^2 + P.card / k := by
  apply R.card_addresses_le.trans
  apply Nat.add_le_add_right
  apply (SignCount.sign_labels_bound R.H P id (cell R.H)
    (fun _ _ _ _ h => (cell_eq_of_mem h).symm)).trans
  exact Nat.pow_le_pow_left (by have := R.degree_le; omega) 2

/-- Cuts are active precisely on overloaded components. -/
theorem nonempty_iff_overloaded (C : Set Point) :
    (R.cuts C).Nonempty ↔ k < (cellData R.H P C).card := by
  constructor
  · exact fun h => lt_of_not_ge fun hs => h.ne_empty (R.empty_of_small C hs)
  · intro h
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hz := (R.binning C).fiber_le 0
    simp only [he, ArcBins.rank, Finset.filter_empty, Finset.card_empty, Finset.filter_true] at hz
    exact h.not_ge hz

/-- Any cut on any label has an occupied component as owner. -/
theorem occupied_of_cut (C : Set Point) {t : ℝ} (ht : t ∈ R.cuts C) : C ∈ P.image (cell R.H) := by
  by_contra hC
  rw [R.inactive C hC] at ht
  exact Finset.notMem_empty _ ht

/-- A threshold has exactly one actual location on its component: it is in a
gap between sample heights, the component is preconnected, and its axis is injective. -/
theorem existsUnique_cutPoint (C : Set Point) {t : ℝ} (ht : t ∈ R.cuts C) :
    ∃! x : Point, cell R.H x = C ∧ x (R.axis C) = t := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (R.occupied_of_cut C ht)
  obtain ⟨x, hx, hxt⟩ := (R.binning _).cuts_attained (cellData_subset R.H P (cell R.H a))
    (preconnected_cell R.H a) (continuous_apply _).continuousOn ht
  refine ⟨x, ⟨cell_eq_of_mem hx, hxt⟩, fun y hy => R.injOn_of_nonempty _ ⟨t, ht⟩ ?_ hx
    (hy.2.trans hxt.symm)⟩
  exact hy.1 ▸ mem_cell R.H y

/-- All threshold keys. Equal real heights on different coarse labels are distinct keys. -/
def thresholds : Finset (Σ _ : Set Point, ℝ) := (P.image (cell R.H)).sigma R.cuts

/-- Geometric realization of a threshold key. -/
def realize (s : R.thresholds) : Point :=
  (R.existsUnique_cutPoint s.val.1 (Finset.mem_sigma.mp s.property).2).exists.choose

theorem realize_spec (s : R.thresholds) :
    cell R.H (R.realize s) = s.val.1 ∧ R.realize s (R.axis s.val.1) = s.val.2 :=
  (R.existsUnique_cutPoint s.val.1 (Finset.mem_sigma.mp s.property).2).exists.choose_spec

theorem realize_injective : Function.Injective R.realize := by
  intro a b h
  have hC := (R.realize_spec a).1.symm.trans ((congrArg (cell R.H) h).trans (R.realize_spec b).1)
  apply Subtype.ext
  apply Sigma.ext hC
  apply heq_of_eq
  rw [← (R.realize_spec a).2, ← (R.realize_spec b).2, h, hC]

/-- All geometric threshold points. None belongs to the sample or to `Z`. -/
def cutPoints : Finset Point := R.thresholds.attach.image R.realize

theorem mem_cutPoints_iff (a : Point) : a ∈ R.cutPoints ↔
    a (R.axis (cell R.H a)) ∈ R.cuts (cell R.H a) := by
  constructor
  · intro h
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
    rw [(R.realize_spec s).1, (R.realize_spec s).2]
    exact (Finset.mem_sigma.mp s.property).2
  · intro h
    let C := cell R.H a
    let s : R.thresholds := ⟨⟨C, a (R.axis C)⟩, Finset.mem_sigma.mpr ⟨R.occupied_of_cut C h, h⟩⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_attach _ s,
      (R.existsUnique_cutPoint C h).unique (R.realize_spec s) ⟨rfl, rfl⟩⟩

theorem card_cutPoints : R.cutPoints.card = ∑ C ∈ P.image (cell R.H), (R.cuts C).card := by
  rw [cutPoints, Finset.card_image_of_injective _ R.realize_injective, Finset.card_attach,
    thresholds, Finset.card_sigma]

theorem card_cutPoints_le : R.cutPoints.card ≤ P.card / k := R.card_cutPoints.le.trans R.total_cuts_le

theorem disjoint_cutPoints : Disjoint R.cutPoints (P ∪ Z) :=
  Finset.disjoint_left.mpr fun a ha hz => R.avoids _ hz ((R.mem_cutPoints_iff a).mp ha)

end Refinement

end Erdos104.PolyRefine
