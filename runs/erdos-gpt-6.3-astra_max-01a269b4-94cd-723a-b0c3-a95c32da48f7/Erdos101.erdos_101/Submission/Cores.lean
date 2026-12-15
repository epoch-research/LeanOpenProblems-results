import Submission.Processes

/-!
# Finite cores with two separated cohorts

The aperture `2 + v²` gives a window whose ends are uniformly exposed. Use local
optimality against deletion of wires to show that few have low participation on a
suitable time interval. Removing these leaves a core: every remaining wire is in
linearly many induced events in each of two separated time intervals.
-/

/- Windows of lines and induced events used for the rigidity argument. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- Window with uniformly exposed ends. -/
def width (v : ℝ) := 2 + v^2
lemma width_lo (v : ℝ) : 2 ≤ width v := le_add_of_nonneg_right (sq_nonneg _)
lemma width_hi (s : Hue) : width s.v ≤ 3 := by
  unfold width; nlinarith [sq_le_sq' (abs_le.mp s.bound).1 (abs_le.mp s.bound).2]

def Wire.inside (l : Wire) (n : ℕ) := |l.b| ≤ (n:ℝ)*width l.v

namespace Scene
variable {g : ℝ} (x : Scene g)

open scoped Classical in
def zone (n : ℕ) : Finset Wire := (x.win (3*n)).filter fun l => l.inside n
lemma Fine.zone_mem {x : Scene g} (hx : x.Fine) {n : ℕ} {l : Wire} :
    l ∈ x.zone n ↔ l ∈ x.lines ∧ l.inside n := by
  classical
  rw [zone, mem_filter, hx.mem]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,h.2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n, width_hi l.hue])⟩,h.2⟩

open scoped Classical in
def edges (n : ℕ) (L : Finset Wire) :=
  (sq (12*n)).filter fun i => x.live i ∧ ∀ k, x.line i k ∈ L

def weak (n : ℕ) (h c : ℝ) (l : Wire) := ∃ t : ℝ, |t| ≤ 3*n ∧
  ∀ S : Finset Z, (∀ i ∈ S, x.live i ∧ x.line i l.k = l ∧ |(x.pos i).1 - t| ≤ h*n) →
    (S.card:ℝ) ≤ c*n

open scoped Classical in
def thinSet (n : ℕ) (h c : ℝ) := (x.zone n).filter (x.weak n h c)

def Crowded (n : ℕ) (c : ℝ) (L : Finset Wire) := ∀ l ∈ L, ∃ S T : Finset Z,
  c*n ≤ S.card ∧ c*n ≤ T.card ∧
  (∀ i ∈ S ∪ T, i ∈ x.edges n L ∧ x.line i l.k = l ∧ |(x.pos i).1| ≤ 4*n) ∧
  (∀ i ∈ S, ∀ j ∈ T, c*n ≤ |(x.pos i).1 - (x.pos j).1|)

open scoped Classical in
structure Core (c : ℝ) (L : ℕ → Finset Wire) : Prop where
  sub : ∀ n, L n ⊆ x.zone n
  loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (((x.zone n) \ L n).card:ℝ) ≤ ε*n
  many : ∀ᶠ n : ℕ in atTop, x.Crowded n c (L n)

open scoped Classical in
/-- Actual occurrences of a line in a lattice box. -/
def uses (s : Finset Z) (l : Wire) := s.filter fun i => x.live i ∧ x.line i l.k = l

def LocalLemma := ∀ {g r : ℝ}, Price g r → ∀ {μ : Law g}, Best μ r →
  ∀ {x : Scene g}, Typical μ x → ∀ (C : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (C*n), ∃ k : ℕ, ∀ y : Scene g,
    (act g).avg n event y - r * (act g).avg n (bill k) y ≤
    (act g).avg n event ((act g).shift i x) - r * (act g).avg n fee ((act g).shift i x) + ε

def DeleteLemma := ∀ {g r : ℝ}, Price g r → ∀ {μ : Law g}, Best μ r →
  ∀ {x : Scene g}, Typical μ x → ∀ (C : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ i ∈ sq (C*n), ∀ D : Finset Wire, (D:Set Wire) ⊆ x.lines →
    r * (∑ l ∈ D, ∑ j ∈ sqAt i n, tent (l.off (up j))) ≤
    (∑ l ∈ D, ((x.uses (sqAt i n) l).card : ℝ)) + ε*(n:ℝ)^2

def ThinLemma := ∀ {g r : ℝ}, Price g r → ∀ h : ℝ, 0 < h → ∃ c : ℝ, 0 < c ∧
  ∀ {μ : Law g}, Best μ r → ∀ {x : Scene g}, Typical μ x → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ((x.thinSet n h c).card:ℝ) ≤ ε*n

def CoreLemma := ∀ {g r : ℝ}, 0 < g → Price g r → ∃ c : ℝ, 0 < c ∧
  ∀ {μ : Law g}, Best μ r → ∀ {x : Scene g}, Typical μ x → ∃ L, x.Core c L

end Scene
end
end Four

/- Bounds on the events incident to a finite family of wires. -/
namespace Four.Scene
noncomputable section
open Finset

variable {g : ℝ} (x : Scene g)

lemma line_bound {n : ℕ} {i : Z} (hi : i ∈ sq n) (k : Slot) :
    |(x.line i k).b| ≤ 2 * ((n : ℝ) + 1) := by
  have hp : ‖x.pos i‖ ≤ (n : ℝ) + 1 := by
    have h := norm_add_le (x.pos i - up i) (up i)
    rw [sub_add_cancel, up_norm, add_comm] at h
    exact h.trans (add_le_add (mem_sq.mp hi) (x.bound i))
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hp
  change |(x.pos i).2 - (x.pos i).1 * (x.line i k).v| ≤ _
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add hp.2 ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (x.line i k).hue.bound).trans hp.1

private lemma sub_pos_of_line_eq {i j : Z} {k : Slot} (h : x.line i k = x.line j k) :
    (x.pos i).2 - (x.pos j).2 = ((x.pos i).1 - (x.pos j).1) * (x.line i k).v := by
  have hi := x.hits i k
  have hj := x.hits j k
  rw [← h] at hj
  unfold Hits at hi hj
  rw [hi, hj, add_sub_add_left_eq_sub, sub_mul]

/-- Along one wire, the time difference realizes the entire sup distance. -/
private lemma time_sep {i j : Z} (hi : x.live i) (hj : x.live j) (hne : i ≠ j)
    {k : Slot} (h : x.line i k = x.line j k) : 3 ≤ |(x.pos i).1 - (x.pos j).1| := by
  refine (x.good.sep i hi j hj hne).trans ?_
  change ‖x.pos i - x.pos j‖ ≤ _
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le le_rfl ?_
  rw [x.sub_pos_of_line_eq h, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (x.line i k).hue.bound

/-- A wire can be used at most once in each integer time column. -/
lemma uses_card (n : ℕ) (l : Wire) : (x.uses (sq n) l).card ≤ 2*n+1 := by
  classical
  have hcard : (Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  rw [← hcard]
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro i hi
    have his : i ∈ sq n := (mem_filter.mp hi).1
    simp only [sq, mem_Icc, Prod.le_def] at his
    exact mem_Icc.mpr ⟨his.1.1, his.2.1⟩
  · intro i hi j hj hij
    obtain ⟨_, hi, hli⟩ := mem_filter.mp hi
    obtain ⟨_, hj, hlj⟩ := mem_filter.mp hj
    by_contra hne
    have hs := x.time_sep hi hj hne (hli.trans hlj.symm)
    have ht (z : Z) : |(x.pos z).1 - (z.1 : ℝ)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (norm_fst_le (x.pos z - up z)).trans (x.bound z)
    have hclose : |(x.pos i).1 - (x.pos j).1| ≤ 1 + 1 := by
      refine (abs_sub_le _ (i.1 : ℝ) _).trans (add_le_add (ht i) ?_)
      rw [hij, abs_sub_comm]
      exact ht j
    have := hs.trans hclose
    norm_num at this

open scoped Classical in
lemma touches_card (n : ℕ) (D : Finset Wire) :
    ((sq n).filter (fun i => x.live i ∧ ∃ k, x.line i k ∈ D)).card ≤ (2*n+1)*D.card := by
  rw [Nat.mul_comm _ D.card]
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul D (x.uses (sq n)) _
    fun l _ => x.uses_card n l)
  intro i hi
  obtain ⟨his, hi, k, hk⟩ := mem_filter.mp hi
  exact mem_biUnion.mpr ⟨x.line i k, hk, mem_filter.mpr ⟨his, hi, rfl⟩⟩

/-- With a positive velocity gap, two distinct incident slots identify the event. -/
lemma event_inj (hg : 0 < g) {i j : Z} (hi : x.live i) (hj : x.live j)
    {k m : Slot} (hkm : k ≠ m) (hk : x.line i k = x.line j k)
    (hm : x.line i m = x.line j m) : i = j := by
  have hv : StrictMono (fun a : Slot => (x.line i a).v) := by
    intro a b hab
    exact (lt_add_of_pos_right _ hg).trans_le (x.gap (x.line_mem hi a) (x.line_mem hi b) hab)
  by_contra hne
  have ht : (x.pos i).1 - (x.pos j).1 ≠ 0 :=
    abs_pos.mp ((by norm_num : (0 : ℝ) < 3).trans_le (x.time_sep hi hj hne hk))
  have heq := (x.sub_pos_of_line_eq hk).symm.trans (x.sub_pos_of_line_eq hm)
  exact hkm (hv.injective (mul_left_cancel₀ ht heq))

open scoped Classical in
/-- Each event in the enlarged square accounts for at most one square of centers. -/
theorem touches_neighbors (n K : ℕ) (D : Finset Wire) :
    ((sq n).filter (fun z => ∃ y ∈ sqAt z K, x.live y ∧ ∃ k, x.line y k ∈ D)).card ≤
      (sq K).card * ((2*(n+K)+1)*D.card) := by
  let T := (sq (n+K)).filter (fun y => x.live y ∧ ∃ k, x.line y k ∈ D)
  calc
    _ ≤ (T.biUnion (fun y => sqAt y K)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨hz, y, hy, h⟩ := mem_filter.mp hz
      have hdist := mem_sq.mp (mem_sqAt.mp hy)
      have hy' : y ∈ sq (n+K) := by
        rw [mem_sq, Nat.cast_add, add_comm]
        simpa only [sub_add_cancel] using norm_add_le_of_le hdist (mem_sq.mp hz)
      refine mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hy', h⟩, ?_⟩
      rwa [mem_sqAt, mem_sq, norm_sub_rev]
    _ ≤ T.card * (sq K).card :=
      card_biUnion_le_card_mul _ _ _ fun y _ => (sqAt_card y K).le
    _ ≤ _ := by
      rw [Nat.mul_comm T.card]
      exact Nat.mul_le_mul_left _ (x.touches_card (n+K) D)

end
end Four.Scene

/- Local optimality of the event count minus the cost of lines. -/
namespace Four.Scene
noncomputable section
open Filter Topology MeasureTheory

/-- No large box can have uniformly positive surplus, even when the bill
only counts lines visible at the scale of the box. -/
private lemma box_surplus {g r : ℝ} (hp : Price g r) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Scene g,
      (act g).avg n event y - r * (act g).avg n (bill n) y ≤ η := by
  by_contra! h
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop h
  choose y hy using hbad
  -- Index the initial scenes by radius, extending off the bad radii.
  obtain ⟨z, rfl⟩ := hs.injective.surjective_comp_right' y y
  let laws (n : ℕ) := diracProba (z n)
  let ν (n : ℕ) := (act g).boxLaw n (laws n)
  obtain ⟨ξ, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun j => ν (s j))
  have htop := (hs.comp hφ).tendsto_atTop
  have hi : ξ ∈ Invar g := (act g).boxLaw_limit_inv (l := Filter.map (s ∘ φ) atTop)
    htop laws (tendsto_map'_iff.mpr ht)
  -- Each fixed truncation is continuous and eventually dominated by the box bill.
  have hsp : Spend ξ ((density ξ - η) / r) := by
    intro k
    apply (le_div_iff₀' hp.pos).mpr
    refine le_of_tendsto_of_tendsto ((((cont_charge k).tendsto ξ).comp ht).const_mul r)
      (((cont_density.tendsto ξ).comp ht).sub_const η) ?_
    filter_upwards [htop.eventually (eventually_ge_atTop k)] with j hj
    change r * charge (ν (s (φ j))) k ≤ density (ν (s (φ j))) - η
    refine (mul_le_mul_of_nonneg_left (charge_mono _ hj) hp.pos.le).trans ?_
    simp only [Function.comp_apply, ν, laws, charge, density,
      Act.integral_boxLaw_dirac _ _ _ (cont_bill _), Act.integral_boxLaw_dirac _ _ _ cont_event]
    exact le_sub_comm.mpr (hy (φ j)).le
  have hb := hp.bound ξ hi _ hsp
  rw [mul_div_cancel₀ _ hp.pos.ne'] at hb
  linarith

/-- At every allowed translate of a typical optimal scene the surplus is
asymptotically zero, so the box radius itself suffices for the competing bill. -/
theorem localLemma : LocalLemma := by
  intro g r hp μ hm x hx C ε hε
  have he : (act g).Macro event (density μ) x := hx.2.1 ⟨event, cont_event⟩
  have hf : (act g).Macro fee (density μ / r) x := by
    rw [← hp.fee_eq hm]
    exact hx.2.2 (fun _ => 1) continuous_const
  have hδ : 0 < ε / 3 := by positivity
  filter_upwards [box_surplus hp hδ, he C _ hδ, hf C _ (div_pos hδ hp.pos)] with n hb hn hn'
  intro i hi
  refine ⟨n, fun y => (hb y).trans ?_⟩
  have hl := (abs_le.mp (hn i hi)).1
  have hu := (le_div_iff₀' hp.pos).mp (abs_le.mp (hn' i hi)).2
  rw [mul_sub, mul_div_cancel₀ _ hp.pos.ne'] at hu
  linarith only [hl, hu]

end
end Four.Scene

/- Comparing a scene to the competitor obtained by removing a finite set of wires. -/
namespace Four.Scene
noncomputable section
open Filter Finset

variable {g : ℝ}

open scoped Classical in
/-- Keep all events that use none of the wires in `D`. -/
private def deleteWires (x : Scene g) (D : Finset Wire) : Scene g :=
  x.keep fun i => decide (∀ k, x.line i k ∉ D)

private lemma deleteWires_live (x : Scene g) (D : Finset Wire) (i : Z) :
    (deleteWires x D).live i ↔ x.live i ∧ ∀ k, x.line i k ∉ D := by
  simp only [deleteWires, keep_live, decide_eq_true_eq]

/-- Each lost event is charged to at least one of its deleted wires. -/
private lemma event_delete (x : Scene g) (D : Finset Wire) (s : Finset Z) :
    (∑ j ∈ s, event ((act g).shift j x)) ≤
      (∑ j ∈ s, event ((act g).shift j (deleteWires x D))) +
      ∑ l ∈ D, ((x.uses s l).card : ℝ) := by
  classical
  have hsub : s.filter x.live ⊆ s.filter (deleteWires x D).live ∪ D.biUnion (x.uses s) := by
    intro j hj
    obtain ⟨hjs, hxj⟩ := mem_filter.mp hj
    by_cases h : ∀ k, x.line j k ∉ D
    · exact mem_union_left _ (mem_filter.mpr ⟨hjs, (deleteWires_live x D j).mpr ⟨hxj, h⟩⟩)
    · push Not at h
      obtain ⟨k, hk⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨x.line j k, hk, mem_filter.mpr ⟨hjs, hxj, rfl⟩⟩)
  have h := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  simp only [event, live_shift, zero_add, sum_boole]
  exact_mod_cast h

/-- The retained patch and the deleted wires are disjoint before translation.
Their combined bill after translation is bounded by the original full fee. -/
private lemma bill_delete {x : Scene g} (hx : x.Fine) {D : Finset Wire}
    (hD : (D : Set Wire) ⊆ x.lines) (j : Z) (k : ℕ) :
    bill k ((act g).shift j (deleteWires x D)) + (∑ l ∈ D, tent (l.off (up j))) ≤
      fee ((act g).shift j x) := by
  classical
  let A := (deleteWires x D).patch (sqAt j k)
  have ha (l : Wire) (hl : l ∈ A) : l ∈ x.lines ∧ l ∉ D := by
    obtain ⟨i, _, hi, m, he⟩ := (deleteWires x D).mem_patch.mp hl
    obtain ⟨hlive, hkeep⟩ := (deleteWires_live x D i).mp hi
    change x.line i m = l at he
    subst l
    exact ⟨x.line_mem hlive m, hkeep m⟩
  have hd : Disjoint A D := disjoint_left.mpr fun l hl => (ha l hl).2
  have hsub : (↑((A ∪ D).image (Wire.move j)) : Set Wire) ⊆ ((act g).shift j x).lines := by
    rw [lines_shift, coe_image, coe_union]
    exact Set.image_mono (Set.union_subset (fun l hl => (ha l hl).1) hD)
  obtain ⟨m, hm⟩ := (eventually_patch _ _ hsub).exists
  refine le_trans ?_ ((hx.shift j).bill_le m)
  calc
    _ = ∑ l ∈ (A ∪ D).image (Wire.move j), tent l.b := by
      rw [bill, patch_shift, sum_image (Wire.move_inj j).injOn,
        sum_image (Wire.move_inj j).injOn, sum_union hd]
      rfl
    _ ≤ bill m ((act g).shift j x) := sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => tent_nn _

private lemma avg_mul_sq_card (n : ℕ) (f : Scene g → ℝ) (i : Z) (x : Scene g) :
    (act g).avg n f ((act g).shift i x) * (sq n).card =
      ∑ j ∈ sqAt i n, f ((act g).shift j x) := by
  rw [Act.avg, div_mul_cancel₀ _ (Nat.cast_pos.mpr (sq_card_pos n)).ne', sqAt, sum_map]
  change _ = ∑ j ∈ sq n, f ((act g).shift (j+i) x)
  simp only [(act g).add]

theorem deleteLemma (hp : LocalLemma) : DeleteLemma := by
  intro g r hr μ hμ x hx C ε hε
  filter_upwards [hp hr hμ hx C (ε/9) (by positivity), eventually_ge_atTop 1] with n hn hn₁
  intro i hi D hD
  obtain ⟨k, hk⟩ := hn i hi
  have hcomp := mul_le_mul_of_nonneg_right (hk ((act g).shift i (deleteWires x D)))
    (Nat.cast_nonneg (α := ℝ) (sq n).card)
  simp only [sub_mul, add_mul, mul_assoc r, avg_mul_sq_card] at hcomp
  have hcost := sum_le_sum (s := sqAt i n) fun j _ => bill_delete hx.1 hD j k
  rw [sum_add_distrib, sum_comm] at hcost
  have herr : ε/9 * (sq n).card ≤ ε*(n:ℝ)^2 := by
    have hc : ((sq n).card : ℝ) ≤ 9*(n:ℝ)^2 := by
      rw [sq_card]
      push_cast
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
      nlinarith only [h1, sq_nonneg ((n:ℝ)-1)]
    calc
      _ ≤ ε/9 * (9*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  linarith only [hcomp, event_delete x D (sqAt i n),
    mul_le_mul_of_nonneg_left hcost hr.pos.le, herr]

end
end Four.Scene

/- # Few wires with a sparsely occupied time interval

Cover the possible witnesses by boxes on a coarse lattice. In each box the
wires under consideration have more tent weight (at price `r`) than uses,
so the deletion estimate bounds their number.
-/

namespace Four.Scene
noncomputable section
open Finset Filter

variable {g : ℝ}

private lemma grid_coordinate {m C : ℕ} (hm : 0 < m) {u : ℝ}
    (hu : |u| + m ≤ (C : ℝ) * m) :
    ∃ a : ℤ, |(a : ℝ)| ≤ C ∧ |u - m * (a : ℝ)| ≤ m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a := round (u / m)
  have ha : |u - m * (a : ℝ)| ≤ m := calc
    _ = |(m : ℝ) * (u / m - a)| := by rw [mul_sub, mul_div_cancel₀ _ hm'.ne']
    _ = (m : ℝ) * |u / m - a| := by rw [abs_mul, abs_of_pos hm']
    _ ≤ m := mul_le_of_le_one_right hm'.le ((abs_sub_round _).trans (by norm_num))
  refine ⟨a, le_of_mul_le_mul_right ?_ hm', ha⟩
  calc
    |(a : ℝ)| * m = |m * (a : ℝ)| := by rw [abs_mul, abs_of_pos hm', mul_comm]
    _ ≤ |u| + |u - m * (a : ℝ)| := by
      simpa only [sub_sub_cancel] using abs_sub u (u - m * (a : ℝ))
    _ ≤ (C : ℝ) * m := (add_le_add le_rfl ha).trans hu

/-- Round a point of the wire to the grid. The slope bound controls the
change in intercept when the time coordinate is rounded. -/
private lemma wire_grid {n m C : ℕ} (hm : 0 < m) (hC : 6 * (n : ℝ) + m ≤ (C : ℝ) * m)
    {l : Wire} (hb : |l.b| ≤ 3 * n) {t : ℝ} (ht : |t| ≤ 3 * n) :
    ∃ z ∈ sq C, |t - (up (m • z)).1| ≤ m ∧ |l.off (up (m • z))| ≤ 2 * m := by
  have hv : |t * l.v| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) l.hue.bound
  have hy : |l.b + t * l.v| ≤ 6 * n :=
    (abs_add_le ..).trans (by linarith only [hb, ht, hv])
  obtain ⟨a, ha, ha'⟩ := grid_coordinate hm (u := t)
    ((add_le_add (by linarith only [ht, abs_nonneg t]) le_rfl).trans hC)
  obtain ⟨b, hb', hb''⟩ := grid_coordinate hm ((add_le_add hy le_rfl).trans hC)
  have hu : up (m • ((a,b) : Z)) = ((m : ℝ) * a, (m : ℝ) * b) := by simp [up]
  refine ⟨(a,b), ?_, ?_, ?_⟩
  · rw [mem_sq, ← up_norm, Prod.norm_def, max_le_iff]
    exact ⟨ha, hb'⟩
  · rw [hu]; exact ha'
  · rw [hu]
    change |l.b + (m : ℝ) * a * l.v - m * (b : ℝ)| ≤ _
    rw [show l.b + (m : ℝ) * a * l.v - m * (b : ℝ) =
      (l.b + t * l.v - m * (b : ℝ)) - (t - m * (a : ℝ)) * l.v by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul, two_mul]
    exact add_le_add hb'' ((mul_le_of_le_one_right (abs_nonneg _) l.hue.bound).trans ha')

private lemma grid_mem {m C : ℕ} {z : Z} (hz : z ∈ sq C) : m • z ∈ sq (C * (4*m)) := by
  apply mem_sq.mpr
  calc
    _ ≤ (m : ℝ) * ‖z‖ := norm_nsmul_le
    _ ≤ (m : ℝ) * C := mul_le_mul_of_nonneg_left (mem_sq.mp hz) (by positivity)
    _ = ((C * m : ℕ) : ℝ) := by rw [Nat.cast_mul, mul_comm]
    _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_left C (by omega))

private lemma box_tent {i : Z} {l : Wire} {m : ℕ} (hl : |l.off (up i)| ≤ 2 * m) :
    2 * (m : ℝ) ≤ ∑ j ∈ sqAt i (4*m), tent (l.off (up j)) := by
  have hb : |(l.move i).b| + (m : ℝ) ≤ ((4*m : ℕ) : ℝ) := by
    change |l.off (up i)| + (m : ℝ) ≤ _
    push_cast
    linarith only [hl, Nat.cast_nonneg (α := ℝ) m]
  refine (le_add_of_nonneg_right zero_le_one).trans
    (((l.move i).tent_lower (by omega) hb).trans_eq ?_)
  rw [sqAt, sum_map]
  refine sum_congr rfl fun j _ => ?_
  change tent ((l.move i).move j).b = tent (l.move (j+i)).b
  rw [Wire.move_move]

private lemma box_time (x : Scene g) {m : ℕ} (hm : 0 < m) {i j : Z} {t : ℝ}
    (hj : j ∈ sqAt i (4*m)) (ht : |t - (up i).1| ≤ m) :
    |(x.pos j).1 - t| ≤ 6 * m := by
  have h₁ : |(x.pos j).1 - (up j).1| ≤ 1 := (norm_fst_le _).trans (x.bound j)
  have h₂ : |(up j).1 - (up i).1| ≤ ((4*m : ℕ) : ℝ) := by
    have h := mem_sq.mp (mem_sqAt.mp hj)
    rw [← up_norm, up_sub] at h
    exact (norm_fst_le _).trans h
  have h₃ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  push_cast at h₂
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp ht, h₃]

/-- The wires for which this box exhibits a deficit of at least `r*m`. -/
private def weakBox (x : Scene g) (n m : ℕ) (r : ℝ) (i : Z) : Finset Wire :=
  (x.zone n).filter fun l =>
    2 * (m : ℝ) ≤ (∑ j ∈ sqAt i (4*m), tent (l.off (up j))) ∧
    ((x.uses (sqAt i (4*m)) l).card : ℝ) ≤ r * m

open scoped Classical in
private lemma weakBox_cover {x : Scene g} (hx : x.Fine) {n m C : ℕ} {h c r : ℝ}
    (hm : 0 < m) (hC : 6 * (n : ℝ) + m ≤ (C : ℝ) * m)
    (hw : 6 * (m : ℝ) ≤ h * n) (hc : c * n ≤ r * m) :
    x.thinSet n h c ⊆ (sq C).biUnion fun z => x.weakBox n m r (m • z) := by
  intro l hl
  obtain ⟨hz, t, ht, hweak⟩ := mem_filter.mp hl
  have hb : |l.b| ≤ 3 * n := (hx.mem.mp (mem_filter.mp hz).1).2
  obtain ⟨z, hgrid, ht', hoff⟩ := wire_grid hm hC hb ht
  refine mem_biUnion.mpr ⟨z, hgrid, mem_filter.mpr ⟨hz, box_tent hoff, ?_⟩⟩
  refine (hweak _ ?_).trans hc
  intro j hj
  obtain ⟨hji, hlive, hline⟩ := mem_filter.mp hj
  exact ⟨hlive, hline, (box_time x hm hji ht').trans hw⟩

private lemma weakBox_card {x : Scene g} (hx : x.Fine) {r δ : ℝ} (hr : 0 < r)
    {n m : ℕ} (hm : 0 < m) {i : Z}
    (hd : ∀ D : Finset Wire, (D : Set Wire) ⊆ x.lines →
      r * (∑ l ∈ D, ∑ j ∈ sqAt i (4*m), tent (l.off (up j))) ≤
      (∑ l ∈ D, ((x.uses (sqAt i (4*m)) l).card : ℝ)) + δ*r/16 * ((4*m : ℕ) : ℝ)^2) :
    ((x.weakBox n m r i).card : ℝ) ≤ δ * m := by
  let D := x.weakBox n m r i
  have hsub : (D : Set Wire) ⊆ x.lines := by
    intro l hl
    exact (hx.zone_mem.mp (mem_filter.mp hl).1).1
  have htent : (D.card : ℝ) * (2 * m) ≤ ∑ l ∈ D, ∑ j ∈ sqAt i (4*m), tent (l.off (up j)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun l hl => (mem_filter.mp hl).2.1
  have huses : (∑ l ∈ D, ((x.uses (sqAt i (4*m)) l).card : ℝ)) ≤ (D.card : ℝ) * (r * m) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun l hl => (mem_filter.mp hl).2.2
  have h := (mul_le_mul_of_nonneg_left htent hr.le).trans
    ((hd D hsub).trans (add_le_add huses le_rfl))
  push_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < r * m by positivity)
  change (D.card : ℝ) * _ ≤ _
  linarith only [h]

/-- Uniform local deletion bounds rule out a positive density of weak wires. -/
theorem thinLemma (hd : DeleteLemma) : ThinLemma := by
  classical
  intro g r hp h hh
  obtain ⟨M, hM⟩ := exists_nat_gt (6 / h)
  have hMpos : 0 < M := Nat.cast_pos.mp (lt_trans (by positivity) hM)
  have hscale : 6 ≤ h * M := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hh).mp hM).le
  have hr := hp.pos
  let c := r / ((M : ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro μ hμ x hx ε hε
  let C := 10 * (M + 1)
  let δ := ε / (sq C).card
  have hcard : (0 : ℝ) < (sq C).card := Nat.cast_pos.mpr (sq_card_pos C)
  have hδ : 0 < δ := div_pos hε hcard
  have ht := Nat.tendsto_div_const_atTop hMpos.ne'
  have ht' : Tendsto (fun n : ℕ => 4 * (n / M)) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n / M)
      (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) ht
  filter_upwards [ht'.eventually (hd hp hμ hx C (δ*r/16) (by positivity)),
    ht.eventually (eventually_ge_atTop M)] with n hdel hmM
  let m := n / M
  have hm : 0 < m := hMpos.trans_le hmM
  have hnm : n ≤ (M + 1) * m := by
    have hu := Nat.lt_mul_div_succ n hMpos
    rw [Nat.mul_add, Nat.mul_one] at hu
    rw [Nat.add_mul, Nat.one_mul]
    exact hu.le.trans (Nat.add_le_add_left hmM _)
  have hnm' : (n : ℝ) ≤ ((M : ℝ) + 1) * m := by exact_mod_cast hnm
  have hC : 6 * (n : ℝ) + m ≤ (C : ℝ) * m := by
    unfold C
    push_cast
    linarith only [hnm', Nat.cast_nonneg (α := ℝ) m, show 0 ≤ (M : ℝ) * m by positivity]
  have hw : 6 * (m : ℝ) ≤ h * n := by
    refine (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg m)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n M) hh.le
  have hcost : c * n ≤ r * m := calc
    _ ≤ c * (((M : ℝ) + 1) * m) := mul_le_mul_of_nonneg_left hnm' hc.le
    _ = r * m := by rw [← mul_assoc, show c * ((M : ℝ) + 1) = r from div_mul_cancel₀ _ (by positivity)]
  have hcover := weakBox_cover hx.1 hm hC hw hcost
  calc
    _ ≤ ∑ z ∈ sq C, ((x.weakBox n m r (m • z)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hcover).trans card_biUnion_le)
    _ ≤ ∑ _z ∈ sq C, δ * m :=
      sum_le_sum fun _ hz => weakBox_card hx.1 hr hm (hdel _ (grid_mem hz))
    _ = ε * m := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, show (sq C).card * δ = ε from mul_div_cancel₀ _ hcard.ne']
    _ ≤ ε * n := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self n M)) hε.le

end
end Four.Scene

/- A crowded core after removing the weak wires from a parabolic window. -/
namespace Four
noncomputable section
open Finset Filter

namespace Scene
variable {g h c : ℝ} {x : Scene g} {n : ℕ} {l m : Wire}

private lemma slot_gap (hl : l ∈ x.lines) (hm : m ∈ x.lines) (hk : l.k ≠ m.k) :
    g ≤ |l.v - m.v| := by
  rcases lt_or_gt_of_ne hk with hk | hk
  · linarith only [x.gap hl hm hk, neg_le_abs (l.v - m.v)]
  · linarith only [x.gap hm hl hk, le_abs_self (l.v - m.v)]

private lemma hit_at {i : Z} (hi : x.line i l.k = l) :
    (x.pos i).2 = l.b + (x.pos i).1 * l.v := by
  have h := x.hits i l.k
  rw [hi] at h
  exact h

/-- A nearby intersection stays in the window even on the other wire. The
    parabolic profile gives a margin of at least `6*h` in the width. -/
private lemma nearby_inside (hg : 0 < g) (h₁ : 6*h ≤ 1) (h₂ : 6*h ≤ g^2)
    {s t : ℝ} (hs : |s| ≤ (n : ℝ)) (hl : l.b = s * width l.v)
    (ht : |t - (-2*s*l.v)| ≤ 3*h*n) (hgap : g ≤ |l.v - m.v|)
    (hit : m.b + t*m.v = l.b + t*l.v) : m.inside n := by
  have hv : |l.v| ≤ 1 := l.hue.bound
  have hw : |m.v| ≤ 1 := m.hue.bound
  have hd : |l.v - m.v| ≤ 2 := (abs_sub _ _).trans (by linarith only [hv, hw])
  have hd₂ : g^2 ≤ (l.v - m.v)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hg.le hgap 2
  have hwidth : |width m.v - (l.v - m.v)^2| ≤ width m.v - 6*h := by
    unfold width
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h₁, sq_le_sq' (abs_le.mp hv).1 (abs_le.mp hv).2, sq_nonneg (l.v + m.v)]
    · linarith only [h₂, hd₂]
  have hb : m.b = s * (width m.v - (l.v - m.v)^2) + (t - (-2*s*l.v)) * (l.v - m.v) := by
    rw [hl] at hit
    unfold width at hit ⊢
    linarith only [hit]
  unfold Wire.inside
  rw [hb]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (n : ℝ) * (width m.v - 6*h) + (3*h*n)*2 :=
      add_le_add (mul_le_mul hs hwidth (abs_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul ht hd (abs_nonneg _) ((abs_nonneg _).trans ht))
    _ = _ := by ring

private lemma site_in_square (hn : 1 ≤ (n : ℝ)) (hl : l.inside n) {i : Z}
    (hi : x.line i l.k = l) (ht : |(x.pos i).1| ≤ 4*n) : i ∈ sq (12*n) := by
  have hb : |l.b| ≤ (n : ℝ) * 3 :=
    le_trans hl (mul_le_mul_of_nonneg_left (width_hi l.hue) (Nat.cast_nonneg _))
  have hp : ‖x.pos i‖ ≤ 7*n := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    refine ⟨by linarith only [ht, hn], ?_⟩
    rw [hit_at hi]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have htv : |(x.pos i).1| * |l.v| ≤ 4*n :=
      (mul_le_of_le_one_right (abs_nonneg _) l.hue.bound).trans ht
    linarith only [hb, htv]
  rw [mem_sq, ← up_norm]
  push_cast
  have hu := norm_sub_le (x.pos i) (x.pos i - up i)
  rw [sub_sub_cancel] at hu
  linarith only [hu, hp, x.bound i, hn]

/-- Every wire of the zone has a time interval on which every incident event
    belongs to the induced edge set of the whole zone. -/
private lemma exposed_interval (hg : 0 < g) (h₁ : 6*h ≤ 1) (h₂ : 6*h ≤ g^2)
    (hx : x.Fine) (hn : 1 ≤ (n : ℝ)) (hl : l ∈ x.zone n) :
    ∃ t₀ : ℝ, |t₀| ≤ 2*n ∧ ∀ i, x.live i → x.line i l.k = l →
      |(x.pos i).1 - t₀| ≤ 3*h*n → i ∈ x.edges n (x.zone n) ∧ |(x.pos i).1| ≤ 4*n := by
  classical
  obtain ⟨hlx, hlin⟩ := hx.zone_mem.mp hl
  let s := l.b / width l.v
  have hw : 0 < width l.v := by linarith only [width_lo l.v]
  have hs : |s| ≤ (n : ℝ) := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact hlin
  have hb : l.b = s * width l.v := (div_mul_cancel₀ _ hw.ne').symm
  have ht₀ : |-2*s*l.v| ≤ 2*n := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) l.hue.bound).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  refine ⟨-2*s*l.v, ht₀, ?_⟩
  intro i hi hil ht
  have ht' : |(x.pos i).1| ≤ 4*n := by
    have hn' := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n)
    rw [abs_le] at ht₀ ht ⊢
    constructor <;> linarith only [ht₀.1, ht₀.2, ht.1, ht.2, hn', hn]
  refine ⟨mem_filter.mpr ⟨site_in_square hn hlin hil ht', hi, ?_⟩, ht'⟩
  intro k
  by_cases hk : l.k = k
  · rw [← hk, hil]
    exact hl
  refine hx.zone_mem.mpr ⟨x.line_mem hi k, ?_⟩
  exact nearby_inside hg h₁ h₂ hs hb ht (slot_gap hlx (x.line_mem hi k) hk)
    ((x.hits i k).symm.trans (hit_at hil))

/-- Two different slots determine the position, hence also the live site. -/
private lemma site_eq (hg : 0 < g) {i j : Z} (hi : x.live i) (hj : x.live j)
    (hil : x.line i l.k = l) (hjl : x.line j l.k = l) {k u : Slot}
    (hk : l.k ≠ k) (hm : x.line i k = x.line j u) : i = j := by
  have hl : l ∈ x.lines := ⟨i, hi, l.k, hil⟩
  have hv : l.v - (x.line i k).v ≠ 0 :=
    abs_pos.mp (hg.trans_le (slot_gap hl (x.line_mem hi k) hk))
  have hmi : (x.pos i).2 = (x.line i k).b + (x.pos i).1 * (x.line i k).v := x.hits i k
  have hmj : (x.pos j).2 = (x.line i k).b + (x.pos j).1 * (x.line i k).v := by
    rw [hm]
    exact x.hits j u
  have ht : (x.pos i).1 = (x.pos j).1 := by
    apply mul_right_cancel₀ hv
    rw [mul_sub, mul_sub]
    linarith only [hit_at hil, hit_at hjl, hmi, hmj]
  have hp : x.pos i = x.pos j := Prod.ext ht (by rw [hit_at hil, hit_at hjl, ht])
  by_contra hne
  have hs : 3 ≤ ‖x.pos i - x.pos j‖ := x.good.sep i hi j hj hne
  rw [hp, sub_self, norm_zero] at hs
  norm_num at hs

/-- On a surviving wire, each deleted wire can cost at most one event. -/
private lemma prune_sites (hg : 0 < g) {D : Finset Wire} (hl : l ∉ D)
    {S : Finset Z} (hS : ∀ i ∈ S, x.live i ∧ x.line i l.k = l) :
    ∃ U ⊆ S, S.card ≤ U.card + D.card ∧ ∀ i ∈ U, ∀ k, x.line i k ∉ D := by
  classical
  let B := S.filter fun i => ∃ k, x.line i k ∈ D
  have hbad : ∀ i ∈ B, ∃ k, x.line i k ∈ D := fun i hi => (mem_filter.mp hi).2
  choose! k hk using hbad
  have hB : B.card ≤ D.card := by
    refine card_le_card_of_injOn (fun i => x.line i (k i)) (fun i hi => hk i hi) ?_
    intro i hi j hj heq
    obtain ⟨hi', hil⟩ := hS i (mem_filter.mp hi).1
    obtain ⟨hj', hjl⟩ := hS j (mem_filter.mp hj).1
    refine site_eq hg hi' hj' hil hjl ?_ heq
    intro h
    have hm := hk i hi
    rw [← h, hil] at hm
    exact hl hm
  refine ⟨S \ B, sdiff_subset, card_le_card_sdiff_add_card.trans (add_le_add le_rfl hB), ?_⟩
  intro i hi k hki
  obtain ⟨his, hib⟩ := mem_sdiff.mp hi
  exact hib (mem_filter.mpr ⟨his, k, hki⟩)

open scoped Classical in
private lemma crowded_without_thin (hg : 0 < g) (hh : 0 < h) (h₁ : 6*h ≤ 1) (h₂ : 6*h ≤ g^2)
    (hx : x.Fine) (hn : 1 ≤ (n : ℝ)) (hsmall : ((x.thinSet n h c).card : ℝ) ≤ c/2*n) :
    x.Crowded n (min (c/2) h) (x.zone n \ x.thinSet n h c) := by
  intro l hl
  obtain ⟨hz, hnt⟩ := mem_sdiff.mp hl
  have hnw : ¬ x.weak n h c l := fun hw => hnt (mem_filter.mpr ⟨hz, hw⟩)
  unfold weak at hnw
  push Not at hnw
  obtain ⟨t₀, ht₀, he⟩ := exposed_interval hg h₁ h₂ hx hn hz
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  -- Any subinterval of radius h*n centered at t₀+d inside the exposed
  -- interval has many sites even after removing the thin wires.
  have band (d : ℝ) (hd : |d| ≤ 2*h*n) : ∃ S : Finset Z,
      min (c/2) h * n ≤ S.card ∧ ∀ i ∈ S,
      (i ∈ x.edges n (x.zone n \ x.thinSet n h c) ∧ x.line i l.k = l ∧ |(x.pos i).1| ≤ 4*n) ∧
        |(x.pos i).1 - (t₀ + d)| ≤ h*n := by
    have ht : |t₀ + d| ≤ 3*n := by
      refine (abs_add_le _ _).trans ?_
      linarith only [ht₀, hd, hn₀, mul_le_mul_of_nonneg_right h₁ hn₀]
    obtain ⟨A, hA, hmany⟩ := hnw (t₀ + d) ht
    obtain ⟨S, hsub, hcard, hkeep⟩ := prune_sites hg hnt (x := x) (S := A)
      (fun i hi => ⟨(hA i hi).1, (hA i hi).2.1⟩)
    refine ⟨S, ?_, ?_⟩
    · have hcost : (A.card : ℝ) ≤ S.card + ((x.thinSet n h c).card : ℝ) := by
        exact_mod_cast hcard
      refine (mul_le_mul_of_nonneg_right (min_le_left (c/2) h) hn₀).trans ?_
      linarith only [hcost, hmany, hsmall]
    · intro i hi
      obtain ⟨hi', hil, htime⟩ := hA i (hsub hi)
      have hnear : |(x.pos i).1 - t₀| ≤ 3*h*n := by
        rw [show (x.pos i).1 - t₀ = (x.pos i).1 - (t₀ + d) + d by ring]
        refine (abs_add_le _ _).trans ?_
        linarith only [htime, hd]
      obtain ⟨hedge, hp⟩ := he i hi' hil hnear
      obtain ⟨hsq, _, hzone⟩ := mem_filter.mp hedge
      exact ⟨⟨mem_filter.mpr ⟨hsq, hi', fun k => mem_sdiff.mpr ⟨hzone k, hkeep i hi k⟩⟩,
        hil, hp⟩, htime⟩
  have hd : |2*h*(n : ℝ)| ≤ 2*h*n := (abs_of_nonneg (by positivity)).le
  obtain ⟨S, hS, hiS⟩ := band (2*h*n) hd
  obtain ⟨T, hT, hjT⟩ := band (-(2*h*n)) (by rw [abs_neg]; exact hd)
  refine ⟨S, T, hS, hT, ?_, ?_⟩
  · intro i hi
    exact (mem_union.mp hi).elim (fun h => (hiS i h).1) (fun h => (hjT i h).1)
  · intro i hi j hj
    refine (mul_le_mul_of_nonneg_right (min_le_right (c/2) h) hn₀).trans
      (le_trans ?_ (le_abs_self _))
    linarith only [(abs_le.mp (hiS i hi).2).1, (abs_le.mp (hjT j hj).2).2, mul_nonneg hh.le hn₀]

/-- The complement of the thin set gives a core with uniformly separated
    families of incident events on every retained wire. -/
theorem coreLemma (ht : ThinLemma) : CoreLemma := by
  classical
  intro g r hg hp
  let h := min (g^2) 1 / 10
  have hh : 0 < h := by dsimp only [h]; positivity
  have h₁ : 6*h ≤ 1 := by dsimp only [h]; linarith only [min_le_right (g^2) 1]
  have h₂ : 6*h ≤ g^2 := by dsimp only [h]; linarith only [min_le_left (g^2) 1, sq_nonneg g]
  obtain ⟨c, hc, hthin⟩ := ht hp h hh
  refine ⟨min (c/2) h, lt_min (half_pos hc) hh, ?_⟩
  intro μ hμ x hx
  let L := fun n => x.zone n \ x.thinSet n h c
  refine ⟨L, fun _ => sdiff_subset, ?_, ?_⟩
  · intro ε hε
    filter_upwards [hthin hμ hx ε hε] with n hn
    have hsub : x.zone n \ L n ⊆ x.thinSet n h c := by
      intro l hl
      obtain ⟨hz, hout⟩ := mem_sdiff.mp hl
      by_contra hnot
      exact hout (mem_sdiff.mpr ⟨hz, hnot⟩)
    exact le_trans (Nat.cast_le.mpr (card_le_card hsub)) hn
  · filter_upwards [eventually_ge_atTop (1 : ℕ), hthin hμ hx (c/2) (half_pos hc)] with n hn hsn
    exact crowded_without_thin hg hh h₁ h₂ hx.1 (by exact_mod_cast hn) hsn

end Scene
end
end Four
