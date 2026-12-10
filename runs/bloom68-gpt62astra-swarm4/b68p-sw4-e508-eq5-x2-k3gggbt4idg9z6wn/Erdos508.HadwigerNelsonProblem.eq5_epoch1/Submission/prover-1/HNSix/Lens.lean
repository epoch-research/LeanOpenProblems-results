import Mathlib

/-! The vertices of `G` are the **nonisolated boundary vertices**, not the vertices
of an entire filling. The second disk may be different for every edge. -/
namespace HNSix.Lens
open Real Set Metric EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry
noncomputable section

/-- Uniform angular tolerance; deliberately rounded outwards. -/
def β : ℝ := arccos 0.86
private lemma β0 : 0 ≤ β := arccos_nonneg _
private lemma cosβ : cos β = 0.86 := cos_arccos (by norm_num) (by norm_num)
lemma β_lt : β < π / 5 := by
  have h : cos (π / 5) < 0.86 := by
    rw [cos_pi_div_five]; have := (sqrt_lt' (by norm_num : (0:ℝ) < 2.3)).2 (by norm_num : (5:ℝ) < 2.3^2)
    linarith
  simpa only [β, arccos_cos (by linarith [pi_pos] : 0 ≤ π / 5) (by linarith [pi_pos] : π / 5 ≤ π)] using
    arccos_lt_arccos (neg_one_le_cos _) h (by norm_num)

/-- Sharp cosine estimate for one point of the lens. -/
theorem lens_cos {x y z : ℂ} {r : ℝ} (hxy : dist x y = 1)
    (hx : dist z x ≤ r) (hy : dist z y ≤ r) (hs : 2 * r^2 ≤ 1) :
    1 / (2*r) ≤ cos (∠ z x y) := by
  have htri := dist_triangle_left x y z
  have hr : 0 < r := by linarith
  have ht : 0 < dist z x := by nlinarith [dist_nonneg (x := z) (y := x), sq_nonneg (r-1)]
  have hc := law_cos z x y
  rw [dist_comm y x, hxy] at hc
  have hf : 0 ≤ 1 - r * (r + dist z x) := by nlinarith [mul_le_mul_of_nonneg_left hx hr.le]
  apply (div_le_iff₀ (by positivity)).2
  by_contra! hn
  have he := congrArg (fun t : ℝ => t*r) hc
  nlinarith only [mul_lt_mul_of_pos_right hn ht, he, mul_nonneg (sub_nonneg.mpr hx) hf,
    mul_le_mul_of_nonneg_right (mul_self_le_mul_self dist_nonneg hy) hr.le]

private lemma lens_arg {x y z : ℂ} (hxy : dist x y = 1) (hx : dist z x ≤ 0.578)
    (hy : dist z y ≤ 0.578) : |((z-x)/(y-x)).arg| ≤ β := by
  have h := lens_cos hxy hx hy (by norm_num)
  have h1 : z ≠ x := by rintro rfl; linarith
  have h2 : y ≠ x := by rintro rfl; simp at hxy
  have hc : 0.86 ≤ cos (∠ z x y) := by linarith
  have he : ∠ z x y = |((z-x)/(y-x)).arg| := Complex.angle_eq_abs_arg (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
  rw [← he, ← arccos_cos (angle_nonneg z x y) (angle_le_pi z x y)]
  exact arccos_le_arccos hc

variable {V : Type*} {G : SimpleGraph V} {x : ℂ} {p : V → ℂ}

structure LocalLenses (G : SimpleGraph V) (p : V → ℂ) (x : ℂ) : Prop where
  near : ∀ i, dist (p i) x ≤ 0.578
  partner : ∀ {i j}, G.Adj i j → ∃ y, dist x y = 1 ∧ dist (p i) y ≤ 0.578 ∧ dist (p j) y ≤ 0.578

private def Short (a b : Angle) (d : ℝ) := ∃ t : ℝ, (t : Angle) = a-b ∧ |t| ≤ d

private lemma edgeShort (L : LocalLenses G p x) {u v : V} (h : u = v ∨ G.Adj u v) :
    Short ((p u-x).arg : Angle) (p v-x).arg (2*β) := by
  rcases h with rfl | h
  · exact ⟨0, by simp, by simpa using β0⟩
  obtain ⟨y,hy,hu,hv⟩ := L.partner h
  have hn : y-x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hy)
  have hn' (i : V) (hi : dist (p i) y ≤ 0.578) : p i-x ≠ 0 :=
    sub_ne_zero.mpr (by intro hh; rw [hh, hy] at hi; norm_num at hi)
  let t (i : V) := ((p i-x)/(y-x)).arg
  refine ⟨t u-t v, ?_, ?_⟩
  · rw [Angle.coe_sub, show (t u : Angle) = _ from Complex.arg_div_coe_angle (hn' _ hu) hn,
        show (t v : Angle) = _ from Complex.arg_div_coe_angle (hn' _ hv) hn]; abel
  · exact (abs_sub _ _).trans (by linarith [lens_arg hy (L.near u) hu, lens_arg hy (L.near v) hv] : |t u| + |t v| ≤ _)

variable [Fintype V] [DecidableRel G.Adj]

/-- Any two closed neighborhoods intersect: each has at least three of at most five vertices. -/
private lemma twoSteps (hn : Fintype.card V ≤ 5) (hd : ∀ i, 2 ≤ G.degree i) (u v : V) :
    ∃ w, (u = w ∨ G.Adj u w) ∧ (w = v ∨ G.Adj w v) := by
  classical
  let N (i : V) := insert i (G.neighborFinset i)
  have hN (i : V) : 3 ≤ (N i).card := by
    dsimp only [N]
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self i), G.card_neighborFinset_eq_degree]
    grind
  have h : ¬ Disjoint (N u) (N v) := by
    intro he
    have hh := Finset.card_le_univ (N u ∪ N v)
    rw [Finset.card_union_of_disjoint he] at hh
    have := hN u; have := hN v; omega
  obtain ⟨w,hw⟩ := Finset.not_disjoint_iff_nonempty_inter.mp h
  simp only [Finset.mem_inter, N, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
  exact ⟨w, hw.1.imp Eq.symm id, hw.2.imp id (fun h => h.symm)⟩

/-- All principal edge increments lift consistently. Two steps suffice from a base point,
and an ambiguity along one more edge would require a full turn in five short steps. -/
theorem sectorLift (L : LocalLenses G p x) (hn : Fintype.card V ≤ 5) (hd : ∀ i, 2 ≤ G.degree i) :
    ∃ f : V → ℝ, (∀ i, (f i : Angle) = (p i-x).arg) ∧
      (∀ i j, |f i-f j| ≤ 4*β) ∧ (∀ i j, i = j ∨ G.Adj i j → |f i-f j| ≤ 2*β) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨fun _ => 0, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr h =>
    let o := Classical.choice h
    let a (i : V) := (p i-x).arg
    have path (i : V) : Short (a i) (a o) (4*β) := by
      obtain ⟨w,hi,ho⟩ := twoSteps hn hd i o
      obtain ⟨s,hs,bs⟩ := edgeShort L hi
      obtain ⟨t,ht,bt⟩ := edgeShort L ho
      exact ⟨s+t, by rw [Angle.coe_add, hs, ht]; dsimp [a]; abel,
        (abs_add_le _ _).trans (by linarith)⟩
    choose t ht bt using path
    have edge (i j : V) (hij : i=j ∨ G.Adj i j) : |t i-t j| ≤ 2*β := by
      obtain ⟨s,hs,bs⟩ := edgeShort L hij
      have eq : ((t i-t j : ℝ) : Angle) = (s : Angle) := by rw [Angle.coe_sub, ht, ht, hs]; dsimp [a]; abel
      obtain ⟨k,hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp eq
      have hb : |t i-t j-s| < 2*π := (abs_sub _ _).trans_lt (by
        linarith [(abs_sub (t i) (t j)), bt i, bt j, β_lt])
      have hk0 : k = 0 := by
        by_contra h0
        have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast (Int.one_le_abs h0)
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hb
        nlinarith [mul_le_mul_of_nonneg_left hk1 Real.two_pi_pos.le]
      simp [hk0] at hk
      rwa [sub_eq_zero.mp hk]
    refine ⟨fun i => t i + a o, fun i => by rw [Angle.coe_add, ht]; abel, ?_, ?_⟩
    · intro i j
      obtain ⟨w,hi,hj⟩ := twoSteps hn hd i j
      simp only [add_sub_add_right_eq_sub]
      linarith [abs_sub_le (t i) (t w) (t j), edge i w hi, edge w j hj]
    · simpa only [add_sub_add_right_eq_sub] using edge

/-- In real coordinates after translating by `-x` and rotating, all points of a
lifted angular interval fit in a measurable rectangle. -/
private lemma boxBound [Nonempty V] (L : LocalLenses G p x) (hd : ∀ i, 2 ≤ G.degree i)
    {f : V → ℝ} (hf : ∀ i, (f i : Angle) = (p i-x).arg) {d : ℝ} (hdπ : d ≤ π)
    (hdc : 0 ≤ cos d) (width : ∀ i j, |f i - f j| ≤ 2*d) :
    volume (convexHull ℝ (range p)) ≤ ENNReal.ofReal ((0.578 - 0.422 * cos d) * 1.156) := by
  classical
  obtain ⟨u,-,hu⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨v,-,hv⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let m := (f u + f v)/2
  have hm i : |f i-m| ≤ d := by
    have := le_abs_self (f v-f u)
    have := width v u
    have := hu i (Finset.mem_univ i); have := hv i (Finset.mem_univ i)
    dsimp [m]; rw [abs_le]; constructor <;> linarith
  let A := ((-m : ℝ) : Angle).toCircle
  let T (z : ℂ) := rotation A (z + -x)
  let B := Icc (0.422 * cos d) 0.578 ×ˢ Icc (-0.578 : ℝ) 0.578
  let S := (Complex.measurableEquivRealProd ∘ T) ⁻¹' B
  have hcv : Convex ℝ S := (((convex_Icc ..).prod (convex_Icc ..)).linear_preimage
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap |>.linear_preimage
      (rotation A).toLinearEquiv.toLinearMap).translate_preimage_left (-x)
  have hin : range p ⊆ S := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (G.degree_pos_iff_exists_adj i).mp (by have := hd i; omega)
    obtain ⟨y,hy,hi,-⟩ := L.partner hj
    have hdist : 0.422 ≤ dist (p i) x := by linarith [dist_triangle_left x y (p i)]
    have hn : p i-x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (by linarith))
    have hnorm : ‖T (p i)‖ = dist (p i) x := by simp only [T, LinearIsometryEquiv.norm_map, dist_eq_norm, sub_eq_add_neg]
    have ha : ((T (p i)).arg : Angle) = ((f i-m : ℝ) : Angle) := by
      change (((A:ℂ)*(p i-x)).arg : Angle) = _
      rw [Complex.arg_mul_coe_angle A.coe_ne_zero hn, Angle.coe_sub, hf, Real.Angle.arg_toCircle,
        Angle.coe_neg]; abel
    have hco : cos d ≤ cos (T (p i)).arg := by
      rw [← Angle.cos_coe (T (p i)).arg, ha, Angle.cos_coe, ← cos_abs (f i-m)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hdπ (hm i)
    change ((T (p i)).re ∈ _) ∧ ((T (p i)).im ∈ _)
    refine ⟨⟨?_, (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hnorm.le.trans (L.near i)))⟩, ?_⟩
    · rw [← Complex.norm_mul_cos_arg, hnorm]
      exact mul_le_mul hdist hco hdc dist_nonneg
    · exact abs_le.mp ((Complex.abs_im_le_norm _).trans (hnorm.le.trans (L.near i)))
  have hmp := Complex.volume_preserving_equiv_real_prod.comp
    ((rotation A).measurePreserving.comp (measurePreserving_add_right volume (-x)))
  calc
    _ ≤ volume S := measure_mono (convexHull_min hin hcv)
    _ = volume B := hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    _ = _ := by
      rw [Measure.volume_eq_prod]; dsimp only [B]; rw [Measure.prod_prod, volume_Icc, volume_Icc,
        ← ENNReal.ofReal_mul (by linarith [cos_le_one d])]; norm_num

private lemma hullCaps (L : LocalLenses G p x) (hn : Fintype.card V ≤ 5) (hd : ∀ i, 2 ≤ G.degree i) :
    volume (convexHull ℝ (range p)) ≤ ENNReal.ofReal 0.435 ∧
    ((∀ i j, i=j ∨ G.Adj i j) → volume (convexHull ℝ (range p)) ≤ ENNReal.ofReal 0.249) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => simp [Set.range_eq_empty p]
  | inr h =>
    obtain ⟨f,hf,hpair,hedge⟩ := sectorLift L hn hd
    have hcos : cos (2*β) = 0.4792 := by rw [cos_two_mul, cosβ]; norm_num
    constructor
    · refine (boxBound L hd hf (d := 2*β) (by linarith [β_lt, pi_pos]) (by rw [hcos]; norm_num)
        (fun i j => by linarith [hpair i j])).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hcos]; norm_num
    · intro hall
      refine (boxBound L hd hf (d := β) (by linarith [β_lt, pi_pos]) (by rw [cosβ]; norm_num)
        (fun i j => hedge i j (hall i j))).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [cosβ]; norm_num

/-- Caps on the entire closed boundary hull, hence not just on a polygonal
interior. The second applies in particular to a single triangle. -/
theorem boundaryHull_volume (L : LocalLenses G p x) (hn : Fintype.card V ≤ 5)
    (hd : ∀ i, 0 < G.degree i ∧ Even (G.degree i)) :
    volume (convexHull ℝ (range p)) ≤ ENNReal.ofReal 0.435 ∧
    ((∀ i j, i=j ∨ G.Adj i j) → volume (convexHull ℝ (range p)) ≤ ENNReal.ofReal 0.249) :=
  hullCaps L hn (fun i => by obtain ⟨hp,k,hk⟩ := hd i; omega)

/-- Chains are supports over F₂: addition cancels repeated faces. Hue triples are
three-element finsets. A vertex outside the local palette may be placed at `x`. -/
abbrev Chain := Finset (Finset (Fin 5))

def coeff (F : Chain) (i j : Fin 5) : ZMod 2 :=
  ∑ t ∈ F, if i ≠ j ∧ i ∈ t ∧ j ∈ t then 1 else 0

def oddGraph (F : Chain) : SimpleGraph (Fin 5) where
  Adj i j := coeff F i j = 1
  symm := ⟨by
    intro i j h
    have he : ∀ t : Finset (Fin 5), (j ≠ i ∧ j ∈ t ∧ i ∈ t) ↔ (i ≠ j ∧ i ∈ t ∧ j ∈ t) := fun _ => by tauto
    simpa only [coeff, he] using h⟩
  loopless := ⟨fun i => by simp [coeff]⟩

instance (F : Chain) : DecidableRel (oddGraph F).Adj := fun i j => inferInstanceAs (Decidable (coeff F i j = 1))

/-- Boundary of a triangle chain is Eulerian, including isolated vertices. -/
theorem even_oddGraph {F : Chain} (hF : ∀ t ∈ F, t.card = 3) (i : Fin 5) : Even ((oddGraph F).degree i) := by
  classical
  have bit : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  rw [← ZMod.natCast_eq_zero_iff_even, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, ← Finset.sum_boole]
  change (∑ j, if coeff F i j = 1 then (1 : ZMod 2) else 0) = 0
  simp_rw [bit, coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t ht
  by_cases hi : i ∈ t
  · have he (j : Fin 5) : (i ≠ j ∧ i ∈ t ∧ j ∈ t) ↔ j ∈ t.erase i := by simp [hi, ne_comm]
    simp_rw [he]
    rw [Finset.sum_boole, show (Finset.univ.filter (· ∈ t.erase i)) = t.erase i by ext; simp,
      Finset.card_erase_of_mem hi, hF t ht]; rfl
  · simp [hi]

/-- Minimal charge set contributed by the surviving faces. -/
def charged (F : Chain) := F.biUnion (fun t => tᶜ)

theorem charged_card {F : Chain} (hF : ∀ t ∈ F, t.card = 3) :
    (F.Nonempty → 2 ≤ (charged F).card) ∧ (1 < F.card → 3 ≤ (charged F).card) := by
  have sub {t} (ht : t ∈ F) : tᶜ ⊆ charged F := Finset.subset_biUnion_of_mem _ ht
  have two {t} (ht : t ∈ F) : tᶜ.card = 2 := by simp [Finset.card_compl, hF t ht]
  constructor
  · rintro ⟨t,ht⟩; simpa [two ht] using Finset.card_le_card (sub ht)
  · intro h
    obtain ⟨s,hs,t,ht,hne⟩ := Finset.one_lt_card.mp h
    by_contra! hb
    apply hne
    apply compl_injective
    exact (Finset.eq_of_subset_of_card_le (sub hs) (by rw [two hs]; omega)).trans
      (Finset.eq_of_subset_of_card_le (sub ht) (by rw [two ht]; omega)).symm

/-- Strict per-hue cap for the *actual odd boundary hull* of a nonempty mod-2
chain. `support` removes isolated vertices, including those of a canceled boundary. -/
theorem chargedBoundary_volume {F : Chain} (hF : ∀ t ∈ F, t.card = 3) (hne : F.Nonempty)
    {p : Fin 5 → ℂ} (L : LocalLenses (oddGraph F) p x) :
    volume (convexHull ℝ (p '' (oddGraph F).support)) < ENNReal.ofReal (0.15 * (charged F).card) := by
  classical
  let G := oddGraph F
  let H := G.induce G.support
  have LL : LocalLenses H (fun i => p i.val) x := ⟨fun i => L.near i, fun h => L.partner h⟩
  have hh := boundaryHull_volume LL (by simpa using Fintype.card_subtype_le (· ∈ G.support)) (by
    intro i
    rw [show H.degree i = G.degree i.val from SimpleGraph.degree_induce_of_support_subset Subset.rfl i]
    exact ⟨(G.degree_pos_iff_exists_adj _).2 (G.mem_support.mp i.2), even_oddGraph hF _⟩)
  rw [image_eq_range]
  obtain ⟨h2,h3⟩ := charged_card hF
  have hpos : 0 < (0.15 : ℝ) * (charged F).card := by have := h2 hne; positivity
  by_cases h : 1 < F.card
  · have : (3:ℝ) ≤ (charged F).card := by exact_mod_cast h3 h
    exact hh.1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith))
  · have h1 : F.card = 1 := by have := Finset.card_pos.mpr hne; omega
    obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp h1
    have he (i j : Fin 5) : G.Adj i j ↔ i ≠ j ∧ i ∈ t ∧ j ∈ t := by
      change (coeff {t} i j = _) ↔ _
      simp only [coeff, Finset.sum_singleton]; split <;> simp_all
    have hmem (i : G.support) : i.val ∈ t := by
      obtain ⟨j,hj⟩ := G.mem_support.mp i.2; exact ((he _ _).mp hj).2.1
    apply (hh.2 (fun i j => or_iff_not_imp_left.2 fun hn => (he _ _).2 ⟨fun h => hn (Subtype.ext h), hmem i, hmem j⟩)).trans_lt
    have : (2:ℝ) ≤ (charged {t}).card := by exact_mod_cast h2 hne
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)

/-! A concrete graph odd region, using the half-open horizontal-ray rule. -/
private abbrev Edge := Fin 5 × Fin 5
private def cuts (p : Fin 5 → ℂ) (q : ℂ) :=
  Finset.univ.filter (fun e : Edge => (p e.1).im ≤ q.im ∧ q.im < (p e.2).im)
private def crossAt (a b q : ℂ) := AffineMap.lineMap a b ((q.im-a.im)/(b.im-a.im))
private def rightOf (p : Fin 5 → ℂ) (q : ℂ) (e : Edge) := q.re < (crossAt (p e.1) (p e.2) q).re
private instance (p : Fin 5 → ℂ) (q : ℂ) : DecidablePred (rightOf p q) := fun _ => Classical.propDecidable _

/-- The sum counts each straddling odd edge once, starting from its lower endpoint. -/
def oddRegion (F : Chain) (p : Fin 5 → ℂ) : Set ℂ :=
  {q | ∑ e ∈ (cuts p q).filter (rightOf p q), coeff F e.1 e.2 = 1}

theorem measurableSet_oddRegion (F : Chain) (p : Fin 5 → ℂ) : MeasurableSet (oddRegion F p) := by
  unfold oddRegion cuts; simp_rw [Finset.sum_filter]
  apply (measurableSet_singleton (1 : ZMod 2)).preimage
  apply Finset.measurable_sum
  intro e _
  apply Measurable.ite ((measurableSet_le measurable_const Complex.measurable_im).inter
    (measurableSet_lt Complex.measurable_im measurable_const)) _ measurable_const
  exact Measurable.ite (measurableSet_lt Complex.measurable_re
    (show Measurable (fun q => (crossAt (p e.1) (p e.2) q).re) by unfold crossAt; fun_prop)) measurable_const measurable_const

open scoped Classical in
/-- Ray parity is linear in the face chain, including when representatives coincide. -/
theorem mem_oddRegion_iff_face_sum (F : Chain) (p : Fin 5 → ℂ) (q : ℂ) :
    q ∈ oddRegion F p ↔ (∑ t ∈ F, if q ∈ oddRegion {t} p then (1:ZMod 2) else 0) = 1 := by
  classical
  have bit : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  simp only [oddRegion, mem_ofPred_eq, coeff, Finset.sum_singleton, bit]
  rw [Finset.sum_comm]

private lemma cutZero {F : Chain} (hF : ∀ t ∈ F, t.card = 3) (A : Finset (Fin 5)) :
    ∑ e ∈ A ×ˢ Aᶜ, coeff F e.1 e.2 = 0 := by
  unfold coeff; rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro t ht
  rw [Finset.sum_boole, show (A ×ˢ Aᶜ).filter (fun e : Edge => e.1 ≠ e.2 ∧ e.1 ∈ t ∧ e.2 ∈ t) =
    (t ∩ A) ×ˢ (t \ A) by ext ⟨i,j⟩; simp; grind, Finset.card_product, Nat.cast_mul]
  have h := t.card_sdiff_add_card_inter A
  rw [hF t ht] at h
  have : Even (t ∩ A).card ∨ Even (t \ A).card := by simp only [Nat.even_iff]; omega
  exact mul_eq_zero.mpr (this.imp ZMod.natCast_eq_zero_iff_even.mpr ZMod.natCast_eq_zero_iff_even.mpr)

/-- Ray parity is supported in the boundary hull, even with crossings, horizontal
edges, or coincident representatives. No embedding of the abstract graph is needed. -/
theorem oddRegion_subset_hull {F : Chain} (hF : ∀ t ∈ F, t.card = 3) (p : Fin 5 → ℂ) :
    oddRegion F p ⊆ convexHull ℝ (p '' (oddGraph F).support) := by
  intro q hq
  let c (e : Edge) := coeff F e.1 e.2
  change ∑ e ∈ (cuts p q).filter (rightOf p q), c e = 1 at hq
  let A := Finset.univ.filter (fun i => (p i).im ≤ q.im)
  have hcuts : cuts p q = A ×ˢ Aᶜ := by ext e; simp [A, cuts]
  have hz := Finset.sum_filter_add_sum_filter_not (cuts p q) (rightOf p q) c
  rw [hq, hcuts, cutZero hF A] at hz
  obtain ⟨r,hr,kr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hq.trans_ne one_ne_zero)
  have hl : ∑ e ∈ (cuts p q).filter (fun e => ¬rightOf p q e), c e ≠ 0 := by
    rw [hcuts]; intro h; simp [h] at hz
  obtain ⟨l,hl,kl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  let B := convexHull ℝ (p '' (oddGraph F).support)
  let z (e : Edge) := crossAt (p e.1) (p e.2) q
  have hit (e : Edge) (he : e ∈ cuts p q) (k : c e ≠ 0) : z e ∈ B ∧ (z e).im = q.im := by
    obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp he).2
    have hd : 0 < (p e.2).im-(p e.1).im := by linarith
    have bit : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have adj : (oddGraph F).Adj e.1 e.2 := bit _ k
    have mem (i : Fin 5) (hi : i ∈ (oddGraph F).support) : p i ∈ B := subset_convexHull ℝ _ ⟨i,hi,rfl⟩
    constructor
    · exact (convex_convexHull ℝ _).segment_subset (mem _ ⟨_,adj⟩) (mem _ ⟨_,adj.symm⟩)
        (lineMap_mem_segment _ _ _ ⟨div_nonneg (sub_nonneg.mpr ha) hd.le, (div_le_one hd).2 (by linarith)⟩)
    · simp only [z, crossAt, AffineMap.lineMap_apply_module, Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hd.ne']; ring
  obtain ⟨lr,yr⟩ := hit r (Finset.mem_filter.mp hr).1 kr
  obtain ⟨ll,yl⟩ := hit l (Finset.mem_filter.mp hl).1 kl
  have xl : (z l).re ≤ q.re := le_of_not_gt (Finset.mem_filter.mp hl).2
  have xr : q.re < (z r).re := (Finset.mem_filter.mp hr).2
  let s := (q.re-(z l).re)/((z r).re-(z l).re)
  have hd : 0 < (z r).re-(z l).re := by linarith
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr xl) hd.le, (div_le_one hd).2 (by linarith)⟩
  have he : AffineMap.lineMap (z l) (z r) s = q := by
    apply Complex.ext <;> simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, yl, yr]
    · dsimp only [s]; field_simp [hd.ne']; ring
    · ring
  exact he ▸ (convex_convexHull ℝ _).segment_subset ll lr (lineMap_mem_segment _ _ _ hs)

theorem oddRegion_of_empty_boundary {F : Chain} (hF : ∀ t ∈ F, t.card = 3)
    (hz : (oddGraph F).support = ∅) (p : Fin 5 → ℂ) : oddRegion F p = ∅ := by
  simpa [hz] using oddRegion_subset_hull hF p

/-- Main graph-region area estimate, with the charge set computed from the actual faces. -/
theorem chargedOddRegion_volume {F : Chain} (hF : ∀ t ∈ F, t.card = 3) (hne : F.Nonempty)
    {p : Fin 5 → ℂ} (L : LocalLenses (oddGraph F) p x) :
    volume (oddRegion F p) < ENNReal.ofReal (0.15 * (charged F).card) :=
  (measure_mono (oddRegion_subset_hull hF p)).trans_lt (chargedBoundary_volume hF hne L)

end
end HNSix.Lens
