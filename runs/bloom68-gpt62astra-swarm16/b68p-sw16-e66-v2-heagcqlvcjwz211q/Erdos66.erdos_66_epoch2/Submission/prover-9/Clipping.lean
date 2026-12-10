import FormalConjecturesUtil

/-! # Truncation by disjoint classes for random context-pair sums -/
namespace Erdos66.Clip

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section Sets
variable {U L : Type*} {K : U → Type*}

/-- The active vertices with the specified class. -/
noncomputable def live (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (l : L) (ω : (u : U) → K u) : Finset U :=
  open Classical in s.filter (fun u ↦ cl u = l ∧ born u (ω u))

@[simp] lemma mem_live {s : Finset U} {cl : U → L} {born : (u : U) → K u → Prop}
    {l : L} {ω : (u : U) → K u} {u : U} :
    u ∈ live s cl born l ω ↔ u ∈ s ∧ cl u = l ∧ born u (ω u) := by
  classical
  simp [live]

/-- Delete a whole local class when its number of active vertices exceeds the cap. -/
noncomputable def kept (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (l : L) (ω : (u : U) → K u) : Finset U :=
  if (live s cl born l ω).card ≤ C then live s cl born l ω else ∅

lemma kept_subset_live (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (l : L) (ω : (u : U) → K u) : kept C s cl born l ω ⊆ live s cl born l ω := by
  unfold kept; split <;> simp

lemma card_kept (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (l : L) (ω : (u : U) → K u) : (kept C s cl born l ω).card ≤ C := by
  unfold kept; split <;> simp [*]

/-- Vertices retained in a finite union of capped classes. -/
noncomputable def grouped (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (g : Finset L) (ω : (u : U) → K u) : Finset U :=
  open Classical in g.biUnion (fun l ↦ kept C s cl born l ω)

/-- The class group contains at most `C · #g` active vertices. -/
lemma card_grouped (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (g : Finset L) (ω : (u : U) → K u) : (grouped C s cl born g ω).card ≤ g.card * C := by
  classical
  calc
    _ ≤ ∑ l ∈ g, (kept C s cl born l ω).card := card_biUnion_le
    _ ≤ ∑ _l ∈ g, C := sum_le_sum (fun l _ ↦ card_kept ..)
    _ = _ := by simp

open scoped Classical in
lemma grouped_subset (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (g : Finset L) (ω : (u : U) → K u) :
    grouped C s cl born g ω ⊆ s.filter (fun u ↦ cl u ∈ g) := by
  classical
  intro u hu
  obtain ⟨l, hl, hul⟩ := mem_biUnion.mp hu
  obtain ⟨hus, he, _⟩ := mem_live.mp <| kept_subset_live _ _ _ _ _ _ hul
  exact mem_filter.mpr ⟨hus, he ▸ hl⟩

/-- Grouped vertices when no classes are clipped. -/
noncomputable def uncapped (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (g : Finset L) (ω : (u : U) → K u) : Finset U :=
  open Classical in s.filter fun u ↦ cl u ∈ g ∧ born u (ω u)

lemma grouped_eq_of_good {C : ℕ} {s : Finset U} {cl : U → L} {born : (u : U) → K u → Prop}
    {g : Finset L} {ω : (u : U) → K u} (h : ∀ l ∈ g, (live s cl born l ω).card ≤ C) :
    grouped C s cl born g ω = uncapped s cl born g ω := by
  classical
  ext u
  simp only [grouped, mem_biUnion, uncapped, mem_filter]
  constructor
  · rintro ⟨l, hlg, hulk⟩
    obtain ⟨hus, he, hu⟩ := mem_live.mp (kept_subset_live _ _ _ _ _ _ hulk)
    exact ⟨hus, he ▸ hlg, hu⟩
  · rintro ⟨hus, hul, hu⟩
    exact ⟨cl u, hul, by simp [kept, h _ hul, hus, hu]⟩

/-- Weighted ordered pair sum. The summand is allowed to impose additional conditions,
e.g. residual complementarity and incoming/outgoing carries, by vanishing. -/
def edges (E : (u v : U) → K u → K v → ℝ) (a : Finset U) (ω : (u : U) → K u) : ℝ :=
  ∑ u ∈ a, ∑ v ∈ a, E u v (ω u) (ω v)

lemma edges_nonneg {E : (u v : U) → K u → K v → ℝ}
    (h : ∀ u v x y, 0 ≤ E u v x y) (a : Finset U) (ω : (u : U) → K u) :
    0 ≤ edges E a ω := sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ h u v ..

lemma edges_le {E : (u v : U) → K u → K v → ℝ} {W : ℝ}
    (h : ∀ u v x y, E u v x y ≤ W) (a : Finset U) (ω : (u : U) → K u) :
    edges E a ω ≤ (a.card : ℝ)^2 * W := by
  calc
    _ ≤ ∑ _u ∈ a, ∑ _v ∈ a, W := sum_le_sum (fun u _ ↦ sum_le_sum (fun v _ ↦ h u v ..))
    _ = _ := by simp [sq]; ring

lemma edges_cap_le {C : ℕ} {s : Finset U} {cl : U → L} {born : (u : U) → K u → Prop}
    {g : Finset L} (hg : g.card ≤ 2) {E : (u v : U) → K u → K v → ℝ} {W : ℝ}
    (hW : 0 ≤ W) (h : ∀ u v x y, E u v x y ≤ W) (ω : (u : U) → K u) :
    edges E (grouped C s cl born g ω) ω ≤ 4 * (C:ℝ)^2 * W := by
  apply (edges_le h _ _).trans
  apply mul_le_mul_of_nonneg_right _ hW
  have hcard := (card_grouped C s cl born g ω).trans (Nat.mul_le_mul_right _ hg)
  have hb : ((grouped C s cl born g ω).card : ℝ) ≤ 2*C := by exact_mod_cast hcard
  nlinarith [sq_nonneg ((grouped C s cl born g ω).card : ℝ), mul_self_le_mul_self (by positivity) hb]

/-- An entire local contribution depends only on the colors in the group. -/
lemma group_dependsOn (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (g : Finset L) (E : (u v : U) → K u → K v → ℝ) :
    DependsOn (fun ω ↦ edges E (grouped C s cl born g ω) ω)
      {u | u ∈ s ∧ cl u ∈ g} := by
  classical
  intro ω₁ ω₂ hω
  have hL : ∀ l ∈ g, live s cl born l ω₁ = live s cl born l ω₂ := by
    intro l hl
    ext u
    by_cases h : u ∈ s ∧ cl u=l
    · have hz := hω u ⟨h.1,h.2 ▸ hl⟩
      simp [mem_live, h.1, h.2, hz]
    · by_cases hus : u ∈ s
      · have hn : cl u ≠ l := fun h' ↦ h ⟨hus,h'⟩
        simp [hn]
      · simp [hus]
  have hG : grouped C s cl born g ω₁ = grouped C s cl born g ω₂ := by
    unfold grouped
    exact biUnion_congr rfl fun l hl ↦ by simp [kept, hL l hl]
  dsimp only
  rw [hG]
  refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ ?_
  have hu' := mem_filter.mp (grouped_subset C s cl born g ω₂ hu)
  have hv' := mem_filter.mp (grouped_subset C s cl born g ω₂ hv)
  rw [hω u hu', hω v hv']

end Sets

section Orbits
variable {U L : Type*} [DecidableEq L]

/-- A two-point orbit; it may be a singleton. -/
def pair (τ : L → L) (l : L) : Finset L := {l, τ l}

lemma pair_card (τ : L → L) (l : L) : (pair τ l).card ≤ 2 := card_le_two

lemma pair_eq_of_mem {τ : L → L} (hs : Function.Involutive τ) {i j : L} (hj : j ∈ pair τ i) :
    pair τ j = pair τ i := by
  rcases mem_insert.mp hj with he|h
  · rw [he]
  · rw [mem_singleton.mp h]; simp [pair,hs i,pair_comm]

lemma pair_disjoint {τ : L → L} (hs : Function.Involutive τ) {i j : L}
    (hne : pair τ i ≠ pair τ j) : Disjoint (pair τ i) (pair τ j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((pair_eq_of_mem hs hx).symm.trans (pair_eq_of_mem hs hy))

/-- The constrained unordered blocks, including each pair only once. -/
def orbits (τ : L → L) (s : Finset U) (cl : U → L) : Finset (Finset L) :=
  s.image fun u ↦ pair τ (cl u)

lemma orbits_disjoint (τ : L → L) (hs : Function.Involutive τ) (s : Finset U) (cl : U → L) :
    (orbits τ s cl : Set (Finset L)).PairwiseDisjoint id := by
  intro g hg k hk hne
  obtain ⟨u,_,rfl⟩ := mem_image.mp hg
  obtain ⟨v,_,rfl⟩ := mem_image.mp hk
  exact pair_disjoint hs hne

end Orbits
section Sum
variable {U L : Type*} [DecidableEq L] {K : U → Type*}

/-- Recombine all ordered pair sums on distinct unordered class orbits. -/
lemma sum_uncapped (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (τ : L → L) (hτ : Function.Involutive τ) (E : (u v : U) → K u → K v → ℝ)
    (hE : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u)) (ω : (u : U) → K u) :
    (∑ g ∈ orbits τ s cl, edges E (uncapped s cl born g ω) ω) =
        edges E (open Classical in s.filter (fun u ↦ born u (ω u))) ω := by
  classical
  let a := s.filter (fun u ↦ born u (ω u))
  let k u := pair τ (cl u)
  have hm : ∀ u ∈ a, k u ∈ orbits τ s cl := fun u hu ↦ mem_image_of_mem _ (mem_filter.mp hu).1
  change _ = edges E a ω
  unfold edges
  rw [← sum_fiberwise_of_maps_to (g := k) hm (fun u ↦ ∑ v ∈ a, E u v (ω u) (ω v))]
  refine sum_congr rfl fun g hg ↦ ?_
  have hu : uncapped s cl born g ω = a.filter (fun u ↦ k u=g) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
    ext u
    simp only [uncapped, mem_filter, a]
    constructor
    · rintro ⟨hu, h, hb⟩
      exact ⟨⟨hu,hb⟩, pair_eq_of_mem hτ h⟩
    · rintro ⟨⟨hu,hb⟩, he⟩
      have h : cl u ∈ k u := mem_insert_self _ _
      exact ⟨hu, he ▸ h, hb⟩
  rw [hu]
  exact sum_congr rfl fun u huf ↦ sum_filter_of_ne fun v _ hev ↦ by
    have he := hE u v (ω u) (ω v) hev
    exact (pair_eq_of_mem hτ (by rw [he]; exact mem_insert_of_mem (mem_singleton_self _) : cl v ∈ k u)).trans (mem_filter.mp huf).2

end Sum

section Indep
variable {U J : Type*} {K : U → Type*}
    [∀ i, MeasurableSpace (K i)] [∀ i, MeasurableSingletonClass (K i)] [∀ i, Finite (K i)]

/-- Disjoint finite supports give independent observations on a product of finite spaces.
The full universe of contexts may be infinite. -/
lemma indep_of_support (p : (u : U) → Measure (K u)) [∀ i, IsProbabilityMeasure (p i)]
    (supp : J → Finset U) (hs : Pairwise fun j k ↦ Disjoint (supp j) (supp k))
    (F : J → ((i : U) → K i) → ℝ) (hF : ∀ j, DependsOn (F j) ↑(supp j)) :
    iIndepFun F (Measure.infinitePi p) := by
  classical
  let κ (j : J) := ↥(supp j)
  let ix (j) (x : κ j) : U := x.val
  have hinj : Function.Injective fun x : Sigma κ ↦ ix x.1 x.2 := by
    rintro ⟨j,v⟩ ⟨k,w⟩ h
    change v.val = w.val at h
    by_cases hjk : j=k
    · subst k; exact congrArg (Sigma.mk j) (Subtype.ext h)
    · exact False.elim <| Finset.disjoint_left.mp (hs hjk) v.property (h ▸ w.property)
  have hd : iIndepFun (fun j (ω : (i : U) → K i) (a : κ j) ↦ ω (ix j a)) (Measure.infinitePi p) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    have hh := Measure.infinitePi_map_piCurry (fun j a ↦ p (ix j a))
    rw [← Measure.map_infinitePi_infinitePi_of_inj (P := p) hinj] at hh
    rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable (by fun_prop)] at hh
    apply hh.trans; congr 1; funext j
    apply Eq.symm; apply Measure.map_infinitePi_infinitePi_of_inj
    exact Subtype.val_injective
  choose G hG using fun j ↦ dependsOn_iff_exists_comp.mp (hF j)
  rw [funext hG]
  convert! hd.comp G (fun j ↦ measurable_of_finite _) using 1

lemma measurable_of_support {s : Finset U} {F : ((i : U) → K i) → ℝ} (hF : DependsOn F ↑s) :
    Measurable F := by
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hF
  have h : Measurable g := measurable_of_finite _
  exact h.comp (by fun_prop)

end Indep
section Groups
variable {U L : Type*} [DecidableEq L] {K : U → Type*}
  [∀ i, MeasurableSpace (K i)] [∀ i, MeasurableSingletonClass (K i)] [∀ i, Finite (K i)]

/-- The clipped sums on the involution orbits are independent, even when the edge
observations on a single orbit use the same variable more than once. -/
theorem indep_orbit_sums (p : (u : U) → Measure (K u)) [∀ i, IsProbabilityMeasure (p i)]
    (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (τ : L → L) (hτ : Function.Involutive τ) (E : (u v : U) → K u → K v → ℝ) :
    iIndepFun (fun (g : ↥(orbits τ s cl)) ω ↦ edges E (grouped C s cl born g.val ω) ω)
      (Measure.infinitePi p) := by
  classical
  let supp (g : ↥(orbits τ s cl)) := s.filter (fun u ↦ cl u ∈ g.val)
  apply indep_of_support p supp
  · intro g k hne
    apply Finset.disjoint_left.mpr
    intro u hu₁ hu₂
    have hdis := orbits_disjoint τ hτ s cl g.property k.property (fun h ↦ hne (Subtype.ext h))
    exact Finset.disjoint_left.mp hdis (mem_filter.mp hu₁).2 (mem_filter.mp hu₂).2
  · intro g
    simpa only [supp,coe_filter] using group_dependsOn C s cl born g.val E

end Groups

section Probability
variable {U L : Type*} {K : U → Type*} [∀ i, MeasurableSpace (K i)]

/-- Falling-factorial moment / witness bound for the number of active vertices in any
prescribed set `a`. The law of a vertex may be arbitrary and different at each vertex. -/
theorem occupancy (p : (i : U) → Measure (K i)) [∀ i, IsProbabilityMeasure (p i)]
    (A : ∀ i, Set (K i)) (hm : ∀ i, MeasurableSet (A i)) (a : Finset U) (r : ℕ) :
    (Measure.infinitePi p) {ω | r ≤ (open Classical in a.filter (fun u ↦ ω u ∈ A u)).card} ≤
       (∑ u ∈ a, p u (A u)) ^ r := by
  classical
  let hit (f : Fin r → ↥a) : Set ((u : U) → K u) := ((univ.image fun i ↦ (f i).val) : Set U).pi A
  let good (f : Fin r → ↥a) : Set ((u : U) → K u) := if Function.Injective f then hit f else ∅
  have hp (f : Fin r → ↥a) : (Measure.infinitePi p) (good f) ≤ ∏ i, p (f i).val (A (f i).val) := by
    by_cases hf : Function.Injective f
    · simp only [good, hf, ↓reduceIte, hit]
      rw [Measure.infinitePi_pi p (fun i _ ↦ hm i), prod_image]
      exact (Subtype.val_injective.comp hf).injOn
    · simp [good,hf]
  calc
    _ ≤ (Measure.infinitePi p) (⋃ f, good f) := by
      apply measure_mono
      intro ω h
      obtain ⟨b,hba,hbr⟩ := exists_subset_card_eq (show r ≤ (a.filter (fun u ↦ ω u ∈ A u)).card from h)
      let e := (b.equivFinOfCardEq hbr).symm
      let f (i : Fin r) : ↥a := ⟨(e i).val, (mem_filter.mp (hba (e i).property)).1⟩
      have hf : Function.Injective f := fun i j he ↦ e.injective (Subtype.ext (congrArg (fun x : ↥a ↦ x.val) he))
      refine Set.mem_iUnion.mpr ⟨f,?_⟩
      simp only [good, hf, ↓reduceIte]
      rintro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp (hba (e i).property)).2
    _ ≤ ∑ f, (Measure.infinitePi p) (good f) := by simpa [tsum_fintype] using measure_iUnion_le good
    _ ≤ ∑ f : Fin r → ↥a, ∏ i, p (f i).val (A (f i).val) := sum_le_sum fun f _ ↦ hp f
    _ = _ := by rw [← Fintype.prod_sum (fun (_ : Fin r) (u : ↥a) ↦ p u.val (A u.val))]; simp [sum_attach _ fun u ↦ p u (A u)]

/-- Joint probability of overflow on an arbitrary finite family of vertex classes. -/
theorem any_overflow (p : (i : U) → Measure (K i)) [∀ i, IsProbabilityMeasure (p i)]
    (s : Finset U) (cl : U → L) (A : ∀ i, Set (K i)) (hm : ∀ i, MeasurableSet (A i))
    (ls : Finset L) (r : ℕ) (lam : ℝ≥0∞)
    (hl : ∀ l ∈ ls, (open Classical in ∑ u ∈ s with cl u=l, p u (A u)) ≤ lam) :
    (Measure.infinitePi p) {ω | ∃ l ∈ ls, r ≤ (live s cl (fun u x ↦ x ∈ A u) l ω).card} ≤
      ls.card * lam^r := by
  classical
  let B l := {ω | r ≤ (live s cl (fun u x ↦ x ∈ A u) l ω).card}
  calc
    _ ≤ (Measure.infinitePi p) (⋃ l ∈ ls, B l) := by
      apply measure_mono
      rintro ω ⟨l,hl,h⟩; exact Set.mem_iUnion₂.mpr ⟨l,hl,h⟩
    _ ≤ ∑ l ∈ ls, (Measure.infinitePi p) (B l) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ ls, lam^r := by
      apply sum_le_sum; intro l hl'
      have h := (occupancy p A hm (s.filter (fun u ↦ cl u=l)) r).trans (pow_le_pow_left' (hl l hl') r)
      simpa [B,live,filter_filter] using h
    _ = _ := by simp

end Probability
section Integral
open Set
variable {Ω : Type*} [MeasurableSpace Ω]

/-- If two bounded nonnegative quantities agree outside a rare global clipping event,
the price in expected value is at most the event's probability times the bound. -/
lemma integral_loss (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ) (B : Set Ω)
    (hB : MeasurableSet B) {W : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfW : ∀ ω, f ω ∈ Icc 0 W) (hgW : ∀ ω, g ω ∈ Icc 0 W)
    (hfg : ∀ ω ∉ B, f ω = g ω) :
    |(∫ ω, f ω ∂μ) - (∫ ω, g ω ∂μ)| ≤ W * μ.real B := by
  have hfI : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable W
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_of_nonneg (hfW ω).1] using (hfW ω).2)
  have hgI : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable W
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_of_nonneg (hgW ω).1] using (hgW ω).2)
  rw [← integral_sub hfI hgI, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ ω, B.indicator (fun _ ↦ W) ω ∂μ := by
      apply integral_mono (hfI.sub hgI).norm ((integrable_const _).indicator hB)
      intro ω
      change ‖f ω - g ω‖ ≤ B.indicator (fun _ ↦ W) ω
      by_cases h : ω ∈ B
      · rw [indicator_of_mem h, Real.norm_eq_abs]
        exact abs_sub_le_iff.mpr ⟨by linarith [(hfW ω).2,(hgW ω).1], by linarith [(hfW ω).1,(hgW ω).2]⟩
      · rw [indicator_of_notMem h, hfg ω h, sub_self, norm_zero]
    _ = _ := by simp [integral_indicator_const _ hB, mul_comm]

end Integral

/-- Complementary residue classes pair under subtraction modulo the modulus. There
are at most two classes in which the endpoints may coincide. -/
lemma fixed_fin_sub_le_two {m : ℕ} (n : Fin m) :
    (univ.filter (fun x : Fin m ↦ n-x=x)).card ≤ 2 := by
  let a : Fin m := ⟨n.val/2, by have := n.isLt; omega⟩
  let b : Fin m := ⟨(n.val+m)/2, by have := n.isLt; omega⟩
  apply (card_le_card (t := {a,b}) ?_).trans card_le_two
  intro x hx
  have he := congrArg Fin.val (mem_filter.mp hx).2
  have hn := n.isLt
  have hxs := x.isLt
  simp only [mem_insert, mem_singleton]
  by_cases h : x.val ≤ n.val
  · left; apply Fin.ext
    rw [Fin.sub_val_of_le h] at he
    dsimp [a]; omega
  · right; apply Fin.ext
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)] at he
    dsimp [b]; omega

end Erdos66.Clip
