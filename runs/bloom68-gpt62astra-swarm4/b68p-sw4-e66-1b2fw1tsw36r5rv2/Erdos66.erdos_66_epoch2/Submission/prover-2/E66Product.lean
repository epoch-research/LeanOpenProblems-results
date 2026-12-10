import FormalConjecturesUtil

/-!
# Independent queries on disjoint coordinates

`iIndepFun_pi_of_dependsOn` gives mutual independence on a finite product of probability
spaces. A query may have any measurable codomain; its support need not be minimal, nonempty,
or of any fixed cardinality. `iIndepFun_pi_restrict` is the version for explicit functions
of coordinate restrictions. The underlying `infinitePi` results even allow infinite blocks.

`bernoulliPi p` is the law of independent `Bool` labels with possibly different success
probabilities. `matching_bernoulli` gives both independence of the real-valued two-key
queries and their individual expectations. No bias is required to be strictly between 0 and 1.

Separately, `exists_set_of_satisfiable_prefixes` uses compactness of the Boolean sequence
space to pass from possibly incompatible finite witnesses to a single set of naturals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory

namespace E66Product

section Coordinates

open MeasureTheory.Measure

variable {ι E : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Restricting an independent product to each of a family of pairwise disjoint coordinate
sets gives mutually independent random vectors. The sets need not cover the coordinates. -/
theorem iIndepFun_infinitePi_domRestrict (K : E → Set ι)
    (hK : Pairwise (fun e f ↦ Disjoint (K e) (K f))) :
    iIndepFun (fun e ↦ (K e).domRestrict (π := Ω)) (infinitePi μ) := by
  -- Flatten the blocks. Disjointness makes the map from slots to original keys injective.
  let key : (Σ e, K e) → ι := fun q ↦ q.2.1
  have hkey : Function.Injective key :=
    Subtype.val_injective.comp (Set.sigmaToiUnion_injective K hK)
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun e ↦ (K e).measurable_restrict)).2
  change (infinitePi μ).map ((MeasurableEquiv.piCurry (fun e (j : K e) ↦ Ω j)) ∘
    (fun (ω : ∀ i, Ω i) q ↦ ω (key q))) = _
  rw [← map_map (by fun_prop) (by fun_prop), map_infinitePi_infinitePi_of_inj hkey,
    infinitePi_map_piCurry (fun e (j : K e) ↦ μ j)]
  congrm infinitePi fun e ↦ ?_
  exact (map_infinitePi_infinitePi_of_inj (P := μ) (f := fun j : K e ↦ j.1)
    Subtype.val_injective).symm

variable {β : E → Type*} [∀ e, MeasurableSpace (β e)] {X : (e : E) → (∀ i, Ω i) → β e}

/-- Measurable queries determined by disjoint blocks are independent under `infinitePi`.
`DependsOn (X e) (K e)` only asks that inputs agreeing on `K e` give equal outputs. -/
theorem iIndepFun_infinitePi_of_dependsOn (K : E → Set ι)
    (hK : Pairwise (fun e f ↦ Disjoint (K e) (K f))) (hm : ∀ e, Measurable (X e))
    (hdep : ∀ e, DependsOn (X e) (K e)) : iIndepFun X (infinitePi μ) := by
  classical
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure (infinitePi μ)
  -- Fill the unused coordinates with a fixed point to get a *measurable* factorization.
  let fill (e : E) (x : (j : K e) → Ω j) (i : ι) : Ω i :=
    if hi : i ∈ K e then x ⟨i, hi⟩ else a i
  have hfill (e : E) : Measurable (fill e) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ K e
    · simpa only [fill, dif_pos hi] using (measurable_pi_apply (X := fun j : K e ↦ Ω j) ⟨i, hi⟩)
    · simpa only [fill, dif_neg hi] using (measurable_const (a := a i))
  apply ((iIndepFun_infinitePi_domRestrict μ K hK).comp (fun e ↦ X e ∘ fill e)
    (fun e ↦ (hm e).comp (hfill e))).congr
  exact fun e ↦ Filter.Eventually.of_forall fun ω ↦ hdep e fun i hi ↦ by simp [fill, hi]

/-- Finite-coordinate-product version for measurable functions of explicit finite restrictions. -/
theorem iIndepFun_pi_restrict [Fintype ι] (K : E → Finset ι)
    (hK : Pairwise (fun e f ↦ Disjoint (K e) (K f)))
    (g : (e : E) → ((j : K e) → Ω j) → β e) (hg : ∀ e, Measurable (g e)) :
    iIndepFun (fun e ↦ g e ∘ (K e).restrict) (Measure.pi μ) := by
  rw [← infinitePi_eq_pi]
  exact (iIndepFun_infinitePi_domRestrict μ (fun e ↦ (K e : Set ι))
    (fun _ _ hef ↦ Finset.disjoint_coe.2 (hK hef))).comp g hg

/-- On a finite product of probability spaces, measurable functions depending on pairwise
disjoint finite sets of coordinates are mutually independent. No `Fintype E` is needed. -/
theorem iIndepFun_pi_of_dependsOn [Fintype ι] (K : E → Finset ι)
    (hK : Pairwise (fun e f ↦ Disjoint (K e) (K f))) (hm : ∀ e, Measurable (X e))
    (hdep : ∀ e, DependsOn (X e) (K e)) : iIndepFun X (Measure.pi μ) := by
  rw [← infinitePi_eq_pi]
  exact iIndepFun_infinitePi_of_dependsOn μ (fun e ↦ (K e : Set ι))
    (fun _ _ hef ↦ Finset.disjoint_coe.2 (hK hef)) hm hdep

end Coordinates

section Bernoulli

variable {ι E : Type*}

/-- Independent Boolean labels; key `i` is `true` with probability `p i`. -/
abbrev bernoulliPi [Fintype ι] (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.pi (fun i ↦ bernoulliMeasure true false (p i))

/-- Read key `i` as `0` or `1` in `ℝ`. -/
def keyBit (i : ι) (ω : ι → Bool) : ℝ := (ω i).toNat

@[fun_prop] theorem measurable_keyBit (i : ι) : Measurable (keyBit i) :=
  (measurable_from_top (f := fun b : Bool ↦ (b.toNat : ℝ))).comp (measurable_pi_apply i)

/-- The query succeeds exactly when both endpoint labels are `true`. -/
def keyQuery (u v : ι) (ω : ι → Bool) : ℝ := keyBit u ω * keyBit v ω

@[fun_prop] theorem measurable_keyQuery (u v : ι) : Measurable (keyQuery u v) :=
  (measurable_keyBit u).mul (measurable_keyBit v)

theorem keyQuery_mem_Icc (u v : ι) (ω : ι → Bool) : keyQuery u v ω ∈ Set.Icc 0 1 := by
  unfold keyQuery keyBit
  cases ω u <;> cases ω v <;> norm_num

variable [Fintype ι] (p : ι → unitInterval)

theorem iIndepFun_keyBit : iIndepFun (keyBit (ι := ι)) (bernoulliPi p) :=
  iIndepFun_pi (X := fun _ (b : Bool) ↦ (b.toNat : ℝ)) (fun _ ↦ measurable_from_top.aemeasurable)

theorem integral_keyBit (i : ι) : (∫ ω, keyBit i ω ∂bernoulliPi p) = (p i : ℝ) := by
  let f (b : Bool) : ℝ := b.toNat
  calc
    _ = ∫ b, f b ∂bernoulliMeasure true false (p i) :=
      integral_comp_eval (μ := fun j ↦ bernoulliMeasure true false (p j)) (i := i)
        (f := f) measurable_from_top.aestronglyMeasurable
    _ = _ := by simp [integral_bernoulliMeasure, f]

/-- Endpoints must be distinct for the product-of-biases formula, but biases may coincide. -/
theorem integral_keyQuery {u v : ι} (huv : u ≠ v) :
    (∫ ω, keyQuery u v ω ∂bernoulliPi p) = (p u : ℝ) * (p v : ℝ) := by
  unfold keyQuery
  rw [((iIndepFun_keyBit p).indepFun huv).integral_fun_mul_eq_mul_integral
      (measurable_keyBit _).aestronglyMeasurable (measurable_keyBit _).aestronglyMeasurable,
    integral_keyBit, integral_keyBit]

/-- Independence of the two-key queries needs only disjointness *between* edges. -/
theorem iIndepFun_keyQuery [DecidableEq ι] (u v : E → ι)
    (hK : Pairwise (fun e f ↦ Disjoint ({u e, v e} : Finset ι) {u f, v f})) :
    iIndepFun (fun e ↦ keyQuery (u e) (v e)) (bernoulliPi p) := by
  apply iIndepFun_pi_of_dependsOn _ (fun e ↦ {u e, v e}) hK (fun e ↦ measurable_keyQuery _ _)
  intro e x y hxy
  have hu := hxy (u e) (by simp)
  have hv := hxy (v e) (by simp)
  simp only [keyQuery, keyBit, hu, hv]

/-- A matching of two-key Bernoulli queries has independent scores of means `p (u e) * p (v e)`.
The edge type can for example be the subtype of a selected matching in a larger edge set. -/
theorem matching_bernoulli [DecidableEq ι] (u v : E → ι) (hne : ∀ e, u e ≠ v e)
    (hK : Pairwise (fun e f ↦ Disjoint ({u e, v e} : Finset ι) {u f, v f})) :
    iIndepFun (fun e ↦ keyQuery (u e) (v e)) (bernoulliPi p) ∧
      ∀ e, (∫ ω, keyQuery (u e) (v e) ω ∂bernoulliPi p) = (p (u e) : ℝ) * (p (v e) : ℝ) :=
  ⟨iIndepFun_keyQuery p u v hK, fun e ↦ integral_keyQuery p (hne e)⟩

/-- Expected weighted count of successes. Disjointness between edges is not needed for
this identity; it is used only for independence (e.g. in a concentration bound). -/
theorem integral_weighted_sum_keyQuery (u v : E → ι) (w : E → ℝ) (s : Finset E)
    (hne : ∀ e ∈ s, u e ≠ v e) :
    (∫ ω, ∑ e ∈ s, w e * keyQuery (u e) (v e) ω ∂bernoulliPi p) =
      ∑ e ∈ s, w e * ((p (u e) : ℝ) * (p (v e) : ℝ)) := by
  have hi (e : E) : Integrable (keyQuery (u e) (v e)) (bernoulliPi p) :=
    .of_mem_Icc 0 1 (measurable_keyQuery _ _).aemeasurable
      (Filter.Eventually.of_forall (keyQuery_mem_Icc _ _))
  rw [integral_finsetSum s (fun e _ ↦ (hi e).const_mul (w e))]
  apply Finset.sum_congr rfl
  intro e he
  rw [integral_const_mul, integral_keyQuery p (hne e he)]

end Bernoulli

section Compactness

/-- Boolean compactness: constraints on a set, each determined by a finite set of membership
queries, have a common solution if every finite subfamily has a common solution. -/
theorem exists_set_of_finite_satisfiable {ι E : Type*} (K : E → Finset ι) (P : E → Set ι → Prop)
    (hlocal : ∀ e A B, (∀ i ∈ K e, i ∈ A ↔ i ∈ B) → (P e A ↔ P e B))
    (hsat : ∀ s : Finset E, ∃ A, ∀ e ∈ s, P e A) : ∃ A, ∀ e, P e A := by
  let C (e : E) : Set (ι → Bool) := {x | P e (x ⁻¹' {true})}
  -- Each constraint is the preimage of a subset of a finite discrete cube.
  have hclosed (e : E) : IsClosed (C e) := by
    have hd : DependsOn (fun x : ι → Bool ↦ P e (x ⁻¹' {true})) (K e) := by
      intro x y hxy
      apply propext
      apply hlocal
      intro i hi
      change x i = true ↔ y i = true
      rw [hxy i hi]
    obtain ⟨g, hg⟩ := dependsOn_iff_exists_comp.mp hd
    change IsClosed {x : ι → Bool | P e (x ⁻¹' {true})}
    rw [hg]
    exact (isClosed_discrete {y | g y}).preimage (K e).continuous_restrict
  have hfinite (s : Finset E) : (⋂ e ∈ s, C e).Nonempty := by
    obtain ⟨A, hA⟩ := hsat s
    refine ⟨A.boolIndicator, Set.mem_iInter₂.2 fun e he ↦ ?_⟩
    change P e (A.boolIndicator ⁻¹' {true})
    simpa only [A.preimage_boolIndicator_true] using hA e he
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hclosed hfinite
  exact ⟨x ⁻¹' {true}, (Set.mem_iInter (s := C) (x := x)).1 hx⟩

/-- `P n A` reads only the first `n+1` bits of `A`. If every prefix of constraints is
simultaneously satisfiable, one set satisfies all of them. No compatibility of the finite
witnesses is assumed. -/
theorem exists_set_of_satisfiable_prefixes (P : ℕ → Set ℕ → Prop)
    (hlocal : ∀ n A B, (∀ k ≤ n, k ∈ A ↔ k ∈ B) → (P n A ↔ P n B))
    (hsat : ∀ N : ℕ, ∃ A, ∀ n ≤ N, P n A) : ∃ A, ∀ n, P n A := by
  apply exists_set_of_finite_satisfiable (fun n ↦ Finset.Iic n) P
  · exact fun n A B h ↦ hlocal n A B fun k hk ↦ h k (Finset.mem_Iic.2 hk)
  · intro s
    obtain ⟨A, hA⟩ := hsat (s.sup id)
    exact ⟨A, fun n hn ↦ hA n (Finset.le_sup (f := id) hn)⟩

end Compactness

end E66Product
