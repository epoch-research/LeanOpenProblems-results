import FormalConjecturesUtil

/-! # Coordinate-projection interiors and countable real parameter fields

A finite sign dictionary obtained by quantifier elimination is enough to detect
full real dimension by the existence of an algebraically independent point.
No smoothness, algebraic irreducibility, or algebraically closed coefficients are needed.
-/
namespace Erdos1083.RealRank
open MvPolynomial Set Filter Algebra
open scoped Topology
noncomputable section
variable {ι K : Type*} [Field K] [Algebra K ℝ]

lemma continuous_test (p : MvPolynomial ι K) : Continuous fun z : ι → ℝ ↦ aeval z p := by
  simpa only [aeval_def,eval_map] using (MvPolynomial.map (algebraMap K ℝ) p).continuous_eval

/-- A nonzero real-coefficient polynomial cannot vanish on any open box. -/
theorem dense_test [Fintype ι] (p : MvPolynomial ι K) (hp : p ≠ 0) :
    Dense {x : ι → ℝ | aeval x p ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hU x hx
  rw [ball_pi _ hr] at hb
  by_contra! hn
  apply hp
  apply MvPolynomial.map_injective (algebraMap K ℝ) (algebraMap K ℝ).injective
  rw [map_zero]
  apply MvPolynomial.funext_set (fun i ↦ Metric.ball (x i) r)
    (fun i ↦ infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hr))
  intro y hy
  rw [map_zero,eval_map]
  change aeval y p = 0
  by_contra hne
  apply (Set.not_nonempty_iff_eq_empty.mpr hn)
  exact ⟨y,hb hy,hne⟩

/-- All real open subsets have generic real points over any countable coefficient field. -/
theorem dense_independent [Fintype ι] [Countable K] : Dense {x : ι → ℝ | AlgebraicIndependent K x} := by
  have : Countable (MvPolynomial ι K) := AddMonoidAlgebra.coeff_injective.countable
  let V := {p : MvPolynomial ι K // p ≠ 0}
  let A (p : V) := {x : ι → ℝ | aeval x p.val ≠ 0}
  have : Countable V := inferInstanceAs (Countable {p : MvPolynomial ι K // p ≠ 0})
  have h := dense_iInter_of_isOpen (f := A) (fun p ↦ isOpen_ne_fun (continuous_test p.val) continuous_const)
    (fun p ↦ dense_test p.val p.property)
  apply h.mono
  intro x hx
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  exact Set.mem_iInter.mp hx (⟨p,hne⟩ : V) hp

theorem exists_independent [Fintype ι] [Countable K] {S : Set (ι → ℝ)}
    (hi : (interior S).Nonempty) : ∃ x ∈ S, AlgebraicIndependent K x := by
  obtain ⟨x,hx,hp⟩ := (dense_independent (ι := ι) (K := K)).inter_open_nonempty _ isOpen_interior hi
  exact ⟨x,interior_subset hx,hp⟩

/-- A QE certificate that membership is determined by signs of finitely many polynomials. -/
def Dict (S : Set (ι → ℝ)) (T : Finset (MvPolynomial ι K)) : Prop :=
  ∀ x ∈ S, ∀ y, (∀ p ∈ T, SignType.sign (aeval x p) = SignType.sign (aeval y p)) → y ∈ S

/-- At a point avoiding all nonzero dictionary equations, signs (including those of zero
polynomials) persist on a neighborhood. -/
theorem mem_interior_of_nv {S : Set (ι → ℝ)} {T : Finset (MvPolynomial ι K)}
    (hs : Dict S T) {x : ι → ℝ} (hx : x ∈ S) (h : ∀ p ∈ T, p ≠ 0 → aeval x p ≠ 0) :
    x ∈ interior S := by
  have hp (p : MvPolynomial ι K) (hm : p∈T) :
      ∀ᶠ y in 𝓝 x, SignType.sign (aeval x p) = SignType.sign (aeval y p) := by
    by_cases he : p=0
    · simp [he]
    rcases (h p hm he).lt_or_gt with hh|hh
    · filter_upwards [(continuous_test p).continuousAt.eventually_lt continuousAt_const hh] with _ hy
      rw [sign_neg hh,sign_neg hy]
    · filter_upwards [continuousAt_const.eventually_lt (continuous_test p).continuousAt hh] with _ hy
      rw [sign_pos hh,sign_pos hy]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(T.eventually_all).mpr hp] with y hy
  exact hs x hx y hy

theorem interior_iff_independent [Fintype ι] [Countable K] {S : Set (ι → ℝ)}
    {T : Finset (MvPolynomial ι K)} (hs : Dict S T) :
    (interior S).Nonempty ↔ ∃ x ∈ S, AlgebraicIndependent K x := by
  refine ⟨exists_independent,?_⟩
  rintro ⟨x,hx,hi⟩
  exact ⟨x,mem_interior_of_nv hs hx (fun p _ hp hh ↦ hp (hi.eq_zero_of_aeval_eq_zero p hh))⟩

/-- Product certificate: the bound precedes every specialization of the coefficients. -/
theorem vanisher {S : Set (ι → ℝ)} {T : Finset (MvPolynomial ι K)} (hs : Dict S T)
    (hi : ¬(interior S).Nonempty) {D : ℕ} (hd : ∀ p ∈ T, p.totalDegree ≤ D) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ p.totalDegree ≤ T.card * D ∧ ∀ x ∈ S, aeval x p = 0 := by
  classical
  let U := T.filter (· ≠ 0)
  let p := ∏ q ∈ U, q
  have hne : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hdeg := (MvPolynomial.totalDegree_finsetProd U id).trans <|
    Finset.sum_le_sum (g := fun _ ↦ D) (fun q hq ↦ hd q (Finset.mem_filter.mp hq).1)
  simp only [Finset.sum_const,smul_eq_mul] at hdeg
  refine ⟨p,hne,hdeg.trans (Nat.mul_le_mul_right _ (Finset.card_filter_le ..)),?_⟩
  intro x hx
  by_contra hn
  apply hi ⟨x,mem_interior_of_nv hs hx ?_⟩
  intro q hq hne'
  change aeval x (∏ q ∈ U, q) ≠ 0 at hn
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  exact hn q (Finset.mem_filter.mpr ⟨hq,hne'⟩)

section Projections
variable [Fintype ι]

/-- The (usual coordinate) projection, for any list of slots. -/
def project {J : Type*} (f : J → ι) (S : Set (ι → ℝ)) : Set (J → ℝ) :=
  (fun x ↦ x ∘ f) '' S

def OpenProjection (S : Set (ι → ℝ)) (J : Finset ι) : Prop :=
  (interior (project (fun i : J ↦ (i : ι)) S)).Nonempty

/-- Wall progress counts the *whole list* of open projections, not only their largest
size. It strictly decreases even for reducible supports with ubiquitous ties. -/
def active (S : Set (ι → ℝ)) : Finset (Finset ι) := by
  classical exact Finset.univ.filter (OpenProjection S)

@[simp] lemma mem_active {S : Set (ι → ℝ)} {J : Finset ι} : J ∈ active S ↔ OpenProjection S J := by
  classical simp [active]

lemma active_mono {S V : Set (ι → ℝ)} (h : V ⊆ S) : active V ⊆ active S := by
  intro J hJ
  rw [mem_active] at hJ ⊢
  exact hJ.mono (interior_mono (Set.image_mono h))

/-- A nonzero partition equation chosen on an ACTIVE projection strictly
reduces the potential in every wall child, independent of the coefficients. -/
theorem gate_progress {S V : Set (ι → ℝ)} {J : Finset ι} (hV : V ⊆ S) (hJ : J ∈ active S)
    {p : MvPolynomial J ℝ} (hp : p ≠ 0) (hzero : ∀ x ∈ V, eval (fun i : J ↦ x i) p=0) :
    (active V).card < (active S).card := by
  apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset (active_mono hV)).mpr ⟨J,hJ,?_⟩)
  intro h'
  obtain ⟨a,hm,hh⟩ := (dense_test (K := ℝ) p hp).inter_open_nonempty _ isOpen_interior (mem_active.mp h')
  obtain ⟨x,hx,rfl⟩ := interior_subset hm
  exact hh (hzero x hx)

theorem depth_bound (S : Set (ι → ℝ)) : (active S).card ≤ 2^(Fintype.card ι) := by
  simpa using Finset.card_le_univ (active S)

end Projections
end
end Erdos1083.RealRank
