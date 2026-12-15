import Submission.Plane

/-! # Charts and fields of definition of subspaces -/

noncomputable section
namespace Erdos1083
open Module

variable {I J K : Type} [Field K] {F G : Subfield K} {A C : Plane I K}

/-- The coordinate functionals restrict to a spanning family of the dual of `A`.
Taking the dual basis of a subfamily gives the desired normalized basis of `A`. -/
theorem exists_chart [Fintype I] (A : Plane I K) {J : Type} [Fintype J]
    (h : Fintype.card J = finrank K A) : Nonempty (Chart A J) := by
  classical
  let π : I → Dual K A := fun i ↦ (LinearMap.proj i).comp A.subtype
  obtain ⟨T, u, hu, hspan, hind⟩ := exists_linearIndependent' K π
  let := Fintype.ofInjective u hu
  have htop : ⊤ ≤ Submodule.span K (Set.range (π ∘ u)) := by
    rw [hspan]
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have hx0 : x = 0 := Subtype.ext (funext fun i ↦ (Submodule.mem_iInf _).mp hx i)
    rw [hx0]
    exact Submodule.zero_mem _
  let b : Basis T K (Dual K A) := Basis.mk hind htop
  let e : T ≃ J := Fintype.equivOfCardEq (by
    rw [← finrank_eq_card_basis b, Subspace.dual_finrank_eq, h])
  let c : Basis J K A := (b.reindex e).dualBasis.map (evalEquiv K A).symm
  have hc (x : A) (j : J) : c.repr x j = x.val (u (e.symm j)) := by
    simp only [c, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      Basis.dualBasis_repr, Basis.reindex_apply, b, Basis.mk_apply]
    rfl
  refine ⟨⟨u ∘ e.symm, fun i ↦ (c i).val, ?_, fun i ↦ (c i).property, ?_⟩⟩
  · intro i j
    rw [Function.comp_apply, ← hc, Basis.repr_self, Finsupp.single_apply]
  · intro x hx
    have he := congrArg A.subtype (c.sum_repr ⟨x, hx⟩)
    simp only [map_sum, map_smul, hc] at he
    exact he

variable [Fintype J]

theorem Chart.indep (p : Chart A J) : LinearIndependent K p.vec := by
  classical
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf j
  simpa [Finset.sum_apply, p.coeff, mul_ite] using congrFun hf (p.piv j)

theorem Chart.span (p : Chart A J) : Submodule.span K (Set.range p.vec) = A := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact p.mem j
  · intro x hx
    rw [← p.reconstruct x hx]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem Chart.dim (p : Chart A J) : finrank K A = Fintype.card J := by
  rw [← p.span, finrank_span_eq_card p.indep]

/- Descent to a subfield

An `F`-defined subspace is stable under applying any `F`-linear map `K → K`
coordinatewise. For the converse it suffices to project `K` onto `F`: this
preserves the pivot coordinates, hence fixes every vector of a chart.
-/

private def Stable (F : Subfield K) (A : Plane I K) : Prop :=
  ∀ x ∈ A, ∀ f : K →ₗ[F] K, f ∘ x ∈ A

private theorem map_mul_over (f : K →ₗ[F] K) (x : K) {y : K} (hy : y ∈ F) :
    f (x * y) = f x * y := by
  rw [mul_comm x, mul_comm (f x)]
  exact map_smul f (⟨y, hy⟩ : F) x

private theorem DefOver.stable (h : DefOver F A) : Stable F A := by
  intro x hx
  unfold DefOver at h
  refine Submodule.span_induction (p := fun y _ ↦ ∀ f : K →ₗ[F] K, f ∘ y ∈ A)
    ?_ ?_ ?_ ?_ (h.ge hx)
  · intro y hy f
    have he : f ∘ y = f 1 • y := by
      funext i
      change f (y i) = f 1 * y i
      simpa only [one_mul] using map_mul_over f 1 (hy.2 i)
    rw [he]
    exact A.smul_mem _ hy.1
  · intro f
    rw [show f ∘ (0 : I → K) = 0 from funext fun _ ↦ map_zero f]
    exact A.zero_mem
  · intro y z _ _ iy iz f
    rw [show f ∘ (y + z) = f ∘ y + f ∘ z from funext fun _ ↦ map_add f _ _]
    exact A.add_mem (iy f) (iz f)
  · intro c y _ iy f
    exact iy (f.comp (c • LinearMap.id))

private theorem Chart.over_of_stable (p : Chart A J) (h : Stable F A) :
    ∀ j, Over F (p.vec j) := by
  let ι := Algebra.linearMap F K
  obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr F.subtype.injective)
  let f := ι.comp g
  have hf : f 1 = 1 := congrArg ι (LinearMap.congr_fun hg 1)
  intro j
  have hpiv (i : J) : (f ∘ p.vec j) (p.piv i) = p.vec j (p.piv i) := by
    rw [Function.comp_apply, p.coeff]
    split
    · exact hf
    · exact map_zero f
  have he := p.reconstruct _ (h _ (p.mem j) f)
  simp_rw [hpiv] at he
  rw [p.reconstruct _ (p.mem j)] at he
  rw [he]
  exact fun i ↦ (g (p.vec j i)).property

private theorem defOver_of_le (h : A ≤ Submodule.span K {x | x ∈ A ∧ Over F x}) :
    DefOver F A :=
  le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1) h

theorem Chart.def_iff (p : Chart A J) : DefOver F A ↔ ∀ j, Over F (p.vec j) := by
  refine ⟨fun h ↦ p.over_of_stable h.stable, fun h ↦ defOver_of_le ?_⟩
  refine p.span.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨p.mem j, h j⟩

private theorem defOver_of_stable [Fintype I] (h : Stable F A) : DefOver F A := by
  obtain ⟨p⟩ := exists_chart A (Fintype.card_fin _)
  exact p.def_iff.mpr (p.over_of_stable h)

theorem Chart.def_entries [Fintype I] (p : Chart A J) :
    DefOver F A ↔ ∀ z ∈ entries p.vec, z ∈ F := by
  rw [p.def_iff, entries]
  constructor
  · intro h z hz
    obtain ⟨⟨j, i⟩, rfl⟩ := (mem_vals _ _).mp hz
    exact h j i
  · intro h j i
    exact h _ ((mem_vals _ _).mpr ⟨(j, i), rfl⟩)

theorem Chart.defined [Fintype I] (p : Chart A J) (F : Subfield K) :
    DefOver (adj F (entries p.vec)) A :=
  p.def_entries.mpr fun _ hz ↦ mem_adj hz

/- Operations on defined subspaces -/

private theorem DefOver.le_span_over (h : DefOver F A) (hle : F ≤ G) (ha : A ≤ C) :
    A ≤ Submodule.span K {x | x ∈ C ∧ Over G x} := by
  unfold DefOver at h
  exact h.ge.trans (Submodule.span_mono fun _ hx ↦ ⟨ha hx.1, fun i ↦ hle (hx.2 i)⟩)

theorem DefOver.mono (h : DefOver F A) (hle : F ≤ G) : DefOver G A :=
  defOver_of_le (h.le_span_over hle le_rfl)

theorem DefOver.sup (h : DefOver F A) (g : DefOver F C) : DefOver F (A ⊔ C) :=
  defOver_of_le (sup_le (h.le_span_over le_rfl le_sup_left) (g.le_span_over le_rfl le_sup_right))

theorem DefOver.inf [Fintype I] (h : DefOver F A) (g : DefOver F C) : DefOver F (A ⊓ C) :=
  defOver_of_stable fun x hx f ↦ ⟨h.stable x hx.1 f, g.stable x hx.2 f⟩

/-- A linear form over `F` commutes with coordinatewise `F`-linear maps. -/
private theorem map_form_over [Fintype I] (l : (I → K) →ₗ[K] K)
    (hl : ∀ y, Over F y → l y ∈ F) (f : K →ₗ[F] K) (x : I → K) : l (f ∘ x) = f (l x) := by
  classical
  have he (v : I → K) : l v = ∑ i, v i * l (Pi.basisFun K I i) := by
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul]
      using (congrArg l ((Pi.basisFun K I).sum_repr v)).symm
  rw [he, he x, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (map_mul_over f (x i) (hl _ ?_)).symm
  intro j
  rw [Pi.basisFun_apply, Pi.single_apply]
  split <;> simp

theorem DefOver.ann [Fintype I] {B : LinearMap.BilinForm K (I → K)}
    (h : DefOver F A) (hb : BOver F B) : DefOver F (ann B A) := by
  apply defOver_of_stable
  intro x hx f
  rw [mem_ann] at hx ⊢
  change A ≤ LinearMap.ker (B (f ∘ x))
  unfold DefOver at h
  rw [← h]
  apply Submodule.span_le.mpr
  rintro y ⟨hy, hyF⟩
  have he := map_form_over (B.flip y) (fun z hz ↦ hb z y hz hyF) f x
  change B (f ∘ x) y = f (B x y) at he
  rw [hx y hy, map_zero] at he
  exact he

theorem le_hull (F : Subfield K) (A : Plane I K) : A ≤ hull F A :=
  le_sInf fun _ h ↦ h.1

theorem hull_le (h : DefOver F C) (ha : A ≤ C) : hull F A ≤ C :=
  sInf_le (show C ∈ {U : Plane I K | A ≤ U ∧ DefOver F U} from ⟨ha, h⟩)

theorem hull_def [Fintype I] (F : Subfield K) (A : Plane I K) : DefOver F (hull F A) := by
  apply defOver_of_stable
  intro x hx f
  exact Submodule.mem_sInf.mpr fun U hU ↦ hU.2.stable x ((Submodule.mem_sInf.mp hx) U hU) f

end Erdos1083
