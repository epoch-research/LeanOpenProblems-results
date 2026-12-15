import Submission.Orbit

/-! # Specializing two linearly disjoint copies of a plane independently -/

namespace Erdos1083
open Module

variable {K I J : Type} [Field K] [IsAlgClosed K] [Uncountable K] [Fintype I] [Fintype J]
  {F : Subfield K} {σ τ υ : K →+* K} {s : Finset K} {A : Plane I K}

open scoped Classical in
/-- A relation between products of entries in the two copies specializes under any
pair of embeddings over the base. Expand the right factors in a basis over `F`;
linear disjointness forces each resulting coefficient on the left to vanish. -/
theorem Apart.specialize_sum (h : Apart F s (s.image σ)) (hf : Fixes F σ)
    (hτ : Fixes F τ) (hυ : Fixes F υ) {x y : I → K}
    (hx : ∀ i, x i ∈ adj F s) (hy : ∀ i, y i ∈ adj F s)
    (h0 : ∑ i, x i * σ (y i) = 0) : ∑ i, τ (x i) * υ (y i) = 0 := by
  obtain ⟨T, u, hu, hs, hi⟩ := exists_linearIndependent' F y
  let := Fintype.ofInjective u hu
  let b := y ∘ u
  have hmem (j : T) : (σ ∘ b) j ∈ adj F (s.image σ) := by
    simpa only [b, Function.comp_apply, adj_map, FreeLinear.map_fixed hf] using
      (Subfield.map_mem_map σ).mpr (hy (u j))
  have hind : LinearIndependent F (σ ∘ b) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro f hz
    apply Fintype.linearIndependent_iff.mp hi f
    apply σ.injective
    have he (a : F) : σ a = a := hf _ a.2
    simpa only [b, Function.comp_apply, Subfield.smul_def, smul_eq_mul,
      map_sum, map_mul, he, map_zero] using hz
  have hli := FreeLinear.linear h.ct h.mv h.fr.symm hmem hind
  have hspan (i : I) : ∃ c : T → F, ∑ j, c j • b j = y i := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [show b = y ∘ u from rfl, hs]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose c hc using hspan
  let q (j : T) : adj F s := ⟨∑ i, x i * (c i j : K), (adj F s).sum_mem fun i _ ↦
    (adj F s).mul_mem (hx i) (le_adj F s (c i j).2)⟩
  have expand (φ ψ : K →+* K) (hφ : Fixes F φ) (hψ : Fixes F ψ) :
      ∑ i, φ (x i) * ψ (y i) = ∑ j, φ (q j) * ψ (b j) := by
    have he (a : F) : φ a = a := hφ _ a.2
    have he' (a : F) : ψ a = a := hψ _ a.2
    have ey (i : I) : ψ (y i) = ∑ j, (c i j : K) * ψ (b j) := by
      rw [← hc i]
      simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, he']
    simp only [ey, Finset.mul_sum, q, map_sum, map_mul, he, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hq : ∀ j, q j = 0 := by
    apply Fintype.linearIndependent_iff.mp hli q
    exact (expand (RingHom.id K) σ (fun _ _ ↦ rfl) hf).symm.trans h0
  rw [expand _ _ hτ hυ]
  simp [hq]

omit [Fintype I] [IsAlgClosed K] [Uncountable K] in
private theorem chart_send_span (p : Chart A J) (φ : K →+* K) :
    Submodule.span K (Set.range fun i ↦ φ ∘ p.vec i) = send φ A := by
  obtain ⟨q, hq⟩ := p.lift φ
  rw [← hq, q.span]

/- Orthogonality -/

open scoped Classical in
private theorem specialize_bilin {B : LinearMap.BilinForm K (I → K)}
    (h : Apart F s (s.image σ)) (hf : Fixes F σ) (hb : BOver F B)
    (hτ : Fixes F τ) (hυ : Fixes F υ) {x y : I → K}
    (hx : Over (adj F s) x) (hy : Over (adj F s) y) (h0 : B x (σ ∘ y) = 0) :
    B (τ ∘ x) (υ ∘ y) = 0 := by
  let M := LinearMap.BilinForm.toMatrix' B
  have hδ (i : I) : Over F (Pi.single i 1) := by
    intro j
    rw [Pi.single_apply]
    split <;> simp
  have hm (i j : I) : M i j ∈ F := by
    rw [show M = LinearMap.BilinForm.toMatrix' B from rfl, LinearMap.BilinForm.toMatrix'_apply]
    exact hb _ _ (hδ i) (hδ j)
  let u (ij : I × I) := x ij.1 * M ij.1 ij.2
  let v (ij : I × I) := y ij.2
  have expand (φ ψ : K →+* K) (hφ : Fixes F φ) :
      B (φ ∘ x) (ψ ∘ y) = ∑ ij, φ (u ij) * ψ (v ij) := by
    have he (i j : I) : φ (M i j) = M i j := hφ _ (hm i j)
    conv_lhs => rw [← Matrix.toBilin'_toMatrix' B, Matrix.toBilin'_apply]
    rw [Fintype.sum_prod_type]
    simp only [u, v, Function.comp_apply, map_mul, he]
    rfl
  rw [expand _ _ hτ]
  refine h.specialize_sum hf hτ hυ (fun ij ↦ (adj F s).mul_mem (hx ij.1)
    (le_adj F s (hm ij.1 ij.2))) (fun ij ↦ hy ij.2) ?_
  exact (expand (RingHom.id K) σ (fun _ _ ↦ rfl)).symm.trans h0

open scoped Classical in
/-- Orthogonality of the two independent copies implies orthogonality of
any two members of the orbit, even if they coincide. -/
theorem uniform_perp {B : LinearMap.BilinForm K (I → K)} (p : Chart A J)
    (hf : Fixes F σ) (hb : BOver F B)
    (h : Apart F (entries p.vec) ((entries p.vec).image σ)) (hp : Perp B A (send σ A)) :
    ∀ τ υ, Fixes F τ → Fixes F υ → Perp B (send τ A) (send υ A) := by
  intro τ υ hτ hυ
  have ho := p.def_iff.mp (p.defined F)
  change send τ A ≤ ann B (send υ A)
  rw [← chart_send_span p τ, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  change send υ A ≤ LinearMap.ker (B (τ ∘ p.vec i))
  rw [← chart_send_span p υ, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact specialize_bilin h hf hb hτ hυ (ho i) (ho j)
    (hp _ (p.mem i) _ (send_mem σ (p.mem j)))

/- Upper bounds on dimension -/

/-- Keeping separate factors for the two copies makes each determinant term
another product of the same kind. -/
private def mixedRows (x y : J → I → K) (φ ψ : K →+* K) : J → I → K :=
  fun i j ↦ φ (x i j) * ψ (y i j)

open scoped Classical in
private theorem specialize_det (h : Apart F s (s.image σ)) (hf : Fixes F σ)
    (hτ : Fixes F τ) (hυ : Fixes F υ) {x y : J → J → K}
    (hx : ∀ i j, x i j ∈ adj F s) (hy : ∀ i j, y i j ∈ adj F s)
    (h0 : (Matrix.of (mixedRows x y (RingHom.id K) σ)).det = 0) :
    (Matrix.of (mixedRows x y τ υ)).det = 0 := by
  let u (e : Equiv.Perm J) := ((Equiv.Perm.sign e : ℤ) : K) * ∏ i, x (e i) i
  let v (e : Equiv.Perm J) := ∏ i, y (e i) i
  have expand (φ ψ : K →+* K) :
      (Matrix.of (mixedRows x y φ ψ)).det = ∑ e, φ (u e) * ψ (v e) := by
    simp only [Matrix.det_apply', Matrix.of_apply, mixedRows, Finset.prod_mul_distrib,
      u, v, map_prod, map_mul, map_intCast, mul_assoc]
  rw [expand] at h0 ⊢
  exact h.specialize_sum hf hτ hυ (x := u) (y := v)
    (fun e ↦ (adj F s).mul_mem ((adj F s).intCast_mem _)
      ((adj F s).prod_mem fun i _ ↦ hx (e i) i))
    (fun e ↦ (adj F s).prod_mem fun i _ ↦ hy (e i) i) h0

open scoped Classical in
omit [IsAlgClosed K] [Uncountable K] [Fintype I] in
/-- Projection to the pivots of a chart of the row space retains independence. -/
private theorem piv_det_ne_zero {v : J → I → K}
    (p : Chart (Submodule.span K (Set.range v)) J) (hv : LinearIndependent K v) :
    (Matrix.of fun i j ↦ v i (p.piv j)).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc
  apply Fintype.linearIndependent_iff.mp hv c
  have hmem : ∑ i, c i • v i ∈ Submodule.span K (Set.range v) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hz (j : J) : (∑ i, c i • v i) (p.piv j) = 0 := by
    simpa only [Finset.sum_apply, Matrix.row_def, Matrix.of_apply, Pi.zero_apply,
      Pi.smul_apply] using congrFun hc j
  rw [← p.reconstruct _ hmem]
  simp [hz]

open scoped Classical in
/-- A full rank minor after specialization must already have been nonzero
on the original two copies. -/
private theorem specialize_dim (h : Apart F s (s.image σ)) (hf : Fixes F σ)
    (hτ : Fixes F τ) (hυ : Fixes F υ) {x y : J → I → K}
    (hx : ∀ i j, x i j ∈ adj F s) (hy : ∀ i j, y i j ∈ adj F s) :
    finrank K (Submodule.span K (Set.range (mixedRows x y τ υ))) ≤
      finrank K (Submodule.span K (Set.range (mixedRows x y (RingHom.id K) σ))) := by
  let v := mixedRows x y τ υ
  let w := mixedRows x y (RingHom.id K) σ
  obtain ⟨T, u, hu, hs, hi⟩ := exists_linearIndependent' K v
  let := Fintype.ofInjective u hu
  obtain ⟨p⟩ := exists_chart (Submodule.span K (Set.range (v ∘ u)))
    (finrank_span_eq_card hi).symm
  have hd : (Matrix.of fun i j ↦ w (u i) (p.piv j)).det ≠ 0 := by
    intro h0
    exact piv_det_ne_zero p hi (specialize_det h hf hτ hυ
      (x := fun i j ↦ x (u i) (p.piv j)) (y := fun i j ↦ y (u i) (p.piv j))
      (fun i j ↦ hx _ _) (fun i j ↦ hy _ _) h0)
  have hiw : LinearIndependent K (w ∘ u) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K p.piv)
      (Matrix.linearIndependent_rows_of_det_ne_zero hd)
  change finrank K (Submodule.span K (Set.range v)) ≤ finrank K (Submodule.span K (Set.range w))
  rw [← hs, finrank_span_eq_card hi, ← finrank_span_eq_card hiw]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range u w))

open scoped Classical in
/-- Among pairs in the orbit, the independent pair has maximal dimension of its sum. -/
theorem uniform_orbit (p : Chart A J) (hf : Fixes F σ)
    (hc : ∀ x : K, (∀ τ, Fixes F τ → τ x = x) → x ∈ F)
    (h : Apart F (entries p.vec) ((entries p.vec).image σ)) : UniformOrbit F A σ := by
  refine ⟨hf, hc, ?_⟩
  intro τ υ hτ hυ
  let x : J ⊕ J → I → K := Sum.elim p.vec (fun _ _ ↦ 1)
  let y : J ⊕ J → I → K := Sum.elim (fun _ _ ↦ 1) p.vec
  have ho := p.def_iff.mp (p.defined F)
  have hx : ∀ i j, x i j ∈ adj F (entries p.vec) := by
    rintro (i|i) j
    · exact ho i j
    · exact (adj F _).one_mem
  have hy : ∀ i j, y i j ∈ adj F (entries p.vec) := by
    rintro (i|i) j
    · exact (adj F _).one_mem
    · exact ho i j
  have hs (φ ψ : K →+* K) : Submodule.span K (Set.range (mixedRows x y φ ψ)) =
      send φ A ⊔ send ψ A := by
    have he : mixedRows x y φ ψ = Sum.elim (fun i ↦ φ ∘ p.vec i) (fun i ↦ ψ ∘ p.vec i) := by
      funext i j
      cases i <;> simp [mixedRows, x, y]
    rw [he, Set.Sum.elim_range, Submodule.span_union, chart_send_span, chart_send_span]
  have hr := specialize_dim h hf hτ hυ hx hy
  rw [hs τ υ, hs (RingHom.id K) σ, send_id] at hr
  exact hr

end Erdos1083
