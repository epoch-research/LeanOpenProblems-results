import Submission.SmallChart13


set_option linter.unusedSectionVars false
namespace Erdos101.FourLift.Web.Core
open Set Finset RobustCatalog
variable {F κ ρ V I : Type*} [Field F] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
  [AddCommGroup V] [Module F V] {W:Web F κ ρ} {k:ℕ} (G:W.Core k)


theorem constant_span {K:Type*} [Field K] [CharZero K] {Y:Type*} [AddCommGroup Y] [Module K Y]
    (M:ℕ) (hk:0<k) (hn:Fintype.card κ≤M*k) (q:κ→Y) (a b:G.Rows→K)
    (model:∀ i:G.Rows, q (G.H.u i) = a i • q (G.H.v i) + b i • q (G.H.w i)) :
    Module.finrank K ↥(Submodule.span K (range (fun x:G.V => q x))) ≤ (4*Fintype.card Perm*M)^2 := by
  classical
  let castT (f:G.Rows→K) (e:ρ) (σ:Perm) := if he:e∈G.E then f (⟨e,he⟩,σ) else 0
  let T:Web K κ ρ := ⟨W.x,W.distinct,W.linear,castT a,castT b⟩
  let H:T.Core k := ⟨G.V,G.E,G.endpoints,G.degree⟩
  have hm : H.H.Models (fun x:H.V => q x) := by
    intro i
    let j:G.Rows := ⟨⟨i.1,i.1.2⟩,i.2⟩
    change q (G.H.u j) = castT a i.1 i.2 • q (G.H.v j) + castT b i.1 i.2 • q (G.H.w j)
    simpa [castT,j, show (i.1:ρ)∈G.E from i.1.2] using model j
  exact (H.H.rank_le hm).trans (H.dim_le M hk hn)


theorem constant_entries {K:Type*} [Field K] [CharZero K] [Algebra K F] [Fintype I]
    (M:ℕ) (hk:0<k) (hn:Fintype.card κ≤M*k) (q:κ→I→F) (a b:G.Rows→K)
    (model:∀ i:G.Rows, q (G.H.u i) = a i • q (G.H.v i) + b i • q (G.H.w i)) :
    ∃ A:Finset F, A.card ≤ Fintype.card I*(4*Fintype.card Perm*M)^2 ∧
      ∀ x∈G.V, ∀ j, q x j∈Submodule.span K (A:Set F) := by
  classical
  let Q := fun j:G.V => q j
  let Z := Submodule.span K (range Q)
  let _ : Module.Finite K Z := Module.Finite.span_of_finite K (Set.finite_range Q)
  have r : Module.finrank K Z ≤ (4*Fintype.card Perm*M)^2 := G.constant_span M hk hn q a b model
  let B := Module.finBasis K Z
  let coord : I × Fin (Module.finrank K Z) → F := fun v => (B v.2:I→F) v.1
  let A := Finset.univ.image coord
  have size : A.card ≤ Fintype.card I*Module.finrank K Z := by simpa only [A,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using
    (Finset.card_image_le (s:=Finset.univ) (f:=coord))
  refine ⟨A,size.trans (Nat.mul_le_mul_left _ r),?_⟩
  intro x hx j
  let v:Z := ⟨q x,Submodule.subset_span (mem_range_self (f:=Q) ⟨x,hx⟩)⟩
  let P : Z→ₗ[K]F := (LinearMap.proj j).comp Z.subtype
  have hv : ∑ i, B.repr v i • coord (j,i) = q x j := by
    have hco (i) : P (B i) = coord (j,i) := rfl
    have hh := congrArg P (B.sum_repr v)
    simp only [map_sum,map_smul,hco] at hh
    exact hh
  rw [←hv]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ (j,i))))


theorem switched_entries {K:Type*} [Field K] [CharZero K] [Algebra K F] [Fintype I]
    (M:ℕ) (hk:0<k) (hn:Fintype.card κ≤M*k) (p:κ→I→F) (geom:Actual (W:=W) p) (sc:κ→Fˣ)
    (const:∀ i:G.Rows, ∃ a b:K,
      (algebraMap K F) a=(G.H.twist (fun x => sc x)).a i ∧ (algebraMap K F) b=(G.H.twist (fun x => sc x)).b i) :
    ∃ A:Finset F, A.card ≤ Fintype.card I*(4*Fintype.card Perm*M)^2 ∧
      ∀ x∈G.V, ∀ j, (sc x:F)*p x j∈Submodule.span K (A:Set F) := by
  classical
  choose a b ha hb using const
  let q := fun x:κ => (sc x:F) • p x
  have model (i:G.Rows) : q (G.H.u i) = a i • q (G.H.v i) + b i • q (G.H.w i) := by
    rw [←IsScalarTower.algebraMap_smul F (a i), ←IsScalarTower.algebraMap_smul F (b i),ha,hb]
    have h : p (G.H.u i) = G.H.a i • p (G.H.v i)+G.H.b i • p (G.H.w i) := geom.models i.1 i.2
    dsimp only [q]; rw [h]
    simp [Ternary.twist,smul_add,smul_smul,mul_assoc]
  exact G.constant_entries M hk hn q a b model


theorem scaled_geometry (p:κ→V) (geom:Actual (W:=W) p) (sc:κ→Fˣ) :
    let q := fun x:κ => (sc x:F) • p x
    (∀ x∈G.cover.sites, q x≠0) ∧ (∀ x∈G.cover.sites, ∀ y∈G.cover.sites, x≠y → ∀ a:F, q x ≠ a • q y) ∧
    ∀ e∈G.cover.edges, ∀ s∈e, ∀ t∈e, s≠t → ∀ x∈G.cover.sites,
      x∈e ↔ ∃ a b:F, q x = a • q s + b • q t := by
  let q := fun x:κ => (sc x:F) • p x
  refine ⟨fun x _ => smul_ne_zero (sc x).ne_zero (geom.nonzero x),?_,?_⟩
  · intro x _ y _ hxy a eq
    exact geom.apart x y hxy _ (by simpa [smul_smul] using congrArg (fun v:V => (↑(sc x)⁻¹:F) • v) eq)
  · intro f hf s hs t ht hst x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨i,hi⟩ := W.mem_ends.mp hs
    obtain ⟨j,hj⟩ := W.mem_ends.mp ht
    have hij:i≠j := by rintro rfl; exact hst (hi.symm.trans hj)
    let xx:G.V := ⟨x,hx⟩
    constructor
    · intro h
      obtain ⟨a,b,hh⟩ := Submodule.mem_span_pair.mp ((G.exact_secant geom ⟨e,he⟩ i j hij xx).mp h)
      obtain ⟨L,hL⟩ := G.admits_projection p geom.models
      have eq := congrArg L hh
      simp only [map_add,map_smul,hL] at eq
      change a • p (W.x e i)+b • p (W.x e j) = p x at eq
      rw [hi,hj] at eq
      refine ⟨(sc x:F)*a*↑(sc s)⁻¹,(sc x:F)*b*↑(sc t)⁻¹,?_⟩
      simp only [←eq,smul_add,smul_smul,mul_assoc,Units.inv_mul,mul_one]
    · rintro ⟨a,b,hh⟩
      have eq := congrArg (fun v:V => (↑(sc x)⁻¹:F) • v) hh
      simp only [smul_add,smul_smul,Units.inv_mul,one_smul] at eq
      exact geom.secant e i j hij x _ _ (by simpa only [hi,hj] using eq)


noncomputable def extendSwitch (sc:G.V→Fˣ) (x:κ) := if hx:x∈G.V then sc ⟨x,hx⟩ else 1

@[simp] theorem extendSwitch_at (sc:G.V→Fˣ) (x:G.V) : G.extendSwitch sc x = sc x := by simp [extendSwitch,x.2]

theorem switched_window {K:Type*} [Field K] [CharZero K] [Algebra K F] [Fintype I]
    (M:ℕ) (hk:0<k) (hn:Fintype.card κ≤M*k) (p:κ→I→F) (geom:Actual (W:=W) p) (sc:G.V→Fˣ)
    (const:∀ i:G.Rows, ∃ a b:K, (algebraMap K F) a=(G.H.twist sc).a i ∧ (algebraMap K F) b=(G.H.twist sc).b i) :
    ∃ A:Finset F, A.card ≤ Fintype.card I*(4*Fintype.card Perm*M)^2 ∧
      ∀ x∈G.V, ∀ j, (G.extendSwitch sc x:F)*p x j∈Submodule.span K (A:Set F) := by
  apply G.switched_entries M hk hn p geom (G.extendSwitch sc)
  simpa only [extendSwitch_at] using const


theorem Cut.original_rare {k0 M:ℕ} {C:W.Core k} {P:Finset ρ} (B:C.Cut M P) (C0:W.Core k0)
    (hk:2≤k) (hh:k≤k0) (budget:16*C.damage P≤k*k) :
    ∀ x∈C0.cover.sites, (C0.cover.sites\B.G.V).card+1<(C0.cover.star x).card := by
  have h₂ : (4*(Finset.univ\B.G.V).card)*k ≤ k*k := by
    rw [mul_assoc]
    calc
      _ ≤ 4*(4*C.damage P) := Nat.mul_le_mul_left _ B.lost
      _ = 16*C.damage P := by ring
      _ ≤ _ := budget
  have small := Nat.le_of_mul_le_mul_right h₂ (by omega)
  have sub : (C0.V\B.G.V).card ≤ (Finset.univ\B.G.V).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  intro x hx; rw [C0.cover_star]; change (C0.V\B.G.V).card+1<_
  exact lt_of_lt_of_le (by omega : (C0.V\B.G.V).card+1<k0) (C0.degree x hx)

end Erdos101.FourLift.Web.Core
