import Submission.BorelPresentation17
import Submission.OrdinaryRosterAPI29
import Submission.FlexArithmetic27

/-! # Measurable bases for the ordinary named scalar flexes
-/

namespace Erdos101.OrdinaryBasis

open Ordinary29 ScalarPresentation BorelPresentation UniversalPivots
open Set Module MeasureTheory Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev actualSpace (D : Layout Ω) (x : Ω) : Submodule ℝ (D.line x → ℝ) :=
  FlexLift.flexSpace (fun e => range ((D.sample x).edge e)) (fun i => ((D.sample x).coeff i).1)

private abbrev slopes (D : Layout Ω) (x : Ω) (e : ℕ) (k : Fin 4) := D.m x (D.edge x e k)

def anchor (s : Fin 4 → ℝ) : Fin 4 := if s 1 ≠ s 0 then 1 else if s 2 ≠ s 0 then 2 else 3

private lemma anchor_degenerate {s : Fin 4 → ℝ} (h : s (anchor s) = s 0) (k : Fin 4) :
    s k = s 0 := by
  by_cases h₁ : s 1 = s 0 <;> by_cases h₂ : s 2 = s 0 <;> fin_cases k <;> simp_all [anchor]

private def weight (s : Fin 4 → ℝ) (k : Fin 4) := (s k - s 0) / (s (anchor s) - s 0)

private lemma affine_iff (s z : Fin 4 → ℝ) :
    (∃ a b : ℝ, ∀ k, z k = a + b * s k) ↔
      ∀ k, z k - z 0 = weight s k * (z (anchor s) - z 0) := by
  constructor
  · rintro ⟨a,b,h⟩ k
    by_cases ha : s (anchor s) = s 0
    · simp [h, weight, ha, anchor_degenerate ha k]
    · simp only [h, weight]; field_simp [sub_ne_zero.mpr ha]; ring
  · intro h
    let b := (z (anchor s) - z 0) / (s (anchor s) - s 0)
    refine ⟨z 0 - b * s 0, b, fun k => ?_⟩
    calc z k = z 0 + weight s k * (z (anchor s) - z 0) := by linarith [h k]
         _ = _ := by dsimp [weight, b]; ring

private lemma mem_actualSpace_iff (D : Layout Ω) (x : Ω) (z : D.line x → ℝ) :
    z ∈ actualSpace D x ↔ ∀ e : D.event x, ∃ a b : ℝ, ∀ k,
      z ((D.sample x).edge e k) = a + b * slopes D x e k := by
  constructor
  · intro h e; obtain ⟨a,b,h⟩ := h e
    exact ⟨a,b,fun k => h _ ⟨k,rfl⟩⟩
  · intro h e; obtain ⟨a,b,h⟩ := h e
    exact ⟨a,b,fun _ ⟨k,hk⟩ => hk ▸ h k⟩

abbrev Rel := ℕ ⊕ (ℕ × Fin 4)

private def atom (i : ℕ) : ℕ →₀ ℝ := Finsupp.single i 1

def rows (D : Layout Ω) (x : Ω) : Rel → ℕ →₀ ℝ
  | .inl i => if i ∈ D.line x then 0 else atom i
  | .inr (e,k) => if e ∈ D.event x then
      let t := D.edge x e
      let s := slopes D x e
      atom (t k) - atom (t 0) - weight s k • (atom (t (anchor s)) - atom (t 0))
    else 0

private lemma measLookup {ι V : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace V] {f : Ω → ι → V} {t : Ω → ι}
    (hf : ∀ i, Measurable (fun x => f x i)) (ht : Measurable t) :
    Measurable (fun x => f x (t x)) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ι => f p.1 p.2) hf).comp
    (measurable_id.prodMk ht)

private lemma measurable_slopes (D : Layout Ω) (e : ℕ) (k : Fin 4) :
    Measurable (fun x => slopes D x e k) := measLookup (f := D.m) D.hm (D.hedge e k)

private lemma measurable_anchor (D : Layout Ω) (e : ℕ) : Measurable fun x => anchor (slopes D x e) :=
  let h := measurable_slopes D e
  Measurable.ite (measurableSet_eq_fun (h 1) (h 0)).compl measurable_const
    (Measurable.ite (measurableSet_eq_fun (h 2) (h 0)).compl measurable_const measurable_const)

private lemma measurable_weight (D : Layout Ω) (e : ℕ) (k : Fin 4) : Measurable fun x => weight (slopes D x e) k :=
  let h := measurable_slopes D e
  ((h k).sub (h 0)).div ((measLookup h (measurable_anchor D e)).sub (h 0))

private lemma measurable_atom {t : Ω → ℕ} (ht : Measurable t) (l : ℕ) : Measurable fun x => atom (t x) l :=
  (measurable_of_countable fun i : ℕ => atom i l).comp ht

theorem rowBorel (D : Layout Ω) : RowBorel (rows D) := by
  rintro (i | ⟨e,k⟩) l
  · have hh (x : Ω) : rows D x (.inl i) l = if i ∈ D.line x then 0 else atom i l := by
      by_cases h : i ∈ D.line x <;> simp [rows,h]
    simp_rw [hh]; exact Measurable.ite (D.hline i) measurable_const measurable_const
  · let a := fun x => anchor (slopes D x e)
    let w := fun x => weight (slopes D x e) k
    let t := fun x j => atom (D.edge x e j) l
    have hh (x : Ω) : rows D x (.inr (e,k)) l = if e ∈ D.event x then
        t x k - t x 0 - w x * (t x (a x) - t x 0) else 0 := by
      by_cases h : e ∈ D.event x <;> simp [rows,h,a,w,t]
    have ht (j) : Measurable (fun x => t x j) := measurable_atom (D.hedge e j) l
    simp_rw [hh]
    exact Measurable.ite (D.hevent e) (((ht k).sub (ht 0)).sub
      ((measurable_weight D e k).mul ((measLookup ht (measurable_anchor D e)).sub (ht 0)))) measurable_const

theorem mem_Y_iff (D : Layout Ω) (x : Ω) (z : ℕ → ℝ) :
    z ∈ Y (rows D x) ↔ (∀ i, i ∉ D.line x → z i = 0) ∧ (fun i : D.line x => z i) ∈ actualSpace D x := by
  change (∀ r, Finsupp.linearCombination ℝ z (rows D x r) = 0) ↔ _
  rw [mem_actualSpace_iff]
  have he (e : ℕ) (hk : e ∈ D.event x) (k : Fin 4) :
      Finsupp.linearCombination ℝ z (rows D x (.inr (e,k))) = 0 ↔
      z (D.edge x e k) - z (D.edge x e 0) = weight (slopes D x e) k *
        (z (D.edge x e (anchor (slopes D x e))) - z (D.edge x e 0)) := by
    simp [rows,hk,atom,sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun e => (affine_iff (slopes D x e) (z ∘ D.edge x e)).mpr ?_⟩
    · simpa [rows,hi,atom] using h (.inl i)
    · exact fun k => (he _ e.property k).mp (h _)
  · rintro ⟨hz,hf⟩ (i | ⟨e,k⟩)
    · by_cases hi : i ∈ D.line x <;> simp [rows,hi,atom,hz]
    · by_cases ha : e ∈ D.event x
      · exact (he _ ha k).mpr ((affine_iff (slopes D x e) (z ∘ D.edge x e)).mp (hf ⟨e,ha⟩) k)
      · simp [rows,ha]

private def extend (D : Layout Ω) (x : Ω) (z : D.line x → ℝ) (i : ℕ) :=
  if h : i ∈ D.line x then z ⟨i,h⟩ else 0

@[simp] private lemma extend_active (D : Layout Ω) (x : Ω) (z : D.line x → ℝ) (i : D.line x) :
    extend D x z i = z i := by simp [extend,i.property]

def restrictEquiv (D : Layout Ω) (x : Ω) : Y (rows D x) ≃ₗ[ℝ] actualSpace D x where
  toFun z := ⟨fun i => z.val i, ((mem_Y_iff D x z).mp z.property).2⟩
  invFun z := ⟨extend D x z, (mem_Y_iff D x _).mpr ⟨fun i hi => by simp [extend,hi], by simp⟩⟩
  left_inv z := by
    apply Subtype.ext; funext i
    by_cases hi : i ∈ D.line x
    · simp [extend,hi]
    · simp [extend,hi,((mem_Y_iff D x z).mp z.property).1 i hi]
  right_inv z := Subtype.ext (funext (extend_active D x z))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictEquiv_apply (D : Layout Ω) (x : Ω) (z : Y (rows D x)) (i : D.line x) :
    (restrictEquiv D x z : D.line x → ℝ) i = (z : ℕ → ℝ) i := rfl

def actualRank (D : Layout Ω) (d : ℕ) : Set Ω :=
  {x | FiniteDimensional ℝ (actualSpace D x) ∧ finrank ℝ (actualSpace D x) = d}

theorem mem_actualRank_iff_locus (D : Layout Ω) (d : ℕ) (x : Ω) :
    x ∈ actualRank D d ↔ Locus (rows D) d x := by
  let e := restrictEquiv D x
  change (_ ∧ _ = d) ↔ (_ ∧ _ = d)
  exact and_congr (Module.Finite.equiv_iff e).symm (by rw [e.finrank_eq])

theorem measurableSet_actualRank (D : Layout Ω) (d : ℕ) : MeasurableSet (actualRank D d) := by
  rw [show actualRank D d = {x | Locus (rows D) d x} from Set.ext (mem_actualRank_iff_locus D d)]
  exact measurableSet_locus (rowBorel D) d

abbrev BasisAt (D : Layout Ω) (x : Ω) {d : ℕ} (Q : Fin d → ℕ → ℝ) : Prop :=
  ∃ B : Basis (Fin d) ℝ (actualSpace D x),
    basisRows B = (Matrix.of Q).submatrix id (Subtype.val : D.line x → ℕ)

theorem exists_measurable_full_basisRows (D : Layout Ω) (d : ℕ) :
    ∃ Q : Ω → Fin d → ℕ → ℝ, Measurable Q ∧
      (∀ x ∈ actualRank D d, BasisAt D x (Q x)) ∧
      (∀ x j i, i ∉ D.line x → Q x j i = 0) ∧ ∀ x ∉ actualRank D d, Q x = 0 := by
  obtain ⟨q,hq,hbasis⟩ := exists_measurable_basisRows (rowBorel D) d
  refine ⟨(actualRank D d).indicator q, hq.indicator (measurableSet_actualRank D d), ?_, ?_,
    fun _ hx => indicator_of_notMem hx q⟩
  · intro x hx; rw [indicator_of_mem hx]
    obtain ⟨p,hp,h⟩ := hbasis x ((mem_actualRank_iff_locus D d x).mp hx)
    refine ⟨hp.rowBasis.map (restrictEquiv D x), Matrix.ext fun j i => ?_⟩
    simpa only [basisRows_apply,Basis.map_apply,restrictEquiv_apply,Matrix.submatrix_apply,
      Matrix.of_apply,id_eq] using
      congrArg (fun A : Matrix (Fin d) ℕ ℝ => A j i) h
  · intro x j i hi
    by_cases hx : x ∈ actualRank D d
    · rw [indicator_of_mem hx]
      obtain ⟨p,hp,h⟩ := hbasis x ((mem_actualRank_iff_locus D d x).mp hx)
      rw [← h]; exact ((mem_Y_iff D x _).mp (hp.rowBasis j).property).1 i hi
    · rw [indicator_of_notMem hx]; rfl

section Motion

variable {Γ : Type*} [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω]

def activeEquiv {L : Ω → Set ℕ} (N : NameMove (Γ := Γ) L) (g : Γ) (x : Ω) : L x ≃ L (g +ᵥ x) :=
  (N.perm g x).subtypeEquiv (fun i => (N.live g x i).symm)

@[simp] theorem activeEquiv_val {L : Ω → Set ℕ} (N : NameMove (Γ := Γ) L) (g : Γ) (x : Ω) (i : L x) :
    (activeEquiv N g x i : ℕ) = N.perm g x i := rfl

variable [StandardBorelSpace Ω] {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P]
    (M : OrdinaryModel v P)

theorem slope_one_ne_zero (x : Ω) (e : ℕ) (he : e ∈ M.layout.event x) :
    M.layout.m x (M.layout.edge x e 1) ≠ M.layout.m x (M.layout.edge x e 0) := by
  have h : M.layout.slot x (M.layout.edge x e 0) < M.layout.slot x (M.layout.edge x e 1) := by
    rw [M.types x e he, M.types x e he]; decide
  have := M.gap x _ (M.layout.live x e he 0) _ (M.layout.live x e he 1) h
  linarith [M.gap_pos]



theorem activeEquiv_edge (g : Γ) (x : Ω) (e : M.layout.event x) (k : Fin 4) :
    activeEquiv M.lineMove g x ((M.layout.sample x).edge e k) =
      (M.layout.sample (g +ᵥ x)).edge (activeEquiv M.eventMove g x e) k :=
  Subtype.ext (M.edge_cov g x e e.property k).symm

private lemma slopes_move (g : Γ) (x : Ω) (e : M.layout.event x) (k : Fin 4) :
    slopes M.layout (g +ᵥ x) (activeEquiv M.eventMove g x e) k = slopes M.layout x e k := by
  change M.layout.m _ (M.layout.edge _ (M.eventMove.perm g x e) k) = _
  rw [M.edge_cov g x e e.property k]; exact M.m_cov g x _ (M.layout.live x e e.property k)

private lemma mem_pull_iff (g : Γ) (x : Ω) (q : M.layout.line (g +ᵥ x) → ℝ) :
    (fun i => q (activeEquiv M.lineMove g x i)) ∈ actualSpace M.layout x ↔
      q ∈ actualSpace M.layout (g +ᵥ x) := by
  rw [mem_actualSpace_iff,mem_actualSpace_iff]
  constructor
  · intro h e'; obtain ⟨e,rfl⟩ := (activeEquiv M.eventMove g x).surjective e'
    simpa only [← activeEquiv_edge,slopes_move] using h e
  · intro h e; simpa only [← activeEquiv_edge,slopes_move] using h (activeEquiv M.eventMove g x e)

def pullFlexEquiv (g : Γ) (x : Ω) : actualSpace M.layout (g +ᵥ x) ≃ₗ[ℝ] actualSpace M.layout x :=
  let f := LinearEquiv.funCongrLeft ℝ ℝ (activeEquiv M.lineMove g x)
  let S := actualSpace M.layout x
  LinearEquiv.ofEq _ (S.comap f.toLinearMap) (Submodule.ext fun q => (mem_pull_iff M g x q).symm) ≪≫ₗ
    f.ofSubmodule' S

@[simp] theorem pullFlexEquiv_apply (g : Γ) (x : Ω) (q : actualSpace M.layout (g +ᵥ x))
    (i : M.layout.line x) :
    (pullFlexEquiv M g x q : M.layout.line x → ℝ) i = (q : M.layout.line (g +ᵥ x) → ℝ) (activeEquiv M.lineMove g x i) := rfl

theorem actualRank_move_iff (d : ℕ) (g : Γ) (x : Ω) :
    g +ᵥ x ∈ actualRank M.layout d ↔ x ∈ actualRank M.layout d :=
  let f := pullFlexEquiv M g x
  and_congr (Module.Finite.equiv_iff f) (by rw [f.finrank_eq])

theorem basisRows_covariant {d : ℕ} (g : Γ) (x : Ω) {q r : Fin d → ℕ → ℝ}
    (hq : BasisAt M.layout x q) (hr : BasisAt M.layout (g +ᵥ x) r)
    (hq0 : ∀ j i, i ∉ M.layout.line x → q j i = 0)
    (hr0 : ∀ j i, i ∉ M.layout.line (g +ᵥ x) → r j i = 0) :
    ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ,
      (Matrix.of r).submatrix id (M.lineMove.perm g x) = A.val * Matrix.of q := by
  obtain ⟨B,hB⟩ := hq; obtain ⟨C,hC⟩ := hr
  let C' := C.map (pullFlexEquiv M g x)
  let H := (B.toMatrix C').transpose
  let := B.invertibleToMatrix C'
  have hu : IsUnit H := (Matrix.isUnit_transpose _).mpr (isUnit_of_invertible _)
  refine ⟨hu.unit, ?_⟩; rw [hu.unit_spec]
  ext j i
  by_cases hi : i ∈ M.layout.line x
  · let t : M.layout.line x := ⟨i,hi⟩
    have h₁ (k : Fin d) : (B k : M.layout.line x → ℝ) t = q k i :=
      congrArg (fun A : Matrix (Fin d) (M.layout.line x) ℝ => A k t) hB
    have h₂ : (C' j : M.layout.line x → ℝ) t = r j (M.lineMove.perm g x i) := by
      simpa only [C',Basis.map_apply,pullFlexEquiv_apply,basisRows_apply,Matrix.submatrix_apply,
        Matrix.of_apply,id_eq,activeEquiv_val] using
        congrArg (fun A : Matrix (Fin d) (M.layout.line (g +ᵥ x)) ℝ => A j (activeEquiv M.lineMove g x t)) hC
    change r j (M.lineMove.perm g x i) = ∑ k, H j k * q k i
    simpa only [basisRows_apply,h₁,h₂,H,Matrix.transpose_apply,Basis.toMatrix_apply] using
      basisRows_repr_apply B (C' j) t
  · have hl := (M.lineMove.live g x i).not.mpr hi
    simp [Matrix.mul_apply,hq0 _ _ hi,hr0 _ _ hl]

theorem exists_measurable_covariant_basisRows (d : ℕ) :
    ∃ Q : Ω → Fin d → ℕ → ℝ, Measurable Q ∧
      (∀ x ∈ actualRank M.layout d, BasisAt M.layout x (Q x)) ∧
      (∀ x j i, i ∉ M.layout.line x → Q x j i = 0) ∧ (∀ x ∉ actualRank M.layout d, Q x = 0) ∧
      ∀ g x, ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ,
        (Matrix.of (Q (g +ᵥ x))).submatrix id (M.lineMove.perm g x) = A.val * Matrix.of (Q x) := by
  obtain ⟨Q,hQ,hb,hz,hoff⟩ := exists_measurable_full_basisRows M.layout d
  refine ⟨Q,hQ,hb,hz,hoff,fun g x => ?_⟩
  by_cases hx : x ∈ actualRank M.layout d
  · exact basisRows_covariant M g x (hb x hx) (hb _ ((actualRank_move_iff M d g x).mpr hx)) (hz x) (hz _)
  · refine ⟨1, ?_⟩
    rw [hoff x hx,hoff _ ((actualRank_move_iff M d g x).not.mpr hx)]
    ext; simp

end Motion


end
end Erdos101.OrdinaryBasis
