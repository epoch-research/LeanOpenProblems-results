import Submission.Label

/-! # Projections and complements over a subfield -/

noncomputable section
namespace Erdos1083
open Module
variable {I K : Type} [Field K] [Fintype I] {F G : Subfield K}
    {A C U : Plane I K} {x : I → K}

def LOver (F : Subfield K) (p : (I → K) →ₗ[K] (I → K)) := ∀ x, Over F x → Over F (p x)
def DOver (F : Subfield K) (p : (I → K) →ₗ[K] K) := ∀ x, Over F x → p x ∈ F

private lemma basis_over (F : Subfield K) (i : I) : Over F (Pi.basisFun K I i) := by
  classical
  intro j
  rw [Pi.basisFun_apply, Pi.single_apply]
  split <;> simp

lemma DOver.mono {p : (I → K) →ₗ[K] K} (h : DOver F p) (hg : F ≤ G) : DOver G p := by
  intro y hy
  rw [← (Pi.basisFun K I).sum_repr y, map_sum]
  refine G.sum_mem fun i _ ↦ ?_
  rw [map_smul, Pi.basisFun_repr, smul_eq_mul]
  exact G.mul_mem (hy i) (hg (h _ (basis_over F i)))

lemma LOver.mono {p : (I → K) →ₗ[K] (I → K)} (h : LOver F p) (hg : F ≤ G) : LOver G p := by
  intro y hy i
  have hi : DOver F ((LinearMap.proj i).comp p) := fun z hz ↦ h z hz i
  exact hi.mono hg y hy

omit [Fintype I] in
private lemma defined_span {s : Set (I → K)} (h : ∀ y ∈ s, Over F y) :
    DefOver F (Submodule.span K s) :=
  le_antisymm (Submodule.span_le.mpr fun _ hy ↦ hy.1)
    (Submodule.span_mono fun y hy ↦ ⟨Submodule.subset_span hy, h y hy⟩)

private lemma defined_top (F : Subfield K) : DefOver F (⊤ : Plane I K) := by
  rw [← (Pi.basisFun K I).span_eq]
  apply defined_span
  rintro _ ⟨i, rfl⟩
  exact basis_over F i

lemma LOver.map {p : (I → K) →ₗ[K] (I → K)} (hp : LOver F p) (ha : DefOver F A) :
    DefOver F (A.map p) := by
  obtain ⟨q⟩ := exists_chart A (Fintype.card_fin _)
  rw [← q.span, Submodule.map_span]
  apply defined_span
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact hp _ (q.def_iff.mp ha j)

/-- The kernel is the left radical of the form `(x, y) ↦ p x * p y`. -/
lemma DOver.ker {p : (I → K) →ₗ[K] K} (h : DOver F p) : DefOver F (LinearMap.ker p) := by
  have hb : BOver F (p.smulRight p) := fun y z hy hz ↦ F.mul_mem (h y hy) (h z hz)
  have he : ann (p.smulRight p) ⊤ = LinearMap.ker p := by
    ext y
    rw [mem_ann, LinearMap.mem_ker]
    change (∀ z ∈ (⊤ : Plane I K), p y * p z = 0) ↔ p y = 0
    exact ⟨fun h0 ↦ mul_self_eq_zero.mp (h0 y (by simp)), fun hy z _ ↦ by rw [hy, zero_mul]⟩
  rw [← he]
  exact (defined_top F).ann hb

/-- An `F`-linear operation on the coordinates acts on the coefficients of a
chart over `F`, so it preserves its span. -/
private lemma DefOver.coord_mem (ha : DefOver F A) (f : K →ₗ[F] K) (hx : x ∈ A) :
    f ∘ x ∈ A := by
  obtain ⟨q⟩ := exists_chart A (Fintype.card_fin _)
  have he : f ∘ x = ∑ j, f (x (q.piv j)) • q.vec j := by
    funext i
    have e := congrFun (q.reconstruct x hx) i
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    rw [← e, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (x (q.piv j)), mul_comm (f (x (q.piv j)))]
    exact map_smul f (⟨_, q.def_iff.mp ha j i⟩ : F) (x (q.piv j))
  rw [he]
  exact A.sum_mem fun j _ ↦ A.smul_mem _ (q.mem j)

/-- Retracting the coordinates to `F` preserves both summands. For an `F`-vector
it therefore fixes both components of its decomposition. -/
lemma DefOver.proj (ha : DefOver F A) (hc : DefOver F C) (h : IsCompl A C) :
    LOver F (A.projection C h) := by
  intro y hy
  let ι := Algebra.linearMap F K
  obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr F.subtype.injective)
  let f := ι.comp g
  have hfy : f ∘ y = y := funext fun i ↦
    congrArg ι (LinearMap.congr_fun hg (⟨y i, hy i⟩ : F))
  have he : f ∘ A.projection C h y + f ∘ C.projection A h.symm y = y := by
    calc
      _ = f ∘ (A.projection C h y + C.projection A h.symm y) :=
        funext fun i ↦ (map_add f _ _).symm
      _ = y := by rw [Submodule.projection_add_projection_eq_self, hfy]
  have e := congrArg (A.projection C h) he
  rw [map_add, Submodule.projection_apply_of_mem_left h
      (ha.coord_mem f (Submodule.projection_apply_mem h y)),
    Submodule.projection_apply_of_mem_right h
      (hc.coord_mem f (Submodule.projection_apply_mem h.symm y)), add_zero] at e
  rw [← e]
  exact fun i ↦ (g _).property

private lemma over_outside (F : Subfield K) (ha : A ≠ ⊤) : ∃ y, Over F y ∧ y ∉ A := by
  by_contra! h
  apply ha
  apply top_unique
  have ht := defined_top (I := I) F
  unfold DefOver at ht
  rw [← ht]
  exact Submodule.span_le.mpr fun y hy ↦ h y hy.2

/-- If neither of two witnesses works for both subspaces, their sum does.
This also works over the field with two elements. -/
private lemma over_outside_two (F : Subfield K) (ha : A ≠ ⊤) (hc : C ≠ ⊤) :
    ∃ y, Over F y ∧ y ∉ A ∧ y ∉ C := by
  obtain ⟨y, hy, hya⟩ := over_outside F ha
  obtain ⟨z, hz, hzc⟩ := over_outside F hc
  by_cases hyc : y ∈ C
  · by_cases hza : z ∈ A
    · exact ⟨y + z, fun i ↦ F.add_mem (hy i) (hz i),
        mt (A.add_mem_iff_left hza).mp hya, mt (C.add_mem_iff_right hyc).mp hzc⟩
    · exact ⟨z, hz, hza, hzc⟩
  · exact ⟨y, hy, hya, hyc⟩

/-- extend C to complement any A, avoiding a single point also (if A ≠ bottom). -/
lemma extend_compl (F : Subfield K) (hc : DefOver F C) (ha : A ≠ ⊥) (hd : Disjoint A C)
    (hx : x ∉ C) : ∃ U : Plane I K, DefOver F U ∧ C ≤ U ∧ IsCompl A U ∧ x ∉ U := by
  obtain ⟨U, hCU, ⟨hU, hAU, hxU⟩, hmax⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun V : Plane I K ↦ DefOver F V ∧ Disjoint A V ∧ x ∉ V) C ⟨hc, hd, hx⟩
  refine ⟨U, hU, hCU, ⟨hAU, codisjoint_iff.mpr ?_⟩, hxU⟩
  by_contra hne
  -- If A + U is proper, there is not even enough room for U and a line to fill the space.
  let X : Plane I K := Submodule.span K {x}
  have hx0 : x ≠ 0 := by rintro rfl; exact hxU U.zero_mem
  have hX : Disjoint X U := (Submodule.disjoint_span_singleton_of_notMem hxU).symm
  have hXU : X ⊔ U ≠ ⊤ := by
    intro htop
    have hdX := Submodule.finrank_add_eq_of_isCompl
      (show IsCompl X U from ⟨hX, codisjoint_iff.mpr htop⟩)
    have hdA := A.finrank_sup_add_finrank_inf_eq U
    rw [hAU.eq_bot, finrank_bot, add_zero] at hdA
    apply (Submodule.finrank_lt hne).not_ge
    rw [← hdX, hdA, show finrank K X = 1 from finrank_span_singleton hx0]
    exact Nat.add_le_add_right (Submodule.one_le_finrank_iff.mpr ha) _
  -- Adjoin a line preserving disjointness from both A and X.
  obtain ⟨y, hy, hyA, hyX⟩ := over_outside_two F hne hXU
  have hY : DefOver F (Submodule.span K {y}) := defined_span (by simpa using hy)
  have hdA := hAU.disjoint_sup_right_of_disjoint_sup_left
    (Submodule.disjoint_span_singleton_of_notMem hyA)
  have hdX := hX.disjoint_sup_right_of_disjoint_sup_left
    (Submodule.disjoint_span_singleton_of_notMem hyX)
  have hx' := (Submodule.disjoint_span_singleton' hx0).mp hdX.symm
  have hle : U ⊔ Submodule.span K {y} ≤ U := hmax ⟨hU.sup hY, hdA, hx'⟩ le_sup_left
  exact hyA (Submodule.mem_sup_right
    (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))))

lemma DefOver.compl (ha : DefOver F A) : ∃ C, DefOver F C ∧ IsCompl A C := by
  by_cases hab : A = ⊥
  · subst A
    exact ⟨⊤, defined_top F, isCompl_bot_top⟩
  obtain ⟨y, _, hy⟩ := A.ne_bot_iff.mp hab
  have hb : DefOver F (⊥ : Plane I K) :=
    le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) bot_le
  obtain ⟨C, hc, _, h, _⟩ := extend_compl (x := y) F hb hab disjoint_bot_right (by simpa using hy)
  exact ⟨C, hc, h⟩

lemma DefOver.dual (ha : DefOver F A) (hx : x ∉ A) :
    ∃ p : (I → K) →ₗ[K] K, DOver F p ∧ A ≤ LinearMap.ker p ∧ p x ≠ 0 := by
  obtain ⟨C, hc, h⟩ := ha.compl
  have hne : C.projection A h.symm x ≠ 0 := mt (Submodule.projection_apply_eq_zero_iff h.symm).mp hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨(LinearMap.proj i).comp (C.projection A h.symm),
    fun y hy ↦ hc.proj ha h.symm y hy i, ?_, hi⟩
  intro y hy
  exact congrFun (Submodule.projection_apply_of_mem_right h.symm hy) i

end Erdos1083
