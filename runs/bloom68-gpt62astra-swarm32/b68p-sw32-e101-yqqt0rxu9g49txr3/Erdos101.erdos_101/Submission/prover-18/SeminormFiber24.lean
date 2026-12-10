import Mathlib

/-!
A compact space of pointwise normalized K-seminorms, for an arbitrary real-valued
absolute value on a field K. Each projective chart acts by a homeomorphism on
this space; the rational kernel is a proper subspace and is a Borel function of
the seminorm when K is countable. The log comparison includes the Archimedean
places; no completion of K or noncanonical choice of norm on its completion is used.
-/

noncomputable section
namespace E101Fiber24
open Set Topology
open scoped BigOperators MatrixGroups

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
local notation "V" => ι → K

def normSet (a : AbsoluteValue K ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set ((ι → K) → ℝ) := {N |
    (∀ v, 0 ≤ N v) ∧ (∀ u v, N (u+v) ≤ N u + N v) ∧
    (∀ (c : K) v, N (c • v) = a c * N v) ∧ ∑ i, N (Pi.single i 1) = 1}

abbrev Fiber (a : AbsoluteValue K ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] := ↥(normSet a ι)

variable {a : AbsoluteValue K ℝ}

lemma nonneg (N : Fiber a ι) (v : V) : 0 ≤ N.val v := N.2.1 v
lemma add_le (N : Fiber a ι) (u v : V) : N.val (u+v) ≤ N.val u + N.val v := N.2.2.1 u v
lemma eval_smul (N : Fiber a ι) (c : K) (v : V) : N.val (c • v) = a c * N.val v := N.2.2.2.1 c v
lemma scale_one (N : Fiber a ι) : ∑ i, N.val (Pi.single i 1) = 1 := N.2.2.2.2
@[simp] lemma eval_zero (N : Fiber a ι) : N.val 0 = 0 := by simpa using eval_smul N 0 0

lemma le_coords (N : Fiber a ι) (v : V) : N.val v ≤ ∑ i, a (v i) * N.val (Pi.single i 1) := by
  suffices h : ∀ (s : Finset ι), N.val (∑ i ∈ s, v i • Pi.single i 1) ≤ ∑ i ∈ s, a (v i) * N.val (Pi.single i 1) by
    simpa only [← pi_eq_sum_univ'] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj h => simp only [Finset.sum_insert hj]; exact (add_le N _ _).trans <| add_le_add ((eval_smul N _ _).le) h

lemma le_box (N : Fiber a ι) (v : V) : N.val v ≤ ∑ i, a (v i) := by
  apply (le_coords N v).trans
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (a.nonneg _)
  rw [← scale_one N]
  exact Finset.single_le_sum (fun j _ => nonneg N (Pi.single j 1)) (Finset.mem_univ i)

theorem isClosed_normSet (a : AbsoluteValue K ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsClosed (normSet a ι) := by
  simp only [normSet, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun v => ?_) <| IsClosed.inter (isClosed_iInter fun u => isClosed_iInter fun v => ?_) <|
    IsClosed.inter (isClosed_iInter fun c => isClosed_iInter fun v => ?_) ?_
  · exact isClosed_le (g := fun N : (ι → K) → ℝ => N v) continuous_const (continuous_apply _)
  · exact isClosed_le (f := fun N : (ι → K) → ℝ => N (u+v)) (g := fun N : (ι → K) → ℝ => N u + N v) (continuous_apply _) ((continuous_apply _).add (continuous_apply _))
  · exact isClosed_eq (f := fun N : (ι → K) → ℝ => N (c • v)) (g := fun N : (ι → K) → ℝ => a c * N v) (continuous_apply _) (continuous_const.mul (continuous_apply _))
  · exact isClosed_eq (f := fun N : (ι → K) → ℝ => ∑ i, N (Pi.single i 1)) (continuous_finsetSum _ (fun _ _ => continuous_apply _)) continuous_const

instance compactFiber : CompactSpace (Fiber a ι) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_pi_infinite (s := fun v : V => Icc 0 (∑ i, a (v i))) fun _ => isCompact_Icc).of_isClosed_subset (isClosed_normSet a ι) ?_
  exact fun N h v => ⟨nonneg ⟨N,h⟩ v, le_box ⟨N,h⟩ v⟩

instance polishFiber [Countable K] : PolishSpace (Fiber a ι) := (isClosed_normSet a ι).polishSpace

instance fiberNonempty [Nonempty ι] : Nonempty (Fiber a ι) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨⟨fun v => a (v j), fun _ => a.nonneg _, fun _ _ => a.add_le _ _, fun c v => map_mul a c (v j), ?_⟩⟩
  simp [Pi.single_apply, apply_ite a]

lemma eval_continuous (v : V) : Continuous (fun N : Fiber a ι => N.val v) :=
  (continuous_apply v).comp continuous_subtype_val

/-- The zero set tested only on rational vectors; can be smaller than the kernel
of a continuous extension on the completed field. -/
def ker (N : Fiber a ι) : Submodule K V where
  carrier := {v | N.val v = 0}
  zero_mem' := eval_zero N
  add_mem' := by
    intro x y hx hy
    change N.val x = 0 at hx
    change N.val y = 0 at hy
    exact le_antisymm (by simpa only [hx, hy, add_zero] using add_le N x y) (nonneg N _)
  smul_mem' := fun c v hv => (eval_smul N c v).trans (by rw [hv, mul_zero])

lemma ker_ne_top (N : Fiber a ι) : ker N ≠ ⊤ := by
  intro h
  have hh (i : ι) : N.val (Pi.single i 1) = 0 := by change Pi.single i 1 ∈ ker N; rw [h]; trivial
  have := scale_one N
  simp [hh] at this

/-- The normalization factor for the contragredient chart action; absolute,
not projective, but the normalized action will be projective. -/
def mass (M : V ≃ₗ[K] V) (N : Fiber a ι) : ℝ := ∑ i, N.val (M.symm (Pi.single i 1))

lemma mass_pos (M : V ≃ₗ[K] V) (N : Fiber a ι) : 0 < mass M N := by
  apply Finset.sum_pos' (fun _ _ => nonneg N _)
  by_contra! h
  apply ker_ne_top N
  have hh (i : ι) : M.symm (Pi.single i 1) ∈ ker N :=
    le_antisymm (h i (Finset.mem_univ i)) (nonneg N _)
  apply top_unique
  intro v _
  have hv := congrArg M.symm (pi_eq_sum_univ' (M v))
  simp only [LinearEquiv.symm_apply_apply, map_sum, map_smul] at hv
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => (ker N).smul_mem _ (hh i)

lemma mass_continuous (M : V ≃ₗ[K] V) : Continuous (mass (a := a) M) :=
  continuous_finsetSum _ (fun _ _ => eval_continuous _)

/-- Transport along the invertible linear map `M`, then normalize the sum of the
values on the standard basis to 1. -/
def move (M : V ≃ₗ[K] V) (N : Fiber a ι) : Fiber a ι := by
  let s := mass M N
  have hs : 0 < s := mass_pos M N
  refine ⟨fun v => N.val (M.symm v) / s, ?_, ?_, ?_, ?_⟩
  · intro v; exact div_nonneg (nonneg N _) hs.le
  · intro u v; simp only [map_add, ← add_div]; exact div_le_div_of_nonneg_right (add_le N _ _) hs.le
  · intro c v; dsimp only; rw [map_smul, eval_smul, mul_div_assoc]
  · rw [← Finset.sum_div]; exact div_self hs.ne'

lemma move_apply (M : V ≃ₗ[K] V) (N : Fiber a ι) (v : V) :
    (move M N).val v = N.val (M.symm v) / mass M N := rfl

lemma move_continuous (M : V ≃ₗ[K] V) : Continuous (move (a := a) M) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (eval_continuous (M.symm v)).div (mass_continuous M) fun N => (mass_pos M N).ne'

@[simp] lemma move_refl (N : Fiber a ι) : move (.refl K V) N = N := by
  apply Subtype.ext; ext v; simp [move_apply, mass, scale_one]

lemma move_trans (M L : V ≃ₗ[K] V) (N : Fiber a ι) : move (M.trans L) N = move L (move M N) := by
  apply Subtype.ext; ext v
  change _ = N.val (M.symm (L.symm v)) / mass M N / mass L (move M N)
  have hh : mass L (move M N) = mass (M.trans L) N / mass M N := by
    unfold mass; simp only [move_apply, LinearEquiv.symm_trans_apply, Finset.sum_div]
    rfl
  rw [move_apply, hh, div_div_div_cancel_right₀ (mass_pos M N).ne']; rfl

lemma ker_move (M : V ≃ₗ[K] V) (N : Fiber a ι) : ker (move M N) = (ker N).map M.toLinearMap := by
  ext v
  change N.val (M.symm v) / mass M N = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (mass_pos M N).ne']
  exact ⟨fun h => ⟨M.symm v, h, M.apply_symm_apply _⟩, fun ⟨w, hw, h⟩ => by change N.val w = 0 at hw; subst v; simpa using hw⟩

/-- The projective rational kernel is measurable into the *discrete* space of
all rational flats in finite dimension. -/
lemma ker_measurable [Countable K] [MeasurableSpace (Submodule K V)] : Measurable (ker (ι := ι) (a := a)) := by
  classical
  have hsur : Function.Surjective (fun s : Finset V => Submodule.span K (s : Set V)) :=
    fun W => IsNoetherian.noetherian W
  let : Countable (Submodule K V) := hsur.countable
  apply measurable_to_countable
  intro N
  have he : ker ⁻¹' {ker N} = ⋂ v : V, {P : Fiber a ι | (P.val v = 0 ↔ N.val v = 0)} := by
    ext P; simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    exact SetLike.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro v
  exact ((isClosed_eq (eval_continuous v) continuous_const).measurableSet).iff (MeasurableSet.const _)

/-- A kernel-free fiber element has a strictly positive value on every nonzero
rational column. Thus if no proper nontrivial equivariant flat is admissible,
all the logarithms used in the chart are genuine. -/
lemma ker_eq_bot_iff (N : Fiber a ι) : ker N = ⊥ ↔ ∀ v : V, v ≠ 0 → 0 < N.val v := by
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h v hv; exact lt_of_le_of_ne (nonneg N _) (Ne.symm (fun he => hv (h v he)))
  · intro h v hv; by_contra hn; exact (h v hn).ne' hv

def linear (M : GL ι K) : V ≃ₗ[K] V := DistribMulAction.toLinearEquiv K V M

lemma move_scalar (c : Kˣ) (N : Fiber a ι) : move (linear (Matrix.GeneralLinearGroup.scalar ι c)) N = N := by
  have hc (v : V) : (linear (Matrix.GeneralLinearGroup.scalar ι c)).symm v = ((c⁻¹ : Kˣ) : K) • v := by
    simp [linear, ← map_inv, Units.smul_def]
  have hs : mass (linear (Matrix.GeneralLinearGroup.scalar ι c)) N = a ((c⁻¹ : Kˣ) : K) := by
    simp only [mass, hc, eval_smul, ← Finset.mul_sum, scale_one, mul_one]
  apply Subtype.ext; ext v
  rw [move_apply, hs, hc, eval_smul, mul_div_cancel_left₀ _ ((map_ne_zero _).mpr (Units.ne_zero _))]

/-- Action by homeomorphisms, not just measurable actions: the continuity is
needed to take stationary weak limits in each fiber. -/
def linearHomeo (M : V ≃ₗ[K] V) : Fiber a ι ≃ₜ Fiber a ι where
  toFun := move M
  invFun := move M.symm
  left_inv N := by rw [← move_trans]; simp
  right_inv N := by rw [← move_trans]; simp
  continuous_toFun := move_continuous M
  continuous_invFun := move_continuous M.symm

def glAction : GL ι K →* (Fiber a ι ≃ₜ Fiber a ι) where
  toFun M := linearHomeo (linear M)
  map_one' := by
    ext N : 1
    have h : linear (1 : GL ι K) = .refl K V := by ext v : 1; simp [linear]
    change move _ N = N
    rw [h, move_refl]
  map_mul' M L := by
    ext N : 1
    have h : linear (M*L) = (linear L).trans (linear M) := by ext v : 1; simp [linear, mul_smul]
    change move _ N = move _ (move _ N)
    rw [h, move_trans]

def projectiveAction : PGL(ι,K) →* (Fiber a ι ≃ₜ Fiber a ι) :=
  Matrix.ProjGenLinGroup.lift glAction (by ext c N : 2; exact move_scalar c N)

theorem projectiveAction_mk (M : GL ι K) (N : Fiber a ι) :
    projectiveAction (.mk M : PGL(ι,K)) N = move (linear M) N := rfl

/-- Pointwise log record after *both* a chart change and a primitive-column
rescaling. The first additive term is common to all columns and depends on
the linear representative of the chart change. -/
theorem log_move (M : V ≃ₗ[K] V) (N : Fiber a ι) (c : Kˣ) {v : V} (hv : N.val v ≠ 0) :
    Real.log ((move M N).val ((c : K) • M v)) = - Real.log (mass M N) + Real.log (N.val v) + Real.log (a (c : K)) := by
  simp only [move_apply, map_smul, LinearEquiv.symm_apply_apply, eval_smul]
  rw [Real.log_div (mul_ne_zero ((map_ne_zero _).mpr c.ne_zero) hv) (mass_pos M N).ne',
    Real.log_mul ((map_ne_zero _).mpr c.ne_zero) hv]
  abel

/-! Coordinatewise action on the compact product of seminorm fibers. -/
variable {P : Type*} (places : P → AbsoluteValue K ℝ)

abbrev NormPack (ι : Type*) [Fintype ι] [DecidableEq ι] := (p : P) → Fiber (places p) ι

def packAction : PGL(ι,K) →* (NormPack places ι ≃ₜ NormPack places ι) where
  toFun M := Homeomorph.piCongrRight (fun p => (projectiveAction (a := places p)) M)
  map_one' := Homeomorph.ext (fun x => funext fun p => by simp)
  map_mul' M L := Homeomorph.ext (fun x => funext fun p => by simp)

def record (N : NormPack places ι) (v : V) : P → ℝ := fun p => Real.log ((N p).val v)

lemma record_measurable [Countable K] (v : V) : Measurable (fun N : NormPack places ι => record places N v) := by
  apply measurable_pi_lambda
  intro p
  exact Real.measurable_log.comp ((eval_continuous v).measurable.comp (measurable_pi_apply p))

/-- The vector comparison at all chosen places simultaneously; no compactness
or boundedness hypothesis on the individual gains. -/
theorem record_compare (M : GL ι K) (N : NormPack places ι) (v : V) (h : ∀ p, v ∉ ker (N p)) (c : Kˣ) :
    record places (packAction places (.mk M : PGL(ι,K)) N) ((c : K) • linear M v) =
      (fun p => - Real.log (mass (linear M) (N p))) + record places N v + (fun p => Real.log (places p (c : K))) := by
  ext p
  exact log_move (linear M) (N p) c (h p)

/-- All countability/topology instances needed for the number-field compact fiber. -/
theorem countable_numberField (K : Type*) [Field K] [NumberField K] : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

theorem pack_properties [Countable K] [Countable P] [Nonempty ι] :
    Nonempty (NormPack places ι) ∧ CompactSpace (NormPack places ι) ∧ PolishSpace (NormPack places ι) := by
  exact ⟨inferInstance,inferInstance,inferInstance⟩

#print axioms compactFiber
#print axioms ker_measurable
#print axioms packAction
#print axioms record_compare
#print axioms pack_properties
end E101Fiber24
