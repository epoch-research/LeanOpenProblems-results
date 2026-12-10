import Submission.Scratch.RulerSeed12

/-! # Determination of scalar affine-on-row flexes by a labelled finite seed

One row with two distinct parent slopes suffices for scalar interpolation. In
particular this step does not require the event coordinates or any boundedness
of the flex. The scalar field can be the reals or the generated coefficient field.
-/

namespace Erdos101.RulerBridge

open RulerSeed

variable {I J K T : Type*} [Field K] {H : J → Set I} {m : I → K} {t : J → T}

/-- No bound on `z`, global choice of affine coefficients, or finite roster is assumed. -/
def Supported (H : J → Set I) (m z : I → K) : Prop :=
  ∀ e, ∃ A B : K, ∀ i ∈ H e, z i = A + B * m i

/-- The actual submodule of all scalar ordinate flexes. -/
def flexSpace (H : J → Set I) (m : I → K) : Submodule K (I → K) where
  carrier := {z | Supported H m z}
  zero_mem' := fun _ => ⟨0,0,by simp⟩
  add_mem' := by
    intro z w hz hw e
    obtain ⟨a,b,hz⟩ := hz e
    obtain ⟨c,d,hw⟩ := hw e
    refine ⟨a+c,b+d,fun i hi => ?_⟩
    change z i + w i = _
    rw [hz i hi,hw i hi]; ring
  smul_mem' := by
    intro k z hz e
    obtain ⟨a,b,hz⟩ := hz e
    refine ⟨k*a,k*b,fun i hi => ?_⟩
    change k * z i = _
    rw [hz i hi]; ring

@[simp] theorem mem_flexSpace {z : I → K} : z ∈ flexSpace H m ↔ Supported H m z := Iff.rfl

theorem const_supported (a : K) : Supported H m (fun _ => a) := fun _ => ⟨a,0,by simp⟩

theorem slope_supported : Supported H m m := fun _ => ⟨0,1,by simp⟩

/-- On a single row the target ordinate is already fixed by the two parent ordinates. -/
theorem interpolate_row {z : I → K} (hz : Supported H m z) {i a b : I} {e : J}
    (hr : Row H m i a b e) : z i = z a + ((z b - z a) / (m b - m a)) * (m i - m a) := by
  obtain ⟨A,B,h⟩ := hz e
  have hB : (z b - z a) / (m b - m a) = B := by
    apply (div_eq_iff (sub_ne_zero.mpr hr.lr.symm)).mpr
    rw [h a hr.left,h b hr.right]; ring
  rw [hB,h i hr.root,h a hr.left]; ring

/-- On a *single* row, pinning both parents to zero pins the target. -/
theorem zero_of_row {z : I → K} (hz : Supported H m z) {i a b : I} {e : J}
    (hr : Row H m i a b e) (ha : z a = 0) (hb : z b = 0) : z i = 0 := by
  rw [interpolate_row hz hr,ha,hb]; simp

/-- Pinning to a second solution also propagates through just one row. -/
theorem eq_of_row {z w : I → K} (hz : Supported H m z) (hw : Supported H m w)
    {i a b : I} {e : J} (hr : Row H m i a b e) (ha : z a = w a) (hb : z b = w b) : z i = w i :=
  sub_eq_zero.mp <| zero_of_row ((flexSpace H m).sub_mem hz hw) hr (sub_eq_zero.mpr ha) (sub_eq_zero.mpr hb)

theorem eq_of_reached {S : Finset I} {z w : I → K} (hz : Supported H m z) (hw : Supported H m w)
    (hs : ∀ i ∈ S, z i = w i) {i : I} (hi : Reached S (fourParents H m t) i) : z i = w i := by
  refine hi.induction_on hs ?_
  rintro i a b c d ⟨e,f,hef,hr,hr'⟩ ha hb _ _
  exact eq_of_row hz hw hr ha hb

/-- This same interpolation propagates membership in any coefficient subfield.
This does *not* require that the per-event witnesses `A,B` be in that subfield. -/
theorem supported_mem_of_reached {S : Finset I} (F : Subfield K) {z : I → K} (hz : Supported H m z)
    (hm : ∀ i, m i ∈ F) (hs : ∀ i ∈ S, z i ∈ F) {i : I} (hi : Reached S (fourParents H m t) i) :
    z i ∈ F := by
  refine hi.induction_on hs ?_
  rintro i a b c d ⟨e,f,hef,hr,hr'⟩ ha hb _ _
  rw [interpolate_row hz hr]
  exact F.add_mem ha (F.mul_mem (F.div_mem (F.sub_mem hb ha) (F.sub_mem (hm b) (hm a)))
    (F.sub_mem (hm i) (hm a)))

/-- A linear restriction to the coordinates of the actual finite seed. -/
def restrictSeed (S : Finset I) (V : Submodule K (I → K)) : V →ₗ[K] (S → K) where
  toFun z s := z.val s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Works for the entire flex space, or for any given subspace of supported marks. -/
theorem restrictSeed_injective {S : Finset I} (cover : ∀ i, Reached S (fourParents H m t) i)
    {V : Submodule K (I → K)} (hV : V ≤ flexSpace H m) : Function.Injective (restrictSeed S V) := by
  intro z w he
  apply Subtype.ext
  funext i
  exact eq_of_reached (hV z.property) (hV w.property) (fun s hs => congrFun he ⟨s,hs⟩) (cover i)

theorem finiteDimensional_of_supported {S : Finset I} (cover : ∀ i, Reached S (fourParents H m t) i)
    {V : Submodule K (I → K)} (hV : V ≤ flexSpace H m) : FiniteDimensional K V :=
  FiniteDimensional.of_injective (restrictSeed S V) (restrictSeed_injective cover hV)

theorem finrank_le_card_of_supported {S : Finset I} (cover : ∀ i, Reached S (fourParents H m t) i)
    {V : Submodule K (I → K)} (hV : V ≤ flexSpace H m) : Module.finrank K V ≤ S.card := by
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    (LinearMap.finrank_le_finrank_of_injective (restrictSeed_injective cover hV))

/-- Restrictions of independent supported rows remain independent on the seed. -/
theorem independent_on_seed {S : Finset I} (cover : ∀ i, Reached S (fourParents H m t) i)
    {R : Type*} {g : R → I → K} (hg : ∀ r, Supported H m (g r)) (hli : LinearIndependent K g) :
    LinearIndependent K (fun r (s : S) => g r s) := by
  let V := flexSpace H m
  let G (r : R) : V := ⟨g r, hg r⟩
  have hG : LinearIndependent K G := LinearIndependent.of_comp V.subtype hli
  exact hG.map' (restrictSeed S V) (LinearMap.ker_eq_bot.mpr (restrictSeed_injective cover le_rfl))

/-- In particular bounded or intrinsic-independent families in the full ambient function space
have size at most the seed cardinality, without topology or a norm on the roster. -/
theorem card_le_of_independent {S : Finset I} (cover : ∀ i, Reached S (fourParents H m t) i)
    {R : Type*} [Fintype R] {g : R → I → K} (hg : ∀ r, Supported H m (g r))
    (hli : LinearIndependent K g) : Fintype.card R ≤ S.card := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using (independent_on_seed cover hg hli).fintype_card_le_finrank

/-- Transport a cover to slopes in the coefficient field: only the row inequalities need
survive; the event-clock type and the root/parent labels do not change. -/
theorem reached_change_slope {M N : Type*} {m₀ : I → M} {m₁ : I → N} {S : Finset I} {i : I}
    (hne : ∀ a b, m₀ a ≠ m₀ b → m₁ a ≠ m₁ b) (hi : Reached S (fourParents H m₀ t) i) :
    Reached S (fourParents H m₁ t) i := by
  have row {i a b : I} {e : J} (h : Row H m₀ i a b e) : Row H m₁ i a b e :=
    ⟨h.root,h.left,h.right,hne _ _ h.sl,hne _ _ h.sr,hne _ _ h.lr⟩
  refine hi.induction_on (fun _ h => Reached.seed h) ?_
  rintro i a b c d ⟨e,f,ht,h₁,h₂⟩ ha hb hc hd
  exact Reached.join ⟨e,f,ht,row h₁,row h₂⟩ ha hb hc hd

end Erdos101.RulerBridge
