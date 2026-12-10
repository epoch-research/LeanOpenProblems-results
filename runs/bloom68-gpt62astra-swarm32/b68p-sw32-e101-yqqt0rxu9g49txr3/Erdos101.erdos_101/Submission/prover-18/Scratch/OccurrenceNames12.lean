import Submission.Scratch.OccurrenceGrid12

/-! # Event and line names in the occurrence register
A canonical line name is the least active occurrence in its entire true-name class, not
one representative per geometric coefficient. For any fixed candidate occurrence there are
only finitely many earlier tests, so the representative mask is clopen. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Erdos101.OccurrenceGrid
variable {M : ℝ≥0}

private theorem closed_when {A : Type*} [TopologicalSpace A] {P Q : A → Prop}
    (hp : IsOpen {x | P x}) (hq : IsClosed {x | Q x}) : IsClosed {x | P x → Q x} := by
  convert hp.isClosed_compl.union hq using 1
  ext x; change (_ → _) ↔ ¬ _ ∨ _; tauto

private theorem transfer {N : Type*} {h : ℝ} {d : N → Stencil M} {X : Book M}
    (hX : X ∈ hull h d) {P : Book M → Prop} (hc : IsClosed {Y | P Y})
    (hs : ∀ n z, P (shift z ((d n).pack h))) : P X :=
  hc.closure_subset_iff.mpr (by rintro _ ⟨n,z,rfl⟩; exact hs n z) hX

section Rules
variable {N : Type*} {h : ℝ} {d : N → Stencil M} {X : Book M} (hX : X ∈ hull h d)
include hX

theorem equivalence_hull : Equivalence (same X) where
  refl a := transfer hX (isClopen_same a a).1 fun n z =>
    ((d n).same_pack h (back z a) (back z a)).mpr rfl
  symm := by
    intro a b; apply transfer hX (closed_when (isClopen_same a b).2 (isClopen_same b a).1)
    intro n z; change same ((d n).pack h) (back z a) (back z b) → same ((d n).pack h) (back z b) (back z a)
    simp only [Stencil.same_pack]; exact Eq.symm
  trans := by
    intro a b c; apply transfer hX (closed_when (isClopen_same a b).2
      (closed_when (isClopen_same b c).2 (isClopen_same a c).1))
    intro n z; change same ((d n).pack h) (back z a) (back z b) → same ((d n).pack h) (back z b) (back z c) → same ((d n).pack h) (back z a) (back z c)
    simp only [Stencil.same_pack]; exact Eq.trans

theorem coeff_same (hh : h ≠ 0) (a b : Occ) : live X a.1 → live X b.1 → same X a b → coeff h X a = coeff h X b := by
  apply transfer hX (closed_when (isClopen_live _).2 (closed_when (isClopen_live _).2
    (closed_when (isClopen_same _ _).2 (isClosed_eq (continuous_coeff h _) (continuous_coeff h _)))))
  intro n z ha hb hs
  obtain ⟨e,he⟩ := ((d n).live_pack h (back z a).1).mp ha
  obtain ⟨f,hf⟩ := ((d n).live_pack h (back z b).1).mp hb
  change same ((d n).pack h) (back z a) (back z b) at hs
  rw [(d n).same_pack] at hs
  simp [Stencil.lineName,he,hf] at hs
  rw [coeff_shift,coeff_shift,(d n).coeff_pack hh he,(d n).coeff_pack hh hf,hs]

theorem separated_hull {s : ℝ} (hh : h ≠ 0) (hs : ∀ n, (d n).Separated s) {a b : Cell}
    (hne : a ≠ b) : live X a → live X b → s ≤ dist (pos h X a) (pos h X b) := by
  apply transfer hX (closed_when (isClopen_live _).2 (closed_when (isClopen_live _).2
    (isClosed_le continuous_const ((continuous_pos h a).dist (continuous_pos h b)))))
  intro n z ha hb
  obtain ⟨e,he⟩ := ((d n).live_pack h (a+z)).mp ha
  obtain ⟨f,hf⟩ := ((d n).live_pack h (b+z)).mp hb
  have hef : e ≠ f := by
    rintro rfl; exact hne (add_right_cancel (((d n).tile_eq_of_owner he).symm.trans ((d n).tile_eq_of_owner hf)))
  simpa only [pos_shift,(d n).pos_pack hh he,(d n).pos_pack hh hf,dist_sub_right] using hs n hef

theorem bands_hull (B : Fin 4 → Set ℝ) (hb : ∀ k, IsClosed (B k))
    (hd : ∀ n e k, ((d n).line ((d n).edge e k)).1 ∈ B k) (c : Cell) (k : Fin 4) :
    live X c → slope X (c,k) ∈ B k := by
  apply transfer hX (closed_when (isClopen_live _).2 ((hb _).preimage
    (show Continuous (fun X : Book M => slope X (c,k)) by unfold slope; fun_prop)))
  intro n z hc; obtain ⟨e,he⟩ := ((d n).live_pack h (c+z)).mp hc
  simpa only [slope,shift,Stencil.pack,he,Stencil.rowOf] using hd n e k
end Rules

/-- Fixed coordinate numbering, used only to enumerate a sample. Not invariant labels. -/
def serial : Occ ≃ ℕ := @Denumerable.eqv _ (Denumerable.ofEncodableOfInfinite Occ)

def linked (X : Book M) (a b : Occ) : Prop := b = a ∨ live X b.1 ∧ same X a b

def first (X : Book M) (a b : Occ) : Prop :=
  linked X a b ∧ ∀ i : Fin (serial b), ¬linked X a (serial.symm i)

theorem isClopen_linked (a b : Occ) : IsClopen {X : Book M | linked X a b} := by
  by_cases h : b = a
  · simpa [linked,h] using (isClopen_univ : IsClopen (Set.univ : Set (Book M)))
  · simp only [linked,h,false_or]; exact (isClopen_live (M := M) b.1).inter (isClopen_same a b)

theorem isClopen_first (a b : Occ) : IsClopen {X : Book M | first X a b} := by
  have H := isClopen_iInter_of_finite (fun i : Fin (serial b) => (isClopen_linked (M := M) a (serial.symm i)).compl)
  convert (isClopen_linked (M := M) a b).inter H using 1; ext; simp [first]

theorem exists_first (X : Book M) (a : Occ) : ∃ b, first X a b := by
  classical
  have H : ∃ i : ℕ, linked X a (serial.symm i) := ⟨serial a, Or.inl (serial.symm_apply_apply a)⟩
  refine ⟨serial.symm (Nat.find H), Nat.find_spec H, ?_⟩
  intro i; exact Nat.find_min H (by simpa using i.prop)

theorem first_unique {X : Book M} {a b c : Occ} (hb : first X a b) (hc : first X a c) : b = c := by
  apply serial.injective
  have aux {i j : Occ} (hi : first X a i) (hj : first X a j) : serial i ≤ serial j := by
    by_contra! hh; exact hi.2 ⟨serial j,hh⟩ (by simpa using hj.1)
  exact le_antisymm (aux hb hc) (aux hc hb)

def parent (X : Book M) (a : Occ) : Occ := (exists_first X a).choose

theorem parent_spec (X : Book M) (a : Occ) : first X a (parent X a) := (exists_first X a).choose_spec

theorem parent_eq_iff (X : Book M) (a b : Occ) : parent X a = b ↔ first X a b :=
  ⟨fun H => H ▸ parent_spec X a, first_unique (parent_spec X a)⟩

theorem continuous_parent (a : Occ) : Continuous (fun X : Book M => parent X a) := by
  rw [continuous_discrete_rng]; intro b
  have H : (fun X : Book M => parent X a) ⁻¹' {b} = {X | first X a b} := Set.ext fun X => parent_eq_iff X a b
  rw [H]; exact (isClopen_first _ _).2

def rep (X : Book M) (a : Occ) : Prop := live X a.1 ∧ parent X a = a

theorem isClopen_rep (a : Occ) : IsClopen {X : Book M | rep X a} :=
  (isClopen_live _).inter ((isClopen_discrete {a}).preimage (continuous_parent a))

section Canon
variable {X : Book M} (He : Equivalence (same X))
include He

theorem linked_iff {a b : Occ} (ha : live X a.1) : linked X a b ↔ live X b.1 ∧ same X a b := by
  constructor
  · rintro (rfl|H); exact ⟨ha,He.refl _⟩; exact H
  · exact Or.inr

theorem live_parent {a : Occ} (ha : live X a.1) : live X (parent X a).1 ∧ same X a (parent X a) :=
  (linked_iff He ha).mp (parent_spec X a).1

theorem parent_eq_parent_iff {a b : Occ} (ha : live X a.1) (hb : live X b.1) :
    parent X a = parent X b ↔ same X a b := by
  constructor
  · intro H; have H' := (live_parent He ha).2; rw [H] at H'
    exact He.trans H' (He.symm (live_parent He hb).2)
  · intro H
    have aux (c : Occ) : linked X a c ↔ linked X b c := by
      rw [linked_iff He ha,linked_iff He hb]; exact and_congr_right fun _ => ⟨He.trans (He.symm H), He.trans H⟩
    apply (parent_eq_iff _ _ _).mpr
    simpa only [first,aux] using parent_spec X b

theorem rep_parent {a : Occ} (ha : live X a.1) : rep X (parent X a) := by
  have hp := live_parent He ha
  exact ⟨hp.1, ((parent_eq_parent_iff He ha hp.1).mpr hp.2).symm⟩

theorem eq_of_rep_of_same {a b : Occ} (ha : rep X a) (hb : rep X b) (H : same X a b) : a = b :=
  ha.2.symm.trans (((parent_eq_parent_iff He ha.1 hb.1).mpr H).trans hb.2)

end Canon

/-- On a translated picture, take the corresponding parent in the old picture. The shift
on true line names depends on the sample (the serial order itself need not be invariant). -/
def oldName (X : Book M) (z : Cell) (b : Occ) : Occ := parent X (back z b)

theorem continuous_oldName (z : Cell) (b : Occ) : Continuous (fun X : Book M => oldName X z b) :=
  continuous_parent _

theorem equiv_shift {X : Book M} (he : Equivalence (same X)) (z : Cell) : Equivalence (same (shift z X)) :=
  ⟨fun a => he.refl (back z a), fun hab => he.symm hab, fun hab hbc => he.trans hab hbc⟩

theorem oldName_parent {X : Book M} (he : Equivalence (same X)) (z : Cell) (a : Occ)
    (ha : live (shift z X) a.1) : oldName X z (parent (shift z X) a) = parent X (back z a) := by
  have H := live_parent (equiv_shift he z) ha
  exact ((parent_eq_parent_iff he (a := back z a) (b := back z (parent (shift z X) a)) ha H.1).mpr H.2).symm

def nameEquiv {X : Book M} (he : Equivalence (same X)) (z : Cell) :
    {a // rep (shift z X) a} ≃ {b // rep X b} where
  toFun a := ⟨oldName X z a, rep_parent he a.prop.1⟩
  invFun b := ⟨parent (shift z X) (back (-z) b), rep_parent (equiv_shift he z) (by
    simpa [back,live,shift] using b.prop.1)⟩
  left_inv a := by
    apply Subtype.ext
    have h : live X (back z a).1 := a.prop.1
    have H := live_parent he h
    have H₁ : live (shift z X) (back (-z) (parent X (back z a))).1 := by simpa [back,live,shift] using H.1
    have H₂ : same (shift z X) a (back (-z) (parent X (back z a))) := by simpa [same,shift,back] using H.2
    exact ((parent_eq_parent_iff (equiv_shift he z) a.prop.1 H₁).mpr H₂).symm.trans a.prop.2
  right_inv b := by
    apply Subtype.ext
    have hb : live (shift z X) (back (-z) b).1 := by simpa [back,live,shift] using b.prop.1
    change oldName X z (parent (shift z X) (back (-z) b)) = b.val
    rw [oldName_parent he z _ hb]
    simpa [back] using b.prop.2

/-- For open windows distinct true names can be counted by a sum of open tests. -/
def namesIn (h : ℝ) (U : Set Plane) (X : Book M) : Set Occ := {a | rep X a ∧ coeff h X a ∈ U}
def countNames (h : ℝ) (U : Set Plane) (X : Book M) : ℝ≥0∞ := Measure.count (namesIn h U X)

theorem countNames_eq_tsum (h : ℝ) (U : Set Plane) (X : Book M) :
    countNames h U X = ∑' a : Occ, ({Y : Book M | a ∈ namesIn h U Y}.indicator (fun _ => (1:ℝ≥0∞)) X) := by
  classical
  rw [countNames,Measure.count_apply (Set.to_countable _).measurableSet, ← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : Occ => (1:ℝ≥0∞))]
  rfl

theorem isOpen_mem_namesIn (h : ℝ) {U : Set Plane} (hU : IsOpen U) (a : Occ) :
    IsOpen {Y : Book M | a ∈ namesIn h U Y} := (isClopen_rep a).2.inter (hU.preimage (continuous_coeff h a))

theorem lowerSemicontinuous_countNames (h : ℝ) {U : Set Plane} (hU : IsOpen U) :
    LowerSemicontinuous (countNames (M := M) h U) := by
  simp_rw [funext (countNames_eq_tsum h U)]
  exact lowerSemicontinuous_tsum fun a => (isOpen_mem_namesIn h hU a).lowerSemicontinuous_indicator zero_le

end Erdos101.OccurrenceGrid
