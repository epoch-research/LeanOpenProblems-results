import Mathlib

/-! A universe-preserving construction of stages that contain every subset of their past,
with independently many copies determined by a parameter `R P` at each stage. -/

namespace E595Host

universe u

variable (I : Type u) [LinearOrder I] [WellFoundedLT I] (R : Type u → Type u)

/-- All formal sites at stage `i`. Each site specifies a set of sites from earlier stages
and an independent parameter. -/
noncomputable def Layer (i : I) : Type u :=
  (wellFounded_lt (α := I)).fix (C := fun _ => Type u)
    (fun i p => let P := (j : Set.Iio i) × p j.1 j.2; Set P × R P) i

/-- All sites at all stages. -/
abbrev Site := (i : I) × Layer I R i

/-- All sites from stages before stage `i`. -/
abbrev Prior (i : I) := (j : Set.Iio i) × Layer I R j.1

private theorem layer_eq (i : I) : Layer I R i = (Set (Prior I R i) × R (Prior I R i)) := by
  unfold Layer
  rw [WellFounded.fix_eq]
  rfl

/-- Unpack the bag and parameter of a formal site. -/
noncomputable def equivLayer (i : I) : Layer I R i ≃ Set (Prior I R i) × R (Prior I R i) :=
  Equiv.cast (layer_eq I R i)

variable {I R}

/-- Include the earlier sites into all sites. -/
@[match_pattern] def old {i : I} (p : Prior I R i) : Site I R :=
  ⟨p.1.1, p.2⟩

@[simp] lemma old_fst {i : I} (p : Prior I R i) : (old p).1 = p.1.1 := rfl

lemma old_lt {i : I} (p : Prior I R i) : (old p).1 < i := p.1.2

/-- Regard a site known to be early as a member of `Prior`. -/
def toPrior {i : I} (x : Site I R) (h : x.1 < i) : Prior I R i := ⟨⟨x.1,h⟩,x.2⟩

@[simp] lemma old_toPrior {i : I} (x : Site I R) (h : x.1 < i) : old (toPrior x h) = x := rfl

@[simp] lemma toPrior_old {i : I} (p : Prior I R i) : toPrior (old p) (old_lt p) = p := rfl

lemma old_injective {i : I} : Function.Injective (old (R := R) (i := i)) := by
  intro x y h
  simpa only [toPrior_old] using congrArg (fun z : {z : Site I R // z.1 < i} => toPrior z.1 z.2)
    (Subtype.ext h : (⟨old x, old_lt x⟩ : {z : Site I R // z.1 < i}) = ⟨old y, old_lt y⟩)

/-- Make a formal site from its bag and parameter. -/
noncomputable def root (i : I) (bag : Set (Prior I R i)) (r : R (Prior I R i)) : Site I R :=
  ⟨i, (equivLayer I R i).symm (bag, r)⟩

@[simp] lemma root_fst (i : I) (bag : Set (Prior I R i)) (r : R (Prior I R i)) :
    (root i bag r).1 = i := rfl

/-- The desired neighbors (before checking for triangles). -/
noncomputable def want (x : Site I R) : Set (Site I R) :=
  old '' ((equivLayer I R x.1) x.2).1

@[simp] lemma want_root (i : I) (bag : Set (Prior I R i)) (r : R (Prior I R i)) :
    want (root i bag r) = old '' bag := by
  change old '' (((equivLayer I R i) ((equivLayer I R i).symm (bag, r))).1) = old '' bag
  rw [Equiv.apply_symm_apply]

lemma want_lt {x y : Site I R} (h : x ∈ want y) : x.1 < y.1 := by
  obtain ⟨p,-,rfl⟩ := h
  exact old_lt p

/-- If the bag is obtained by taking a subset of earlier sites, the raw neighborhood
is exactly that subset. -/
lemma want_root_eq {i : I} (Y : Set (Site I R)) (hY : ∀ x ∈ Y, x.1 < i)
    (r : R (Prior I R i)) : want (root i {p | old p ∈ Y} r) = Y := by
  rw [want_root]
  ext x
  exact ⟨fun ⟨_,hp,h⟩ => h ▸ hp, fun h => ⟨toPrior x (hY x h), h, rfl⟩⟩

/-- Different parameter values give different sites even when the bags vary. -/
lemma root_param_eq {i : I} {A B : Set (Prior I R i)} {r s : R (Prior I R i)}
    (h : root i A r = root i B s) : r = s := by
  have h' := Sigma.mk.inj h
  have h'' := eq_of_heq h'.2
  simpa only [root, Equiv.apply_symm_apply] using
    congrArg (fun a => ((equivLayer I R i) a).2) h''

end E595Host
