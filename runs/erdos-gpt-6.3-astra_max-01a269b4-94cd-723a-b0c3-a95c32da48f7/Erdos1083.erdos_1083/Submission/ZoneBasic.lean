import FormalConjecturesUtil

/-! # Boolean signs, projections, cubes and the hypotheses of the zone bound

A sign on a set of coordinates is represented by a total function padded with
`false`. In the predicate `Cube`, coordinates outside `S` are simply ignored.
-/

open Finset

namespace Erdos1083.Zone

variable {I : Type*} [DecidableEq I]

/-- Restrict a sign pattern, using false outside the given coordinates. -/
def restrict (S : Finset I) (p : I → Bool) (i : I) : Bool :=
  if i ∈ S then p i else false

/-- All fillings of the coordinates in `J` are possible in `P`, viewed on `S`. -/
def Cube (P : Finset (I → Bool)) (S : Finset I) (p : I → Bool) (J : Finset I) : Prop :=
  ∀ q : I → Bool, (∀ i ∈ S \ J, q i = p i) → ∃ r ∈ P, ∀ i ∈ S, r i = q i

/-- The possible directions of the `a`-cubes through `p`. -/
noncomputable def cubes (P : Finset (I → Bool)) (S : Finset I) (p : I → Bool)
    (a : ℕ) : Finset (Finset I) := by
  classical
  exact {J ∈ S.powersetCard a | Cube P S p J}

/-- Directions in which the cube with free coordinates `J` can be enlarged. -/
noncomputable def extensions (P : Finset (I → Bool)) (S : Finset I) (p : I → Bool)
    (J : Finset I) : Finset I := by
  classical
  exact {i ∈ S \ J | Cube P S p (insert i J)}

variable {P Z : Finset (I → Bool)} {S T J L : Finset I} {p q : I → Bool} {a : ℕ} {i : I}

@[simp] theorem restrict_apply_of_mem (hi : i ∈ S) : restrict S p i = p i := if_pos hi

@[simp] theorem restrict_apply_of_notMem (hi : i ∉ S) : restrict S p i = false := if_neg hi

theorem restrict_eq_iff : restrict S p = restrict S q ↔ ∀ i ∈ S, p i = q i := by
  constructor
  · intro h i hi
    simpa [hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ S <;> simp [hi, h]

theorem restrict_restrict (h : T ⊆ S) (p : I → Bool) :
    restrict T (restrict S p) = restrict T p :=
  restrict_eq_iff.mpr fun _ hi => restrict_apply_of_mem (h hi)

theorem mem_cubes : J ∈ cubes P S p a ↔ J ⊆ S ∧ #J = a ∧ Cube P S p J := by
  classical
  simp only [cubes, mem_filter, mem_powersetCard, and_assoc]

theorem mem_extensions : i ∈ extensions P S p J ↔
    i ∈ S ∧ i ∉ J ∧ Cube P S p (insert i J) := by
  classical
  simp only [extensions, mem_filter, mem_sdiff, and_assoc]

theorem Cube.change_pattern (h : Cube P S p J) (he : ∀ i ∈ S \ J, p i = q i) : Cube P S q J := by
  intro r hr
  exact h r fun i hi => (hr i hi).trans (he i hi).symm

@[simp] theorem cube_restrict_iff : Cube P S (restrict S p) J ↔ Cube P S p J :=
  ⟨fun h => h.change_pattern fun _ hi => restrict_apply_of_mem (mem_sdiff.mp hi).1,
   fun h => h.change_pattern fun _ hi => (restrict_apply_of_mem (mem_sdiff.mp hi).1).symm⟩

@[simp] theorem extensions_restrict (P : Finset (I → Bool)) (S : Finset I) (p : I → Bool)
    (J : Finset I) : extensions P S (restrict S p) J = extensions P S p J := by
  ext i
  simp only [mem_extensions, cube_restrict_iff]

theorem Cube.mono (h : Cube P S p L) (hJ : J ⊆ L) : Cube P S p J := by
  intro q hq
  apply h q
  intro i hi
  obtain ⟨hi, hiL⟩ := mem_sdiff.mp hi
  exact hq i (mem_sdiff.mpr ⟨hi, fun h => hiL (hJ h)⟩)

theorem Cube.project (h : Cube P S p J) (hT : T ⊆ S) : Cube P T (restrict T p) J := by
  intro q hq
  let r : I → Bool := fun i => if i ∈ T then q i else p i
  have hr : ∀ i ∈ S \ J, r i = p i := by
    intro i hi
    by_cases hiT : i ∈ T
    · simpa [r, hiT] using hq i (mem_sdiff.mpr ⟨hiT, (mem_sdiff.mp hi).2⟩)
    · simp [r, hiT]
  obtain ⟨x, hx, he⟩ := h r hr
  exact ⟨x, hx, fun i hi => by simpa [r, hi] using he i (hT hi)⟩

/-- Two parallel cubes over the same erased pattern give a cube one dimension higher. -/
theorem Cube.join (hp : Cube P S p J) (hq : Cube P S q J)
    (he : restrict (S.erase i) p = restrict (S.erase i) q) (hne : p i ≠ q i) :
    Cube P S p (insert i J) := by
  intro r hr
  have hoff : ∀ j ∈ S \ J, j ≠ i → r j = p j := by
    intro j hj hji
    obtain ⟨hjS, hjJ⟩ := mem_sdiff.mp hj
    exact hr j (mem_sdiff.mpr ⟨hjS, by simp [hji, hjJ]⟩)
  by_cases hri : r i = p i
  · apply hp r
    intro j hj
    by_cases hji : j = i
    · subst j; exact hri
    exact hoff j hj hji
  · apply hq r
    intro j hj
    by_cases hji : j = i
    · subst j
      revert hne hri
      cases r i <;> cases p i <;> cases q i <;> decide
    exact (hoff j hj hji).trans (restrict_eq_iff.mp he j
      (mem_erase.mpr ⟨hji, (mem_sdiff.mp hj).1⟩))

variable [Fintype I]

/-- The trace of a family on `S`, with equal restrictions counted just once. -/
def proj (Z : Finset (I → Bool)) (S : Finset I) : Finset (I → Bool) :=
  Z.image (restrict S)

/-- The local extension hypothesis on the ambient sign family `P`. -/
def TwoExtensions (n : ℕ) (P Z : Finset (I → Bool)) : Prop :=
  ∀ S, ∀ p ∈ proj Z S, ∀ J ⊆ S, #J = n - 1 → #(extensions P S p J) ≤ 2

/-- A polynomial bound on all traces of `Z`. -/
def Growth (n : ℕ) (C : ℝ) (Z : Finset (I → Bool)) : Prop :=
  ∀ S, (#(proj Z S) : ℝ) ≤ C * (#S + 1 : ℝ) ^ (n - 1)

/-- The base case for descent on flags, counting incidences entirely in `Z`. -/
def Base (n : ℕ) (C : ℝ) (Z : Finset (I → Bool)) : Prop :=
  ∀ S, ((∑ p ∈ proj Z S, #(cubes Z S p n) : ℕ) : ℝ) ≤ C * (#S + 1 : ℝ) ^ (n - 1)

@[simp] theorem proj_univ (Z : Finset (I → Bool)) : proj Z univ = Z := by
  have e : restrict (univ : Finset I) = id := by funext p i; simp
  simp [proj, e]

theorem mem_proj : p ∈ proj Z S ↔ ∃ r ∈ Z, restrict S r = p := mem_image

theorem cube_iff_mem_proj : Cube P S p J ↔
    ∀ q : I → Bool, (∀ i ∈ S \ J, q i = p i) → restrict S q ∈ proj P S := by
  simp only [Cube, mem_proj, restrict_eq_iff]

theorem cube_univ_iff : Cube P univ p J ↔
    ∀ q : I → Bool, (∀ i, i ∉ J → q i = p i) → q ∈ P := by
  constructor
  · intro h q hq
    obtain ⟨r, hr, he⟩ := h q (fun i hi => hq i (mem_sdiff.mp hi).2)
    exact (funext fun i => he i (mem_univ i)) ▸ hr
  · intro h q hq
    exact ⟨q, h q (fun i hi => hq i (mem_sdiff.mpr ⟨mem_univ _, hi⟩)), fun _ _ => rfl⟩

/-- The extension assumption can be checked directly at the original signs. -/
theorem twoExtensions_iff {n : ℕ} : TwoExtensions n P Z ↔
    ∀ S, ∀ p ∈ Z, ∀ J ⊆ S, #J = n - 1 → #(extensions P S p J) ≤ 2 := by
  constructor
  · intro h S p hp J hJ hn
    simpa only [extensions_restrict] using h S (restrict S p) (mem_image_of_mem _ hp) J hJ hn
  · intro h S p hp J hJ hn
    obtain ⟨r, hr, rfl⟩ := mem_proj.mp hp
    rw [extensions_restrict]
    exact h S r hr J hJ hn

theorem restrict_of_mem_proj (hp : p ∈ proj Z S) : restrict S p = p := by
  obtain ⟨r, -, rfl⟩ := mem_proj.mp hp
  exact restrict_restrict Subset.rfl _

/-- Equivalent trace cardinality using functions on the subtype `S`. -/
theorem card_proj_eq_image (Z : Finset (I → Bool)) (S : Finset I) :
    #(proj Z S) = #(Z.image fun p (i : S) => p i) := by
  let f (p : I → Bool) (i : S) := p i
  have h : Set.InjOn f ↑(proj Z S) := by
    intro p hp q hq he
    rw [← restrict_of_mem_proj hp, ← restrict_of_mem_proj hq]
    exact restrict_eq_iff.mpr fun i hi => congrFun he ⟨i, hi⟩
  have e : f ∘ restrict S = f := by funext p i; exact restrict_apply_of_mem i.2
  rw [← card_image_of_injOn h, proj, image_image, e]

theorem restrict_mem_proj (hp : p ∈ proj Z S) (h : T ⊆ S) : restrict T p ∈ proj Z T := by
  obtain ⟨r, hr, rfl⟩ := mem_proj.mp hp
  exact mem_proj.mpr ⟨r, hr, (restrict_restrict h r).symm⟩

theorem eq_of_erase (hp : p ∈ proj Z S) (hq : q ∈ proj Z S)
    (he : restrict (S.erase i) p = restrict (S.erase i) q) (hi : p i = q i) : p = q := by
  rw [← restrict_of_mem_proj hp, ← restrict_of_mem_proj hq]
  refine restrict_eq_iff.mpr fun j hj => ?_
  by_cases e : j = i
  · exact e ▸ hi
  · exact restrict_eq_iff.mp he j (mem_erase.mpr ⟨e, hj⟩)

theorem cube_empty (hp : p ∈ proj Z S) : Cube Z S p ∅ := by
  obtain ⟨r, hr, rfl⟩ := mem_proj.mp hp
  intro q hq
  refine ⟨r, hr, fun i hi => ?_⟩
  simpa [hi] using (hq i (by simp [hi])).symm

/-- The evident cardinality bound, independent of any growth assumption. -/
theorem card_proj_le (Z : Finset (I → Bool)) (S : Finset I) : #(proj Z S) ≤ 2 ^ #S := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun p => S.filter (fun i => p i = true))
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) ?_
  intro p hp q hq he
  rw [← restrict_of_mem_proj hp, ← restrict_of_mem_proj hq]
  apply restrict_eq_iff.mpr
  intro i hi
  have h := Finset.ext_iff.mp he i
  simpa [hi] using h

/-- Count the elements of `s` by their images in `t`, charging any collisions to
an injective second map. It suffices to verify membership in `u` in case of collision. -/
theorem card_le_of_collisions {α β γ : Type*} {s : Finset α} {t : Finset β} {u : Finset γ}
    (f : α → β) (g : α → γ) (hf : ∀ x ∈ s, f x ∈ t)
    (hg : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x ≠ y → g x ∈ u) (hinj : Set.InjOn g ↑s) :
    #s ≤ #t + #u := by
  classical
  rw [← card_filter_add_card_filter_not (s := s) (fun x => g x ∈ u), add_comm]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn f (fun x hx => hf x (mem_filter.mp hx).1) ?_
    intro x hx y hy h
    obtain ⟨hxs, hx'⟩ := mem_filter.mp hx
    exact by_contra fun hne => hx' (hg x hxs y (mem_filter.mp hy).1 h hne)
  · exact card_le_card_of_injOn g (fun _ hx => (mem_filter.mp hx).2)
      (fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1)

end Erdos1083.Zone
