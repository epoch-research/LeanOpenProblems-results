import Submission.HonestLF

/-! # Finite palette classification at a cyclic honest contact. -/
noncomputable section
open Set SimpleGraph
namespace HN.HonestLF

abbrev Trace (F : Fin 5 → Set ℂ) (x : ℂ) (i : Fin 5) : Set Circle :=
  {u | x + (u:ℂ) ∈ F i}

def Exclusion (F : Fin 5 → Set ℂ) (x : ℂ) : Prop :=
  ∀ ⦃i j⦄, (graph F x).Adj i j → ∀ u : Circle, ¬ ({k | u ∈ Trace F x k} ⊆ ({i,j} : Set (Fin 5)))

def SimpleShell (F : Fin 5 → Set ℂ) (x : ℂ) : Prop :=
  Dense {u : Circle | ¬ ∃ a b e : Fin 5, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
    u ∈ Trace F x a ∧ u ∈ Trace F x b ∧ u ∈ Trace F x e}

lemma closedTrace {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) (x : ℂ) (i : Fin 5) :
    IsClosed (Trace F x i) := (hF i).preimage (continuous_const.add continuous_subtype_val)

private lemma triangle_enum (f : Fin 3 → Fin 5) (hf : Function.Injective f) :
    ∃ a b : Fin 5, a ≠ b ∧ ∀ j, j=f 0 ∨ j=f 1 ∨ j=f 2 ∨ j=a ∨ j=b := by
  classical
  let s := Finset.univ.image f
  have hcard : (Finset.univ \ s).card = 2 := by
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _), s, Finset.card_image_of_injective _ hf, Finset.card_fin]
  obtain ⟨a,b,hab,h⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a,b,hab,fun j => ?_⟩
  by_cases hj : j ∈ s
  · obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hj
    fin_cases k <;> simp
  · have : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
    exact Or.inr (Or.inr (Or.inr (by simpa [h] using this)))

/-- An honest triangle forces its two complementary colors to cover the unit circle. -/
theorem triangle_binary {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) {x : ℂ}
    (ex : Exclusion F x) (hs : SimpleShell F x) (c : (cycleGraph 3).Copy (graph F x)) :
    ∃ a b : Fin 5, a ≠ b ∧ Binary F x a b := by
  classical
  obtain ⟨a,b,hab,hall⟩ := triangle_enum c c.injective
  have cover : {u : Circle | ¬ ∃ i j k : Fin 5, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      u ∈ Trace F x i ∧ u ∈ Trace F x j ∧ u ∈ Trace F x k} ⊆ Trace F x a ∪ Trace F x b := by
    intro u hu
    by_contra h
    have n0 : ¬u ∈ Trace F x a := fun ha => h (Or.inl ha)
    have n1 : ¬u ∈ Trace F x b := fun hb => h (Or.inr hb)
    have only_three (j : Fin 5) (hj : u ∈ Trace F x j) : j = c 0 ∨ j = c 1 ∨ j = c 2 := by
      rcases hall j with h|h|h|rfl|rfl <;> tauto
    have edge (i j : Fin 3) (hij : (cycleGraph 3).Adj i j) :
        ∃ k, u ∈ Trace F x k ∧ k ≠ c i ∧ k ≠ c j := by
      have hh := ex (c.toHom.map_rel' hij) u
      simpa [Set.subset_def, not_or] using hh
    have mk (i j k : Fin 3) (hij : (cycleGraph 3).Adj i j)
        (hcover : ∀ z, z=c 0 ∨ z=c 1 ∨ z=c 2 → z=c i ∨ z=c j ∨ z=c k) :
        u ∈ Trace F x (c k) := by
      obtain ⟨l,hl,ni,nj⟩ := edge i j hij
      rcases hcover l (only_three l hl) with h|h|rfl
      · exact (ni h).elim
      · exact (nj h).elim
      · exact hl
    exact hu ⟨c 0,c 1,c 2,c.injective.ne (by decide),c.injective.ne (by decide),
      c.injective.ne (by decide),mk 1 2 0 (by decide) (by tauto),
      mk 2 0 1 (by decide) (by tauto),mk 0 1 2 (by decide) (by tauto)⟩
  exact ⟨a,b,hab,fun u => closure_minimal cover ((closedTrace hF _ _).union (closedTrace hF _ _)) (hs u)⟩

/-- Quadrilateral hue positions enumerate every hue except the one absent at the root. -/
lemma quad_enum {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) {x : ℂ}
    (c : (cycleGraph 4).Copy (graph F x)) {e : Fin 5} (he : x ∉ F e) :
    (∀ i, c i ≠ e) ∧ (∀ j, j = c 0 ∨ j = c 1 ∨ j = c 2 ∨ j = c 3 ∨ j = e) := by
  classical
  have ne (i : Fin 4) : c i ≠ e := by
    have ha : (cycleGraph 4).Adj i (i+1) := by fin_cases i <;> decide
    intro h
    exact he (h ▸ adj_mem hF (c.toHom.map_rel' ha))
  let s := Finset.univ.image (c : Fin 4 → Fin 5)
  have hcard : (Finset.univ \ s).card = 1 := by
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _), s,
      Finset.card_image_of_injective (f := (c : Fin 4 → Fin 5)) _ c.injective, Finset.card_fin]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hcard
  have hmiss : e ∉ s := by simpa [s] using fun (i : Fin 4) => ne i
  have heq : e = d := Finset.mem_singleton.mp (hd ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hmiss⟩)
  refine ⟨ne,fun j => ?_⟩
  by_cases hj : j ∈ s
  · obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hj
    fin_cases k <;> simp
  · have : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [hd,heq] using this))))

/-- Closed arc types: the spare hue, and the two opposite root hue pairs. -/
def phaseType (F : Fin 5 → Set ℂ) (x : ℂ) (c : Fin 4 → Fin 5) (e : Fin 5) : Fin 3 → Set Circle :=
  ![Trace F x e, Trace F x (c 0) ∩ Trace F x (c 2), Trace F x (c 1) ∩ Trace F x (c 3)]

/-- No triple-dust hypothesis is needed in the four-cycle case: any palette not contained
in an adjacent pair, and not containing the fifth hue, contains a full diagonal pair. -/
theorem quad_type_cover {F : Fin 5 → Set ℂ} (hF : ∀ i, IsClosed (F i)) {x : ℂ}
    (c : (cycleGraph 4).Copy (graph F x)) {e : Fin 5} (he : x ∉ F e) (ex : Exclusion F x) :
    (∀ j, IsClosed (phaseType F x c e j)) ∧ (⋃ j, phaseType F x c e j) = univ := by
  classical
  obtain ⟨-,hall⟩ := quad_enum hF c he
  constructor
  · intro j; fin_cases j
    · exact closedTrace hF _ _
    all_goals exact (closedTrace hF _ _).inter (closedTrace hF _ _)
  · apply eq_univ_of_forall; intro u
    apply mem_iUnion.mpr
    by_cases h0 : u ∈ Trace F x e
    · exact ⟨0,h0⟩
    by_cases h1 : u ∈ Trace F x (c 0) ∧ u ∈ Trace F x (c 2)
    · exact ⟨1,h1⟩
    by_cases h2 : u ∈ Trace F x (c 1) ∧ u ∈ Trace F x (c 3)
    · exact ⟨2,h2⟩
    have edge (i j : Fin 4) (hij : (cycleGraph 4).Adj i j) :
        ∃ t, u ∈ Trace F x t ∧ t ≠ c i ∧ t ≠ c j := by
      have hh := ex (c.toHom.map_rel' hij) u
      simpa [Set.subset_def, not_or] using hh
    have forbid (i j k l : Fin 4) (hij : (cycleGraph 4).Adj i j)
        (hcover : ∀ t, t=c 0 ∨ t=c 1 ∨ t=c 2 ∨ t=c 3 ∨ t=e → t=c i ∨ t=c j ∨ t=c k ∨ t=c l ∨ t=e) :
        u ∈ Trace F x (c k) ∨ u ∈ Trace F x (c l) := by
      obtain ⟨t,ht,hi,hj⟩ := edge i j hij
      rcases hcover t (hall t) with h|h|rfl|rfl|rfl <;> tauto
    have h01 := forbid 0 1 2 3 (by decide) (by tauto)
    have h12 := forbid 1 2 3 0 (by decide) (by tauto)
    have h23 := forbid 2 3 0 1 (by decide) (by tauto)
    have h30 := forbid 3 0 1 2 (by decide) (by tauto)
    tauto

end HN.HonestLF
