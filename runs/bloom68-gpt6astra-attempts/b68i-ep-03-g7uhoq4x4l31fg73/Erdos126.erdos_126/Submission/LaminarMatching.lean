import FormalConjecturesUtil

/-!
# Signed matchings for finite laminar families

We build a matching from smaller sets to larger sets. All existing pairs are
preserved when a new set is processed. In each processed set, one of the two
sign classes is entirely matched internally.
-/

namespace LaminarMatching

variable {V : Type*} [DecidableEq V]

/-- A finite family is laminar if two members are nested or disjoint. -/
def IsLaminar (F : Finset (Finset V)) : Prop :=
  ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C

/-- The vertices that belong to nontrivial pairs entirely inside `B`. -/
def internal (p : V → V) (B : Finset V) : Finset V :=
  B.filter (fun x => p x ∈ B ∧ p x ≠ x)

/-- At least one sign class in `B` is entirely matched internally. -/
def Saturates (s : V → Bool) (p : V → V) (B : Finset V) : Prop :=
  (∀ x ∈ B, s x = true → p x ∈ B ∧ p x ≠ x) ∨
  (∀ x ∈ B, s x = false → p x ∈ B ∧ p x ≠ x)

/-- Add a pair of previously fixed vertices. -/
private def addPair (p : V → V) (x y z : V) : V :=
  if z = x then y else if z = y then x else p z

private theorem addPair_involutive {p : V → V} (hp : Function.Involutive p)
    {x y : V} (hxy : x ≠ y) (hx : p x = x) (hy : p y = y) :
    Function.Involutive (addPair p x y) := by
  intro z
  by_cases hzx : z = x
  · subst z
    simp [addPair, hxy.symm]
  by_cases hzy : z = y
  · subst z
    simp [addPair, hxy.symm]
  have hpx : p z ≠ x := fun h => hzx (hp.injective (h.trans hx.symm))
  have hpy : p z ≠ y := fun h => hzy (hp.injective (h.trans hy.symm))
  simp [addPair, hzx, hzy, hpx, hpy, hp z]

private theorem addPair_signed {s : V → Bool} {p : V → V}
    (hs : ∀ z, p z ≠ z → s (p z) ≠ s z)
    {x y : V} (hxy : s x ≠ s y) :
    ∀ z, addPair p x y z ≠ z → s (addPair p x y z) ≠ s z := by
  have hne : x ≠ y := fun h => hxy (congrArg s h)
  intro z hz
  by_cases hzx : z = x
  · subst z
    simpa [addPair] using hxy.symm
  by_cases hzy : z = y
  · subst z
    simpa [addPair, hne.symm] using hxy
  simpa [addPair, hzx, hzy] using hs z (by simpa [addPair, hzx, hzy] using hz)

private theorem addPair_preserves {p : V → V} {x y : V}
    (hx : p x = x) (hy : p y = y) :
    ∀ z, p z ≠ z → addPair p x y z = p z := by
  intro z hz
  have hzx : z ≠ x := by rintro rfl; exact hz hx
  have hzy : z ≠ y := by rintro rfl; exact hz hy
  simp [addPair, hzx, hzy]

omit [DecidableEq V] in
private theorem saturates_mono {s : V → Bool} {p q : V → V} {B : Finset V}
    (hpq : ∀ x, p x ≠ x → q x = p x) (hB : Saturates s p B) :
    Saturates s q B := by
  rcases hB with hB | hB
  · left
    intro x hx hs
    obtain ⟨hmem, hne⟩ := hB x hx hs
    simpa [hpq x hne] using And.intro hmem hne
  · right
    intro x hx hs
    obtain ⟨hmem, hne⟩ := hB x hx hs
    simpa [hpq x hne] using And.intro hmem hne

/-- Complete a signed involution inside an invariant finite set, without
changing any existing nontrivial pair or any vertex outside the set. -/
private theorem extend_inside [Fintype V] (s : V → Bool) (p : V → V)
    (hp : Function.Involutive p) (hs : ∀ x, p x ≠ x → s (p x) ≠ s x)
    (B : Finset V) (hB : ∀ x ∈ B, p x ∈ B) :
    ∃ q : V → V,
      Function.Involutive q ∧
      (∀ x, q x ≠ x → s (q x) ≠ s x) ∧
      (∀ x, p x ≠ x → q x = p x) ∧
      (∀ x, x ∉ B → q x = p x) ∧
      (∀ x ∈ B, q x ∈ B) ∧ Saturates s q B := by
  classical
  let good : (V → V) → Prop := fun q =>
    Function.Involutive q ∧
    (∀ x, q x ≠ x → s (q x) ≠ s x) ∧
    (∀ x, p x ≠ x → q x = p x) ∧
    (∀ x, x ∉ B → q x = p x) ∧
    (∀ x ∈ B, q x ∈ B)
  let candidates : Finset (V → V) := Finset.univ.filter good
  have hp_good : good p := ⟨hp, hs, fun _ _ => rfl, fun _ _ => rfl, hB⟩
  have hnonempty : candidates.Nonempty := ⟨p, by simp [candidates, hp_good]⟩
  obtain ⟨q, hqmem, hmax⟩ := candidates.exists_max_image
    (fun q => (B.filter (fun x => q x ≠ x)).card) hnonempty
  have hq : good q := (Finset.mem_filter.mp hqmem).2
  obtain ⟨hqinv, hqsign, hqp, hqout, hqB⟩ := hq
  refine ⟨q, hqinv, hqsign, hqp, hqout, hqB, ?_⟩
  by_contra hsat
  have hx : ∃ x ∈ B, s x = true ∧ q x = x := by
    by_contra! hx
    apply hsat
    left
    intro x hxB hxs
    exact ⟨hqB x hxB, hx x hxB hxs⟩
  have hy : ∃ y ∈ B, s y = false ∧ q y = y := by
    by_contra! hy
    apply hsat
    right
    intro y hyB hys
    exact ⟨hqB y hyB, hy y hyB hys⟩
  obtain ⟨x, hxB, hxs, hqx⟩ := hx
  obtain ⟨y, hyB, hys, hqy⟩ := hy
  have hsxy : s x ≠ s y := by simp [hxs, hys]
  have hxy : x ≠ y := fun h => hsxy (congrArg s h)
  let r : V → V := addPair q x y
  have hrq : ∀ z, q z ≠ z → r z = q z := addPair_preserves hqx hqy
  have hr_good : good r := by
    refine ⟨addPair_involutive hqinv hxy hqx hqy,
      addPair_signed hqsign hsxy, ?_, ?_, ?_⟩
    · intro z hz
      rw [hrq z (by simpa [hqp z hz] using hz), hqp z hz]
    · intro z hzB
      have hzx : z ≠ x := by rintro rfl; exact hzB hxB
      have hzy : z ≠ y := by rintro rfl; exact hzB hyB
      simp [r, addPair, hzx, hzy, hqout z hzB]
    · intro z hzB
      by_cases hzx : z = x
      · simpa [r, addPair, hzx] using hyB
      by_cases hzy : z = y
      · simpa [r, addPair, hzy, hxy.symm] using hxB
      simpa [r, addPair, hzx, hzy] using hqB z hzB
  have hsub : B.filter (fun z => q z ≠ z) ⊆ B.filter (fun z => r z ≠ z) := by
    intro z hz
    obtain ⟨hzB, hz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzB, by simpa [hrq z hz] using hz⟩
  have hstrict : B.filter (fun z => q z ≠ z) ⊂ B.filter (fun z => r z ≠ z) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    have hxmem : x ∈ B.filter (fun z => r z ≠ z) := by
      simp [r, addPair, hxB, hxy.symm]
    rw [← heq] at hxmem
    simp [hqx] at hxmem
  have hrmem : r ∈ candidates := by simp [candidates, hr_good]
  exact (Nat.not_lt_of_ge (hmax r hrmem)) (Finset.card_lt_card hstrict)

/-- The inductive construction: pairs are supported in members of the family,
and every member has a sign class entirely matched internally. -/
private theorem exists_saturated [Fintype V] (F : Finset (Finset V)) (s : V → Bool)
    (hF : IsLaminar F) :
    ∃ p : V → V,
      Function.Involutive p ∧
      (∀ x, p x ≠ x → s (p x) ≠ s x) ∧
      (∀ x, p x ≠ x → ∃ B ∈ F, x ∈ B ∧ p x ∈ B) ∧
      (∀ B ∈ F, Saturates s p B) := by
  classical
  revert hF
  induction F using Finset.induction_on_max_value (fun B : Finset V => B.card) with
  | empty =>
    intro _
    refine ⟨id, fun _ => rfl, ?_, ?_, ?_⟩ <;> simp
  | insert B F _hBF hmax ih =>
    intro hF
    have hsmall : IsLaminar F := fun C hC D hD =>
      hF C (Finset.mem_insert_of_mem hC) D (Finset.mem_insert_of_mem hD)
    obtain ⟨p, hp, hsign, hsupp, hsat⟩ := ih hsmall
    have hrel (C : Finset V) (hC : C ∈ F) : C ⊆ B ∨ Disjoint C B := by
      rcases hF C (Finset.mem_insert_of_mem hC) B (Finset.mem_insert_self B F) with
        hCB | hBC | hdis
      · exact Or.inl hCB
      · have heq : B = C := Finset.eq_of_subset_of_card_le hBC (hmax C hC)
        subst C
        exact Or.inl (Finset.Subset.refl B)
      · exact Or.inr hdis
    have hclosed : ∀ x ∈ B, p x ∈ B := by
      intro x hxB
      by_cases hx : p x = x
      · simpa [hx] using hxB
      obtain ⟨C, hC, hxC, hpxC⟩ := hsupp x hx
      rcases hrel C hC with hCB | hdis
      · exact hCB hpxC
      · exact (Finset.disjoint_left.mp hdis hxC hxB).elim
    obtain ⟨q, hq, hqsign, hqp, hqout, hqB, hqsat⟩ :=
      extend_inside s p hp hsign B hclosed
    refine ⟨q, hq, hqsign, ?_, ?_⟩
    · intro x hx
      by_cases hxB : x ∈ B
      · exact ⟨B, Finset.mem_insert_self B F, hxB, hqB x hxB⟩
      · have hpx : p x ≠ x := by simpa [hqout x hxB] using hx
        obtain ⟨C, hC, hxC, hpxC⟩ := hsupp x hpx
        exact ⟨C, Finset.mem_insert_of_mem hC, hxC, by simpa [hqout x hxB] using hpxC⟩
    · intro C hC
      rcases Finset.mem_insert.mp hC with rfl | hC
      · exact hqsat
      · exact saturates_mono hqp (hsat C hC)

/-- A signed involution saturating one sign class attains the maximum possible
number of internal matched vertices. -/
theorem internal_card_eq {s : V → Bool} {p : V → V}
    (hp : Function.Involutive p) (hs : ∀ x, p x ≠ x → s (p x) ≠ s x)
    (B : Finset V) (hsat : Saturates s p B) :
    (internal p B).card =
      2 * min (B.filter (fun x => s x = true)).card
        (B.filter (fun x => s x = false)).card := by
  classical
  let I := internal p B
  have hIB : I ⊆ B := Finset.filter_subset _ _
  have hmap {x : V} (hx : x ∈ I) : p x ∈ I := by
    obtain ⟨hxB, hpxB, hpx⟩ := Finset.mem_filter.mp hx
    simpa [I, internal, hp x] using And.intro hpxB (And.intro hxB hpx.symm)
  have hbalance :
      (I.filter (fun x => s x = true)).card =
        (I.filter (fun x => s x = false)).card := by
    apply Finset.card_bij (fun x _ => p x)
    · intro x hx
      obtain ⟨hxI, hxs⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hmap hxI, ?_⟩
      apply Bool.eq_false_of_not_eq_true
      simpa [hxs] using hs x (Finset.mem_filter.mp hxI).2.2
    · intro x _ y _ hxy
      exact hp.injective hxy
    · intro y hy
      obtain ⟨hyI, hys⟩ := Finset.mem_filter.mp hy
      refine ⟨p y, Finset.mem_filter.mpr ⟨hmap hyI, ?_⟩, hp y⟩
      apply Bool.eq_true_of_not_eq_false
      simpa [hys] using hs y (Finset.mem_filter.mp hyI).2.2
  have hsplit :
      (I.filter (fun x => s x = true)).card +
        (I.filter (fun x => s x = false)).card = I.card := by
    simpa using Finset.card_filter_add_card_filter_not (s := I) (fun x => s x = true)
  have ht : (I.filter (fun x => s x = true)).card ≤
      (B.filter (fun x => s x = true)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hIB)
  have hf : (I.filter (fun x => s x = false)).card ≤
      (B.filter (fun x => s x = false)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hIB)
  have hfull (b : Bool) (h : ∀ x ∈ B, s x = b → p x ∈ B ∧ p x ≠ x) :
      (I.filter (fun x => s x = b)).card = (B.filter (fun x => s x = b)).card := by
    congr 1
    apply Finset.Subset.antisymm (Finset.filter_subset_filter _ hIB)
    intro x hx
    obtain ⟨hxB, hxs⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxB, h x hxB hxs⟩, hxs⟩
  change I.card = _
  rcases hsat with hsat | hsat
  · have := hfull true hsat
    omega
  · have := hfull false hsat
    omega

/-- **Finite laminar signed matching.** There is an involutive permutation whose
non-fixed pairs have opposite signs and which, inside every member of the
laminar family, matches all vertices of the less numerous sign. The left-hand
side counts ordered endpoints, so it is twice the number of internal pairs. -/
theorem exists_involutive_perm [Finite V] (F : Finset (Finset V)) (s : V → Bool)
    (hF : ∀ B ∈ F, ∀ C ∈ F, B ⊆ C ∨ C ⊆ B ∨ Disjoint B C) :
    ∃ P : V ≃ V,
      Function.Involutive P ∧
      (∀ i, P i ≠ i → s (P i) ≠ s i) ∧
      (∀ B ∈ F,
        (B.filter (fun i => P i ∈ B ∧ P i ≠ i)).card =
          2 * min (B.filter (fun i => s i = true)).card
            (B.filter (fun i => s i = false)).card) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨p, hp, hs, _hsupp, hsat⟩ := exists_saturated F s hF
  refine ⟨hp.toPerm p, hp.toPerm_involutive, hs, ?_⟩
  intro B hB
  exact internal_card_eq hp hs B (hsat B hB)

end LaminarMatching
