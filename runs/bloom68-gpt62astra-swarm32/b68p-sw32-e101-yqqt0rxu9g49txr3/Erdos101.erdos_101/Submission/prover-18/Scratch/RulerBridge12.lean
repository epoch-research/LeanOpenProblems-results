import Submission.Scratch.RulerFlex12
import Submission.RulerTree17

/-!
# From labelled two-clock closure to straightedge certificates

The row sets are *exactly* the ranges of the four marked slots. Geometry is assumed
only as incidence with the supplied event coordinates. There is no distinct-label,
global slope injectivity, finiteness, or nondegeneracy assumption on the roster.
-/

namespace Erdos101.RulerBridge

open RulerSeed

variable {I J : Type*}

abbrev rowLabels (edge : J → Fin 4 → I) (e : J) : Set I := Set.range (edge e)

abbrev coords (m b : I → ℝ) (i : I) : Ruler.Plane := (m i, b i)

/-- The witnesses `t,y` give actual concurrence at the *same* times used in `fourParents`. -/
def Marked (edge : J → Fin 4 → I) (m b : I → ℝ) (t y : J → ℝ) : Prop :=
  ∀ e k, m (edge e k) * t e + b (edge e k) = y e

variable {edge : J → Fin 4 → I} {m b : I → ℝ} {t y : J → ℝ}

theorem marked_iff_mem : Marked edge m b t y ↔
    ∀ e i, i ∈ rowLabels edge e → m i * t e + b i = y e :=
  ⟨fun h e _ ⟨k,hk⟩ => hk ▸ h e k, fun h e k => h e _ ⟨k,rfl⟩⟩

theorem Marked.conc (h : Marked edge m b t y) (e : J) : Ruler.conc edge (coords m b) e :=
  ⟨t e,y e,h e⟩

/-- Actual labelled event positions being distinct suffices for the pair-uniqueness
hypothesis of `ruler_seed_of_clocks`. No injectivity of the line coefficients is used. -/
theorem Marked.linear_of_injective_pos (h : Marked edge m b t y)
    (hinj : Function.Injective (fun e => (t e,y e))) : linear (rowLabels edge) m := by
  intro i a e f hne hie hae hif haf
  have hx (j : J) (hi : i ∈ rowLabels edge j) (ha : a ∈ rowLabels edge j) :
      Ruler.crossPoint (coords m b i) (coords m b a) = (t j,y j) :=
    Ruler.crossPoint_eq hne (marked_iff_mem.mp h j i hi) (marked_iff_mem.mp h j a ha)
  exact hinj ((hx e hie hae).symm.trans (hx f hif haf))

/-- Recover all three slot witnesses, in the indicated parent order. -/
theorem exists_site_of_row {M : Type*} {slope : I → M} {i a c : I} {e : J}
    (hr : Row (rowLabels edge) slope i a c e) :
    ∃ u : Ruler.Site edge i, u.event = e ∧ u.L = a ∧ u.R = c := by
  obtain ⟨hit, hh⟩ := hr.root
  obtain ⟨fst, ha⟩ := hr.left
  obtain ⟨snd, hc⟩ := hr.right
  exact ⟨⟨e,fst,snd,hit,hh⟩,rfl,ha,hc⟩

/-- Promote the two physically separated clocks, not just different event IDs,
into all three regularity inequalities of a genuine `Ruler.Rule`. -/
theorem exists_rule_of_fourParents (h : Marked edge m b t y) {i a a' c c' : I}
    (hr : fourParents (rowLabels edge) m t i a a' c c') :
    ∃ r : Ruler.Rule edge (coords m b) i,
      r.left.L = a ∧ r.left.R = a' ∧ r.right.L = c ∧ r.right.R = c' := by
  obtain ⟨e,f,ht,hl,hr⟩ := hr
  obtain ⟨u,_,ha,ha'⟩ := exists_site_of_row hl
  obtain ⟨v,_,hc,hc'⟩ := exists_site_of_row hr
  have meet {e : J} {i a a' : I} (w : Row (rowLabels edge) m i a a' e) :
      Ruler.crossPoint (coords m b a) (coords m b a') = (t e,y e) :=
    Ruler.crossPoint_eq w.lr (marked_iff_mem.mp h _ _ w.left) (marked_iff_mem.mp h _ _ w.right)
  refine ⟨⟨u,v,h.conc _,h.conc _,?_⟩,ha,ha',hc,hc'⟩
  rw [ha,ha',hc,hc']
  exact ⟨hl.lr,hr.lr,by rw [meet hl,meet hr]; exact ht⟩

/-- Adapter to f-321. The motive of `Reached.induction_on` is a proposition;
no elimination from `Prop` into the data type `Built` is used. -/
theorem nonempty_built_of_reached {S : Finset I} {i : I} (h : Marked edge m b t y)
    (hi : Reached S (fourParents (rowLabels edge) m t) i) :
    Nonempty (Ruler.Built edge (Subtype.val : S → I) (fun j => (m j,b j)) i) := by
  refine hi.induction_on (P := fun j => Nonempty
    (Ruler.Built edge (Subtype.val : S → I) (coords m b) j))
    (fun j hj => ⟨Ruler.Built.leaf (s := (Subtype.val : S → I)) (⟨j,hj⟩ : S)⟩) ?_
  intro j a a' c c' hr ⟨ta⟩ ⟨ta'⟩ ⟨tc⟩ ⟨tc'⟩
  obtain ⟨r,ha,ha',hc,hc'⟩ := exists_rule_of_fourParents h hr
  exact ⟨.step r (ha ▸ ta) (ha' ▸ ta') (hc ▸ tc) (hc' ▸ tc')⟩

/-- Choose a whole tree family for f-17; use literal leaves on the seed. -/
noncomputable def tree {S : Finset I} (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i) (i : I) :
    Ruler.Built edge (Subtype.val : S → I) (coords m b) i := by
  classical
  exact if hi : i ∈ S then Ruler.Built.leaf (s := (Subtype.val : S → I)) (⟨i,hi⟩ : S)
    else Classical.choice (nonempty_built_of_reached h (cover i))

@[simp] theorem tree_seed {S : Finset I} (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i) (s : S) :
    tree h cover s.val = .leaf s := by classical simp [tree,s.property]

@[simp] theorem eval_tree_seed {S : Finset I} (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i) (s : S) (w : Ruler.SeedCoord S) :
    (tree h cover s.val).Eval w = w s := by rw [tree_seed]; rfl

section Field

/-- Closure under a meet/join is valid for the *total* chart formulas. -/
def InField (K : Subfield ℝ) (v : Ruler.Plane) : Prop := v.1 ∈ K ∧ v.2 ∈ K

theorem crossPoint_mem {K : Subfield ℝ} {a c : Ruler.Plane} (ha : InField K a) (hc : InField K c) :
    InField K (Ruler.crossPoint a c) := by
  have hx := K.div_mem (K.sub_mem hc.2 ha.2) (K.sub_mem ha.1 hc.1)
  exact ⟨hx,K.add_mem (K.mul_mem ha.1 hx) ha.2⟩

theorem lineThrough_mem {K : Subfield ℝ} {a c : Ruler.Plane} (ha : InField K a) (hc : InField K c) :
    InField K (Ruler.lineThrough a c) := by
  have hm := K.div_mem (K.sub_mem ha.2 hc.2) (K.sub_mem ha.1 hc.1)
  exact ⟨hm,K.sub_mem ha.2 (K.mul_mem hm ha.1)⟩

/-- Field-valued seed data give field-valued outputs for the actual f-321 evaluator. -/
theorem eval_mem {K : Subfield ℝ} {A : Type*} {s : A → I} {p : I → Ruler.Plane} {i : I}
    (u : Ruler.Built edge s p i) {w : Ruler.SeedCoord A} (hw : ∀ a, InField K (w a)) :
    InField K (u.Eval w) := by
  induction u with
  | leaf a => exact hw a
  | step r a b c d ha hb hc hd => exact lineThrough_mem (crossPoint_mem ha hb) (crossPoint_mem hc hd)

/-- The actual finite set of generators: two scalar coordinates per seed label, before deduplication. -/
noncomputable def seedGens (S : Finset I) (m b : I → ℝ) : Finset ℝ := S.image m ∪ S.image b

theorem seedGens_card_le (S : Finset I) (m b : I → ℝ) : (seedGens S m b).card ≤ 2 * S.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

/-- The coefficient field of the seed, as an intermediate field of `ℝ/ℚ`. -/
noncomputable def seedField (S : Finset I) (m b : I → ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (seedGens S m b : Set ℝ)

theorem seedField_fg (S : Finset I) (m b : I → ℝ) : (seedField S m b).FG := ⟨seedGens S m b,rfl⟩

theorem seedField_essFiniteType (S : Finset I) (m b : I → ℝ) : Algebra.EssFiniteType ℚ (seedField S m b) :=
  IntermediateField.essFiniteType_iff.mpr (seedField_fg S m b)

/-- Also the absolute Mathlib typeclass `Field.FG`, not merely containment in `ℝ`. -/
theorem fieldFG_of_rat_essFiniteType {K : Type*} [Field K] [CharZero K] (h : Algebra.EssFiniteType ℚ K) :
    Field.FG K := by
  obtain ⟨s,hs⟩ := IntermediateField.fg_top_iff.mpr h
  have H := congrArg IntermediateField.toSubfield hs
  have hr : Subfield.closure (Set.range (algebraMap ℚ K)) ≤ Subfield.closure (s : Set K) :=
    Subfield.closure_le.mpr fun _ ⟨q,hq⟩ => hq ▸ SubfieldClass.ratCast_mem _ q
  rw [IntermediateField.adjoin_toSubfield,Subfield.closure_union,sup_eq_right.mpr hr] at H
  exact ⟨s,H⟩

theorem seedField_fieldFG (S : Finset I) (m b : I → ℝ) : Field.FG (seedField S m b) :=
  fieldFG_of_rat_essFiniteType (seedField_essFiniteType S m b)

/-- Propagate to every reached label; in particular *both* coordinates lie in the same field. -/
theorem mem_seedField {S : Finset I} {i : I} (h : Marked edge m b t y)
    (hi : Reached S (fourParents (rowLabels edge) m t) i) :
    m i ∈ seedField S m b ∧ b i ∈ seedField S m b := by
  obtain ⟨u⟩ := nonempty_built_of_reached h hi
  have hmem (s : S) : InField (seedField S m b).toSubfield (coords m b s) := by
    exact ⟨IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ s.property)),
      IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ s.property))⟩
  have hu := eval_mem u (w := (coords m b) ∘ Subtype.val) hmem
  rwa [u.Eval_nominal] at hu

/-- Equality with the field of the *entire* roster, not an unspecified larger FG field. -/
theorem coordField_eq_seedField {S : Finset I} (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i) :
    IntermediateField.adjoin ℚ (Set.range m ∪ Set.range b) = seedField S m b := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact (mem_seedField h (cover i)).1
    · exact (mem_seedField h (cover i)).2
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    apply IntermediateField.subset_adjoin
    obtain hl | hr := Finset.mem_union.mp hx
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
      exact Or.inl ⟨i,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact Or.inr ⟨i,rfl⟩

/-- An unambiguous marked event has field-valued coordinates too. Without a pair of
distinct slopes, concurrence alone need not pin the time. -/
theorem event_mem_seedField {S : Finset I} (h : Marked edge m b t y) {e : J} {k l : Fin 4}
    (hk : Reached S (fourParents (rowLabels edge) m t) (edge e k))
    (hl : Reached S (fourParents (rowLabels edge) m t) (edge e l))
    (hne : m (edge e k) ≠ m (edge e l)) : t e ∈ seedField S m b ∧ y e ∈ seedField S m b := by
  have hm := Ruler.crossPoint_eq (l := coords m b (edge e k)) (k := coords m b (edge e l))
    (q := (t e,y e)) hne (h e k) (h e l)
  change InField (seedField S m b).toSubfield (t e,y e)
  rw [← hm]
  exact crossPoint_mem (K := (seedField S m b).toSubfield)
    (a := coords m b (edge e k)) (c := coords m b (edge e l)) (mem_seedField h hk) (mem_seedField h hl)

end Field

/-- Switch between a set-of-labels and the original four-coordinate version of support. -/
theorem supported_iff_slots {K : Type*} [Field K] {m z : I → K} :
    Supported (rowLabels edge) m z ↔ ∀ e, ∃ A B : K, ∀ k, z (edge e k) = A + B * m (edge e k) := by
  constructor
  · intro h e
    obtain ⟨A,B,hw⟩ := h e
    exact ⟨A,B,fun k => hw _ ⟨k,rfl⟩⟩
  · intro h e
    obtain ⟨A,B,hw⟩ := h e
    exact ⟨A,B,fun _ ⟨k,hk⟩ => hk ▸ hw k⟩

/-- The intercept is one of the actual flexes: `b = y - t*m` on a marked row. -/
theorem Marked.intercept_supported (h : Marked edge m b t y) : Supported (rowLabels edge) m b := by
  refine supported_iff_slots.mpr fun e => ⟨y e,-t e,fun k => ?_⟩
  linear_combination h e k

/-- Restrict the slope scalars to the *actual* seed field without changing any reachability proof. -/
theorem reached_fieldSlope {S : Finset I} (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i) (i : I) :
    Reached S (fourParents (rowLabels edge) (fun j => (⟨m j,(mem_seedField h (cover j)).1⟩ : seedField S m b)) t) i :=
  reached_change_slope (fun _ _ hne he => hne (congrArg Subtype.val he)) (cover i)

/-- A finite family of (possibly unbounded, real-valued) flexes has its entire coefficient
matrix in ONE FG intermediate field containing the whole physical roster. We only adjoin
its values at the finite seed; we do not adjoin values at infinitely many target labels. -/
theorem exists_fg_for_supported_rows {S : Finset I} (h : Marked edge m b t y)
    (cover : ∀ i, Reached S (fourParents (rowLabels edge) m t) i) {R : Type*} [Finite R]
    (g : R → I → ℝ) (hg : ∀ r, Supported (rowLabels edge) m (g r)) :
    ∃ F : IntermediateField ℚ ℝ, F.FG ∧ (∀ i, m i ∈ F ∧ b i ∈ F) ∧ ∀ r i, g r i ∈ F := by
  classical
  let := Fintype.ofFinite R
  let f (p : R × ↥S) := g p.1 p.2
  let G := seedGens S m b ∪ Finset.univ.image f
  let F := IntermediateField.adjoin ℚ (G : Set ℝ)
  have hle : seedField S m b ≤ F := IntermediateField.adjoin_le_iff.mpr (fun _ hx =>
    IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left _ hx))
  have hmb (i : I) := mem_seedField h (cover i)
  refine ⟨F,⟨G,rfl⟩,fun i => ⟨hle (hmb i).1,hle (hmb i).2⟩,fun r i => ?_⟩
  apply supported_mem_of_reached F.toSubfield (hg r) (fun j => hle (hmb j).1) _ (cover i)
  intro j hj
  exact IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem f (Finset.mem_univ (r, (⟨j,hj⟩ : S)))))

/-- End-to-end deterministic consumer of `ruler_seed_of_clocks`. The same slab index
simultaneously works for the true tree, the field, and the unrestricted scalar flex space. -/
theorem exists_package_of_clocks (h : Marked edge m b t y) (hlin : linear (rowLabels edge) m)
    (S B : ℕ → Finset I) {q c : ℝ} (hq : 1 < q) (hc : 0 < c)
    (hbad : Asymptotics.IsLittleO Filter.atTop (fun j => ((B j).card : ℝ)) (fun j => q^j))
    (hnew : ∀ j, ∀ i ∈ S (j+1), i ∉ S j → i ∉ B j → TwoClocks (rowLabels edge) m t (S j) ⌊c*q^j⌋₊ i)
    (heach : ∀ i, ∃ᶠ j in Filter.atTop, TwoClocks (rowLabels edge) m t (S j) ⌊c*q^j⌋₊ i) :
    ∃ n, (∀ i, Reached (S n) (fourParents (rowLabels edge) m t) i) ∧
      (∀ i, Nonempty (Ruler.Built edge (Subtype.val : S n → I) (coords m b) i)) ∧
      (seedField (S n) m b).FG ∧ (∀ i, m i ∈ seedField (S n) m b ∧ b i ∈ seedField (S n) m b) ∧
      FiniteDimensional ℝ (flexSpace (rowLabels edge) m) ∧
      Module.finrank ℝ (flexSpace (rowLabels edge) m) ≤ (S n).card := by
  obtain ⟨n,cover,_⟩ := ruler_seed_of_clocks (rowLabels edge) m t hlin S B hq hc hbad hnew heach
  exact ⟨n,cover,fun i => nonempty_built_of_reached h (cover i),seedField_fg _ _ _,
    fun i => mem_seedField h (cover i),finiteDimensional_of_supported cover le_rfl,
    finrank_le_card_of_supported cover le_rfl⟩

end Erdos101.RulerBridge
