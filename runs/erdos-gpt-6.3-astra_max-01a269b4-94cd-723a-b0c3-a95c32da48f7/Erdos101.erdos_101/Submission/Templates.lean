import Submission.Windows

/-!
# Selecting finite projective catalogs

Use measurable finite-window tests to select finitely many algebraic templates and a
common number field. On broad families, transitions between field charts descend to
projectivities over the field. We also need a second selection statement for all
subfamilies of a larger window admitting coordinates over a prescribed field.
-/

/- Good window tests and finite template selection. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

abbrev FieldR := IntermediateField ℚ ℝ

def Sparse {ι J : Type} [Fintype J] (u : ι → Vec J) (L : Finset ι) (r : ℝ) :=
  ∀ a : Vec J, a ≠ 0 → ((L.filter fun i => a ⬝ᵥ u i = 0).card : ℝ) ≤ r

lemma sparse_iff {d : ℕ} {L : Finset Wire} {r : ℝ} :
    Sparse (pointLift d) L r ↔ ThinOn (pts d L) r := by
  have hh (a : Vec (Ext d)) : (L.filter fun l => a ⬝ᵥ pointLift d l = 0).card =
      (univ.filter fun i => a ⬝ᵥ pts d L i = 0).card := by
    symm
    refine card_bij (fun i _ => i.val) (fun i hi => mem_filter.mpr
      ⟨i.property,(mem_filter.mp hi).2⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro l hl
    exact ⟨⟨l,(mem_filter.mp hl).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hl).2⟩,rfl⟩
  simp only [Sparse,ThinOn,hh]

abbrev dim (d : ℕ) := Fintype.card (Ext d)

/-- Standard tests on small windows and catalog tests on large windows. -/
def Ready (d : ℕ) (c C ε : ℝ) (n : ℕ) (A : Finset ℝ) (L : Finset Wire) :=
  Shape L c C n ∧ Sparse (pointLift d) L (ε*n) ∧ Written (pts d L) ↑A

def Listed (d : ℕ) (K : FieldR) (ε : ℝ) (n : ℕ) (B : Finset ℝ) (L : Finset Wire) :=
  Sparse (pointLift d) L (ε*n) ∧ Catalog d (↑K : Set ℝ) ↑B L

/-- Sets whose complement has small probability. -/
def High {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X) (τ : ℝ) (E : Set X) :=
  MeasurableSet E ∧ (μ : Measure X).real Eᶜ < τ

def HighLemma := ∀ {X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X) {τ : ℝ}, 0 < τ →
  ∀ {E : ℕ → Set X}, (∀ n, MeasurableSet (E n)) →
    (∀ᵐ x ∂(μ : Measure X), ∀ᶠ n in atTop, x ∈ E n) → ∀ᶠ n in atTop, High μ τ (E n)

def CatalogLemma := ∀ {A : Set ℝ}, A.Countable → ∃ B : ℕ → Finset ℝ, (∀ n, ↑(B n) ⊆ A) ∧
  ∀ d L, ∀ᶠ n : ℕ in atTop, Catalog d A ↑(B n) L

def FieldRLemma := ∀ {A : Finset ℝ}, (↑A : Set ℝ) ⊆ algReals →
  ∃ K : FieldR, NumberField K ∧ (↑A : Set ℝ) ⊆ (↑K : Set ℝ)

namespace Scene
variable {g : ℝ}

open scoped Classical in
/-- An aperture based at another site, expressed in the original coordinates. -/
def sight (x : Scene g) (i : Z) (n : ℕ) :=
  (((act g).shift i x).viewAt n).image (Wire.move (-i))

def GoodSet (g : ℝ) (d : ℕ) (c C ε : ℝ) (n : ℕ) (A : Finset ℝ) : Set (Scene g) :=
  {x | x.Fine ∧ Ready d c C ε n A (x.viewAt n)}

def ListSet (g : ℝ) (d : ℕ) (K : FieldR) (ε : ℝ) (n : ℕ) (B : Finset ℝ) : Set (Scene g) :=
  {x | x.Fine ∧ Listed d K ε n B (x.viewAt n)}

def GoodLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → dim d * ε < c → ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
      High μ τ {x | x.Fine ∧ ∀ N ≥ n, Shape (x.viewAt N) c C N} ∧
      ∃ (A : Finset ℝ) (K : FieldR), NumberField K ∧ (↑A : Set ℝ) ⊆ (↑K : Set ℝ) ∧
        High μ τ (GoodSet g d c C ε n A)

def ListLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
    ∀ K : FieldR, NumberField K → ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
      ∃ B : Finset ℝ, (↑B : Set ℝ) ⊆ (↑K : Set ℝ) ∧ High μ τ (ListSet g d K ε n B)

end Scene
end
end Four

/- Real charts over a subfield, and places of a number field. -/
namespace Four
noncomputable section
open Finset

abbrev KV (K : FieldR) (J : Type) := J → K
abbrev Iso (K : FieldR) (J : Type) := KV K J ≃ₗ[K] KV K J
abbrev Op (K : FieldR) (J : Type) := KV K J →ₗ[K] KV K J

variable {ι J : Type} {K : FieldR}

def castVec (v : KV K J) : Vec J := fun j => v j

def Shows (T : Coord J) (u : Vec J) (v : KV K J) := ∃ c : ℝ, c ≠ 0 ∧ castVec v = c • T u

def InChart (K : FieldR) (T : Coord J) (u : Vec J) := ∃ v : KV K J, Shows T u v

def Coded (u : ι → Vec J) (W : Finset ι) (T : Coord J) (v : ι → KV K J) :=
  ∀ i ∈ W, Shows T (u i) (v i)

def Based (A : Finset ℝ) (v : KV K J) := ∀ j, (v j : ℝ) ∈ A

def Code (K : FieldR) (u : ι → Vec J) (W : Finset ι) (A : Finset ℝ) :=
  ∃ (T : Coord J) (v : ι → KV K J), Coded u W T v ∧ ∀ i ∈ W, Based A (v i)

/-- On broad families, transition maps of charts descend to the subfield. -/
def DescentLemma := ∀ {ι J : Type} [Fintype J] {K : FieldR} {u : ι → Vec J} {W : Finset ι}
    {T S : Coord J} {v w : ι → KV K J}, Broad (fun i : ↥W => u i) →
    Coded u W T v → Coded u W S w →
    (∀ z, InChart K T z → InChart K S z) ∧
    ∃ G : Iso K J, ∀ i ∈ W, ∃ r : K, r ≠ 0 ∧ G (v i) = r • w i

abbrev Place (K : FieldR) [NumberField K] := NumberField.InfinitePlace K ⊕ NumberField.FinitePlace K

def modulus [NumberField K] : Place K → AbsoluteValue K ℝ
  | .inl v => v.val
  | .inr v => v.val

def Outside [NumberField K] (F : Finset K) (v : Place K) :=
  IsNonarchimedean (modulus v) ∧ ∀ x ∈ F, x ≠ 0 → modulus v x = 1

def OutsideLemma := ∀ {K : FieldR} [NumberField K], ∀ F : Finset K,
  ∃ S : Finset (Place K), ∀ v, v ∉ S → Outside F v

open scoped Classical in
def HeightLemma := ∀ {K : FieldR} [NumberField K], ∀ (S : Finset (Place K)) (C : ℝ), 1 ≤ C →
    {x : K | ∀ v : Place K, modulus v x ≤ if v ∈ S then C else 1}.Finite
end
end Four

/- Interfaces for window selection. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

def BroadLemma := ∀ {ι J : Type} [Fintype J] {u : ι → Vec J} {L W : Finset ι} {r : ℝ},
  Sparse u L r → W ⊆ L → (Fintype.card J : ℝ) * r < W.card → Broad (fun i : ↥W => u i)

lemma High.mono {X : Type} [MeasurableSpace X] {μ : ProbabilityMeasure X} {τ : ℝ} {E F : Set X}
    (h : High μ τ E) (hf : MeasurableSet F) (hs : E ⊆ F) : High μ τ F :=
  ⟨hf,(measureReal_mono (Set.compl_subset_compl.mpr hs)).trans_lt h.2⟩

lemma High.inter {X : Type} [MeasurableSpace X] {μ : ProbabilityMeasure X} {τ σ : ℝ} {E F : Set X}
    (h : High μ τ E) (k : High μ σ F) : High μ (τ+σ) (E ∩ F) := by
  refine ⟨h.1.inter k.1,?_⟩
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans_lt (add_lt_add h.2 k.2)

lemma High.weaken {X : Type} [MeasurableSpace X] {μ : ProbabilityMeasure X} {τ σ : ℝ} {E : Set X}
    (h : High μ τ E) (hle : τ ≤ σ) : High μ σ E := ⟨h.1,h.2.trans_le hle⟩

namespace Scene
variable {g : ℝ}

def CatalogHigh := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
    ∀ {A : Set ℝ}, A.Countable → ∀ n : ℕ, ∀ τ : ℝ, 0 < τ →
    ∃ B : Finset ℝ, ↑B ⊆ A ∧ High μ τ {x | x.Fine ∧ Catalog d A ↑B (x.viewAt n)}

def Usual := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ → ∀ (n : ℕ) (r : ℝ),
  ∀ᵐ x ∂(μ : Measure (Scene g)), Sparse (pointLift d) (x.viewAt n) r →
    dim d * r < ((x.viewAt n).card : ℝ) → Written (pts d (x.viewAt n)) algReals

lemma recognizedSparse (d : ℕ) (r : ℝ) : Recognized (fun L => Sparse (pointLift d) L r) := by
  simpa only [sparse_iff] using recognizedThin d r

lemma recognizedCatalog (d : ℕ) {A B : Set ℝ} (hA : A.Countable) (hB : B.Countable) :
    Recognized (Catalog d A B) :=
  ((recognizedWritten d hA).imp (recognizedWritten d hB)).subsets

lemma win_measurable (n : ℕ) {P : Finset Wire → Prop} (hp : Recognized P) :
    MeasurableSet {x : Scene g | x.Fine ∧ P (x.viewAt n)} := (winLemma _ hp).1

end Scene
end
end Four

/- High probability tests and finite catalogs for countable alphabets. -/
namespace Four
noncomputable section
open Filter Topology MeasureTheory Finset

/-- The indicators of the exceptional sets converge almost everywhere to zero. -/
theorem highLemma : HighLemma := by
  intro X _ μ τ hτ E hm hE
  have hc := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (μ := (μ : Measure X)) MeasurableSet.empty (fun n => (hm n).compl) <| by
    filter_upwards [hE] with x hx
    filter_upwards [hx] with n hn
    simp [hn]
  rw [measure_empty] at hc
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc
  rw [ENNReal.toReal_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds hτ)] with n hn
  exact ⟨hm n, hn⟩

/-- A finite alphabet eventually suffices simultaneously for all subfamilies
of any fixed window. -/
theorem catalogLemma : CatalogLemma := by
  intro A hA
  let K := hA.finiteExhaustion
  have cover (S : Finset ℝ) (hS : ↑S ⊆ A) : ∀ᶠ n in atTop, (↑S : Set ℝ) ⊆ K n := by
    change ∀ᶠ n in atTop, ∀ x ∈ S, x ∈ K n
    rw [eventually_all_finset]
    intro x hx
    have hxA : x ∈ ⋃ n, K n := by rw [K.iUnion_eq]; exact hS hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hxA
    exact (eventually_ge_atTop m).mono fun _ hn => K.mono hn hm
  refine ⟨fun n => (K.finite n).toFinset, ?_, ?_⟩
  · intro n
    rw [Set.Finite.coe_toFinset]
    simpa only [K.iUnion_eq] using Set.subset_iUnion K n
  intro d L
  simp only [Set.Finite.coe_toFinset, Catalog, ← mem_powerset, eventually_all_finset]
  intro M _
  by_cases hw : Written (pts d M) A
  · obtain ⟨S, hS, hs⟩ := hw.fin
    exact (cover S hS).mono fun _ hn _ => hs.mono hn
  · exact Eventually.of_forall fun _ h => (hw h).elim

namespace Scene

theorem catalogHigh : CatalogHigh := by
  intro g d μ h A hA n τ hτ
  obtain ⟨B, hB, hcat⟩ := catalogLemma hA
  have he := highLemma μ hτ
      (fun k => win_measurable n (recognizedCatalog d hA (B k).finite_toSet.countable)) <| by
    filter_upwards [h.best.spend.fine h.ext.1] with x hx
    filter_upwards [hcat d (x.viewAt n)] with k hk
    exact ⟨hx, hk⟩
  obtain ⟨k, hk⟩ := he.exists
  exact ⟨B k, hB k, hk⟩

end Scene
end
end Four

/- Broad subfamilies and almost sure algebraic templates on large sparse windows. -/
namespace Four
noncomputable section
open Filter MeasureTheory Finset

/-- The union of the proposed hyperplanes cannot cover the entire subfamily. -/
theorem broadLemma : BroadLemma := by
  classical
  intro ι J _ u L W r hs hW hcard a ha
  let F (j : J) := L.filter fun i => a j ⬝ᵥ u i = 0
  have hbound : ((univ.biUnion F).card : ℝ) ≤ (Fintype.card J : ℝ) * r := calc
    _ ≤ ∑ j, ((F j).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _j : J, r := sum_le_sum fun j _ => hs (a j) (ha j)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨i, hi, hout⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp (hbound.trans_lt hcard))
  refine ⟨⟨i, hi⟩, fun j hj => hout ?_⟩
  exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hW hi, hj⟩⟩

namespace Scene

private lemma recognizedLarge (b : ℝ) : Recognized (fun L => b < (L.card : ℝ)) := by
  intro ι _
  refine ⟨fun _ => b < (Fintype.card ι : ℝ), MeasurableSet.const _, fun L e => ?_⟩
  rw [Fintype.card_congr e, Fintype.card_coe]

/-- Apply the algebraic template on every secured patch containing the window,
then use that almost surely some patch contains it. -/
theorem usual : Usual := by
  intro g d μ h n r
  let P (L : Finset Wire) := Sparse (pointLift d) L r → dim d * r < (L.card : ℝ) →
    Written (pts d L) algReals
  have hp : Recognized P := (recognizedSparse d r).imp
    ((recognizedLarge (dim d * r)).imp (recognizedWritten d (Algebraic.countable ℚ ℝ)))
  have hall : ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ m : ℕ,
      x.Fine ∧ x.viewAt n ⊆ x.patch (sq m) → x.Fine ∧ P (x.viewAt n) := by
    refine ae_all_iff.mpr fun m => inherit_patch h ?_ m ?_
    · exact MeasurableSet.imp ((winLemma (g := g) (4*n) hp).2 m) (win_measurable n hp)
    · intro x hx _ hpin hsub
      refine ⟨hx, ?_⟩
      intro hs hlarge
      exact algebraic_template (pts d (x.viewAt n))
        (broadLemma hs (Finset.Subset.refl _) hlarge) (hpin.sub hsub.2)
  filter_upwards [h.best.spend.fine h.ext.1, hall] with x hx hm
  obtain ⟨m, hsub⟩ := (hx.win_eventually (4*n)).exists
  exact (hm m ⟨hx, hsub⟩).2

end Scene
end
end Four

/- Tests on an aperture are preserved when its lines are put back into the
original scene's coordinates. -/
namespace Four.Scene
noncomputable section
open Finset

variable {g : ℝ} {d n : ℕ} {c C ε : ℝ} {A : Finset ℝ} {K : FieldR}
  {x : Scene g} {i : Z} {l : Wire}

/-- Translating a wire changes its intercept by a linear combination of the
velocity and unit coordinates of the lift. -/
private def moveCoord (d : ℕ) (i : Z) : Coord (Ext d) where
  toFun v := fun
    | none => v none + (up i).1 * v (velIx d) - (up i).2 * v (unitIx d)
    | some j => v (some j)
  invFun v := fun
    | none => v none + (up i).2 * v (unitIx d) - (up i).1 * v (velIx d)
    | some j => v (some j)
  map_add' v w := by
    funext j
    cases j with
    | none => simp only [Pi.add_apply]; ring
    | some j => rfl
  map_smul' r v := by
    funext j
    cases j with
    | none => simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
    | some j => rfl
  left_inv v := by
    funext j
    cases j with
    | none => simp [velIx, unitIx]
    | some j => rfl
  right_inv v := by
    funext j
    cases j with
    | none => simp [velIx, unitIx]
    | some j => rfl

private lemma moveCoord_pointLift (d : ℕ) (i : Z) (l : Wire) :
    moveCoord d i (pointLift d l) = pointLift d (l.move i) := by
  funext j
  cases j with
  | none =>
    change l.b + (up i).1 * l.v - (up i).2 * 1 = l.off (up i)
    rw [mul_one, Wire.off]
  | some j => rfl

private lemma pull_dot {J : Type} [Fintype J] (T : Coord J) {a : Vec J} (ha : a ≠ 0) :
    ∃ b : Vec J, b ≠ 0 ∧ ∀ v, a ⬝ᵥ T v = b ⬝ᵥ v := by
  classical
  let E := dotProductEquiv ℝ J
  obtain ⟨b, hb⟩ := E.surjective (T.dualMap (E a))
  refine ⟨b, E.map_ne_zero_iff.mp ?_, fun v => ?_⟩
  · rw [hb]
    exact T.dualMap.map_ne_zero_iff.mpr (E.map_ne_zero_iff.mpr ha)
  · change E a (T v) = E b v
    rw [hb, LinearEquiv.dualMap_apply]

variable {L : Finset Wire}

open scoped Classical in
private lemma sparse_move (i : Z) {r : ℝ} (h : Sparse (pointLift d) L r) :
    Sparse (pointLift d) (L.image (Wire.move i)) r := by
  intro a ha
  obtain ⟨b, hb, he⟩ := pull_dot (moveCoord d i) ha
  rw [filter_image, card_image_of_injective _ (Wire.move_inj i)]
  simp only [← moveCoord_pointLift, he]
  exact h b hb

open scoped Classical in
private lemma written_move (i : Z) {S : Set ℝ} :
    Written (pts d (L.image (Wire.move i))) S ↔ Written (pts d L) S := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨(moveCoord d i).trans T, fun l => ?_⟩
    simpa only [pts, LinearEquiv.trans_apply, moveCoord_pointLift] using
      hT ⟨l.val.move i, mem_image_of_mem _ l.property⟩
  · rintro ⟨T, hT⟩
    refine ⟨(moveCoord d i).symm.trans T, ?_⟩
    rintro ⟨l, hl⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hl
    simpa only [pts, LinearEquiv.trans_apply, ← moveCoord_pointLift,
      LinearEquiv.symm_apply_apply] using hT ⟨w, hw⟩

open scoped Classical in
private lemma catalog_move (i : Z) {S B : Set ℝ} (h : Catalog d S B L) :
    Catalog d S B (L.image (Wire.move i)) := by
  intro M hM
  obtain ⟨N, hN, rfl⟩ := subset_image_iff.mp hM
  rw [written_move, written_move]
  exact h N hN

open scoped Classical in
private lemma shape_move (i : Z) (h : Shape L c C n) :
    Shape (L.image (Wire.move i)) c C n := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [filter_image, card_image_of_injective _ (Wire.move_inj i)]
    exact h.1 k
  · rw [card_image_of_injective _ (Wire.move_inj i)]
    exact h.2

lemma Fine.sight_mem (hx : x.Fine) :
    l ∈ x.sight i n ↔ l ∈ x.lines ∧ |l.off (up i)| ≤ 4*n := by
  classical
  rw [sight, mem_image]
  simp only [viewAt, (hx.shift i).mem, lines_shift, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hb⟩, rfl⟩
    rw [Wire.move_move, neg_add_cancel, Wire.move_zero]
    exact ⟨hw, hb⟩
  · rintro ⟨hl, hb⟩
    exact ⟨l.move i, ⟨⟨l, hl, rfl⟩, hb⟩, by simp⟩

lemma sight_shape (h : Shape (((act g).shift i x).viewAt n) c C n) :
    Shape (x.sight i n) c C n := shape_move (-i) h

lemma sight_ready (h : (act g).shift i x ∈ GoodSet g d c C ε n A) :
    Ready d c C ε n A (x.sight i n) :=
  ⟨sight_shape h.2.1, sparse_move (-i) h.2.2.1, (written_move (-i)).mpr h.2.2.2⟩

lemma sight_listed (h : (act g).shift i x ∈ ListSet g d K ε n A) :
    Listed d K ε n A (x.sight i n) :=
  ⟨sparse_move (-i) h.2.1, catalog_move (-i) h.2.2⟩

lemma Fine.sight_event (hx : x.Fine) (hn : 0 < n) {j : Z} (hj : j ∈ sqAt i n)
    (hl : x.live j) (k : Slot) : x.line j k ∈ x.sight i n := by
  refine hx.sight_mem.mpr ⟨x.line_mem hl k, ?_⟩
  have hb := ((act g).shift i x).line_bound (mem_sqAt.mp hj) k
  rw [line_shift, sub_add_cancel] at hb
  refine hb.trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end
end Four.Scene

/- Descent of projective chart transitions on a broad family. -/
namespace Four
noncomputable section

variable {K : FieldR} {ι J : Type}

lemma castVec_injective : Function.Injective (castVec (K := K) (J := J)) := by
  intro u v h
  funext j
  exact Subtype.ext (congrFun h j)

lemma castVec_smul (a : K) (v : KV K J) : castVec (a • v) = (a : ℝ) • castVec v := rfl

lemma castVec_add (u v : KV K J) : castVec (u + v) = castVec u + castVec v := rfl

/-- Project each output coordinate of the real transition to the subfield. -/
private def projectTransition (P : Coord J) (f : ℝ →ₗ[K] K) : Op K J where
  toFun x j := f (P (castVec x) j)
  map_add' x y := by
    funext j
    rw [castVec_add, map_add, Pi.add_apply, map_add]
    rfl
  map_smul' a x := by
    funext j
    rw [castVec_smul, map_smul, Pi.smul_apply]
    exact f.map_smul a (P (castVec x) j)

private lemma projectTransition_smul {P : Coord J} (f : ℝ →ₗ[K] K) {x y : KV K J} {a : ℝ}
    (h : P (castVec x) = a • castVec y) : projectTransition P f x = f a • y := by
  funext j
  change f (P (castVec x) j) = f a * y j
  rw [h, Pi.smul_apply, smul_eq_mul, mul_comm a, mul_comm (f a)]
  exact f.map_smul (y j) a

private lemma shows_transition {T S : Coord J} {z : Vec J} {x y : KV K J}
    (hx : Shows T z x) (hy : Shows S z y) :
    ∃ a : ℝ, a ≠ 0 ∧ (T.symm.trans S) (castVec x) = a • castVec y := by
  obtain ⟨b, hb, hx⟩ := hx
  obtain ⟨d, hd, hy⟩ := hy
  refine ⟨b * d⁻¹, mul_ne_zero hb (inv_ne_zero hd), ?_⟩
  rw [hx, hy, LinearEquiv.trans_apply, map_smul, LinearEquiv.symm_apply_apply, map_smul,
    mul_smul, inv_smul_smul₀ hd]

variable [Fintype J]

/-- Extend a subfield-linear operator to the real space by casting its matrix. -/
private lemma extend_op (G : Op K J) :
    ∃ R : Vec J →ₗ[ℝ] Vec J, ∀ x, R (castVec x) = castVec (G x) := by
  classical
  refine ⟨((LinearMap.toMatrix' G).map (algebraMap K ℝ)).mulVecLin, fun x => ?_⟩
  funext j
  change _ = algebraMap K ℝ (G x j)
  rw [← LinearMap.toMatrix'_mulVec G x, RingHom.map_mulVec]
  rfl

/-- In the coordinates of a projective frame, the map `R` from the first
chart to the second must act by the same scalar on every vector. -/
private lemma transition_scalar {u : ι → Vec J} (hu : Broad u) {T S : Coord J}
    (R : Vec J →ₗ[ℝ] Vec J) (he : ∀ i, ∃ b : ℝ, R (T (u i)) = b • S (u i)) :
    ∃ c : ℝ, ∀ x, R x = c • (T.symm.trans S) x := by
  classical
  obtain ⟨A, hA⟩ := standardLemma u hu
  let M := (S.symm.trans A).toLinearMap.comp (R.comp (A.symm.trans T).toLinearMap)
  let L : J → Vec J := LinearMap.toMatrix' M
  have hL (x : Vec J) (j : J) : L j ⬝ᵥ x = A (S.symm (R (T (A.symm x)))) j :=
    congrFun (LinearMap.toMatrix'_mulVec M x) j
  obtain ⟨c, hc⟩ := hA.scalar L (by
    intro i
    obtain ⟨b, hb⟩ := he i
    refine ⟨b, fun j => ?_⟩
    rw [hL, LinearEquiv.symm_apply_apply, hb, map_smul, LinearEquiv.symm_apply_apply, map_smul]
    rfl)
  refine ⟨c, fun x => S.symm.injective (A.injective ?_)⟩
  rw [map_smul, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  funext j
  simpa only [hL, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply,
    Pi.smul_apply, smul_eq_mul] using
    hc (A (T.symm x)) j

/-- Choose a linear projection which does not kill the transition. Rigidity
then identifies the projected operator with a nonzero multiple of it. -/
private lemma exists_projectTransition {u : ι → Vec J} {W : Finset ι} {T S : Coord J}
    {v w : ι → KV K J} (hu : Broad (fun i : ↥W => u i))
    (hv : Coded u W T v) (hw : Coded u W S w) :
    ∃ (f : ℝ →ₗ[K] K) (c : ℝ), c ≠ 0 ∧ ∀ x,
      castVec (projectTransition (T.symm.trans S) f x) = c • (T.symm.trans S) (castVec x) := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨0, 1, one_ne_zero, fun _ => Subsingleton.elim _ _⟩
  let P := T.symm.trans S
  -- Normalize on a nonzero coordinate of the image of the all-ones vector.
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (P.map_ne_zero_iff.mpr one_ne_zero)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hj
  obtain ⟨R, hR⟩ := extend_op (projectTransition P f)
  have he (i : ↥W) : ∃ r : ℝ, R (T (u i)) = r • S (u i) := by
    obtain ⟨a, _, ha⟩ := shows_transition (hv i i.property) (hw i i.property)
    obtain ⟨b, hb, hx⟩ := hv i i.property
    obtain ⟨d, _, hy⟩ := hw i i.property
    refine ⟨b⁻¹ * ((f a : ℝ) * d), ?_⟩
    rw [← inv_smul_smul₀ hb (T (u i)), ← hx, map_smul, hR, projectTransition_smul f ha,
      castVec_smul, hy, mul_smul, mul_smul]
  obtain ⟨c, hc⟩ := transition_scalar hu R he
  have h (x : KV K J) : castVec (projectTransition P f x) = c • P (castVec x) :=
    (hR x).symm.trans (hc (castVec x))
  refine ⟨f, c, ?_, h⟩
  intro hc0
  have hz := congrFun (h 1) j
  rw [hc0, zero_smul] at hz
  change (f (P 1 j) : ℝ) = 0 at hz
  rw [hf] at hz
  exact one_ne_zero hz

theorem descentLemma : DescentLemma := by
  intro ι J _ K u W T S v w hu hv hw
  obtain ⟨f, c, hc, h⟩ := exists_projectTransition hu hv hw
  let G := projectTransition (T.symm.trans S) f
  change ∀ x, castVec (G x) = c • (T.symm.trans S) (castVec x) at h
  constructor
  · rintro z ⟨x, a, ha, hx⟩
    refine ⟨G x, c * a, mul_ne_zero hc ha, ?_⟩
    rw [h, hx, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, mul_smul]
  have hG : Function.Injective G := by
    intro x y hxy
    apply castVec_injective
    apply (T.symm.trans S).injective
    apply smul_right_injective (Vec J) hc
    exact (h x).symm.trans ((congrArg castVec hxy).trans (h y))
  refine ⟨LinearEquiv.ofBijective G ⟨hG, LinearMap.injective_iff_surjective.mp hG⟩,
    fun i hi => ?_⟩
  obtain ⟨a, ha, hxy⟩ := shows_transition (hv i hi) (hw i hi)
  have he : G (v i) = f a • w i := projectTransition_smul f hxy
  by_cases hz : w i = 0
  · exact ⟨1, one_ne_zero, he.trans (by rw [hz, smul_zero, smul_zero])⟩
  refine ⟨f a, ?_, he⟩
  intro hfa
  have hi' := h (v i)
  rw [hxy, he, hfa, zero_smul, ← mul_smul] at hi'
  exact hz (castVec_injective ((smul_eq_zero.mp hi'.symm).resolve_left (mul_ne_zero hc ha)))

end
end Four

/- Real number fields, exceptional places and finiteness from local bounds. -/
namespace Four
noncomputable section
open Finset NumberField

theorem fieldRLemma : FieldRLemma := by
  intro A hA
  refine ⟨IntermediateField.adjoin ℚ (A : Set ℝ), ?_, IntermediateField.subset_adjoin ..⟩
  refine { to_finiteDimensional := ?_ }
  exact IntermediateField.finiteDimensional_adjoin fun _ hx => IsAlgebraic.isIntegral (hA hx)

theorem fieldR_countable (K : FieldR) (h : NumberField K) : (↑K : Set ℝ).Countable := by
  refine (Algebraic.countable ℚ ℝ).mono ?_
  intro x hx
  have ha : IsAlgebraic ℚ (⟨x, hx⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
  exact ha.algHom K.val

theorem outsideLemma : OutsideLemma := by
  intro K _ F
  have hT : (⋃ x ∈ (↑F : Set K) \ {0},
      Function.mulSupport (fun v : FinitePlace K => v x)).Finite :=
    F.finite_toSet.sdiff.biUnion fun _ hx => FinitePlace.hasFiniteMulSupport hx.2
  refine ⟨univ.disjSum hT.toFinset, ?_⟩
  rintro (v | v) hv
  · exact (hv (inl_mem_disjSum.mpr (mem_univ v))).elim
  · refine ⟨FinitePlace.add_le v, ?_⟩
    intro x hx hx0
    by_contra hne
    apply hv
    exact inr_mem_disjSum.mpr <| hT.mem_toFinset.mpr <| Set.mem_iUnion₂.mpr ⟨x, ⟨hx, hx0⟩, hne⟩

theorem heightLemma : HeightLemma := by
  intro K _ S C hC
  refine (finite_setOfPred_mulHeight₁_le K
    ((∏ v : InfinitePlace K, C ^ v.mult) * ∏ _ ∈ S.toRight, C)).subset ?_
  intro x hx
  change Height.mulHeight₁ x ≤ _
  have hbound (v : Place K) : max (modulus v x) 1 ≤ C := by
    refine max_le ((hx v).trans ?_) hC
    split
    · exact le_rfl
    · exact hC
  -- At all finite places outside S the height factor is exactly one.
  have hsupp : Function.mulSupport (fun v : FinitePlace K => max (v x) 1) ⊆ ↑S.toRight := by
    intro v hv
    apply mem_toRight.mpr
    by_contra hnot
    have hvx := hx (.inr v)
    rw [if_neg hnot] at hvx
    exact hv (max_eq_right hvx)
  rw [NumberField.mulHeight₁_eq, finprod_eq_prod_of_mulSupport_subset _ hsupp]
  have hmax (a : ℝ) : 0 ≤ max a 1 := zero_le_one.trans (le_max_right a 1)
  refine mul_le_mul ?_ ?_ ?_ ?_
  · refine prod_le_prod (fun _ _ => pow_nonneg (hmax _) _) ?_
    exact fun v _ => pow_le_pow_left₀ (hmax _) (hbound (.inl v)) _
  · exact prod_le_prod (fun _ _ => hmax _) fun v _ => hbound (.inr v)
  · exact prod_nonneg fun _ _ => hmax _
  · exact prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hC) _

end
end Four

/- High-probability windows with finite alphabets and catalogs. -/
namespace Four
noncomputable section
open Filter MeasureTheory Finset

namespace Scene

/-- Pass from thinness at integral radii to sparsity on the fourfold windows. -/
private lemma sparse_view {g : ℝ} {d : ℕ} {μ : Law g} (h : Cloud d μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(μ : Measure (Scene g)), ∀ᶠ n : ℕ in atTop,
      x.Fine ∧ Sparse (pointLift d) (x.viewAt n) (ε*n) := by
  filter_upwards [typical_ae h.ext h.best.spend] with x hx
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (thinLemmaWin h (diffuseLemma h) hx (ε/4) (by positivity))
  filter_upwards [eventually_ge_atTop m] with n hn
  have ht := hm (4*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, show ε/4 * (4 * (n:ℝ)) = ε*n by ring] at ht
  exact ⟨hx.1, sparse_iff.mpr ht⟩

/-- Sparse windows admit a finite catalog over any fixed number field, up to
an exceptional set of arbitrarily small probability. -/
theorem listLemma (hh : HighLemma) (hc : CatalogHigh)
    (hk : ∀ K : FieldR, NumberField K → (↑K : Set ℝ).Countable) : ListLemma := by
  intro g d μ h K hK ε hε τ hτ
  have hcount := hk K hK
  have hs := hh μ (half_pos hτ) (fun n => win_measurable n (recognizedSparse d (ε*n)))
    (sparse_view h hε)
  filter_upwards [hs] with n hn
  obtain ⟨B, hB, hcat⟩ := hc h hcount n (τ/2) (half_pos hτ)
  have hi := hn.inter hcat
  rw [add_halves] at hi
  refine ⟨B, hB, hi.mono (win_measurable n ((recognizedSparse d (ε*n)).and
    (recognizedCatalog d hcount B.finite_toSet.countable))) ?_⟩
  exact fun _ hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩

private lemma measurable_shape_tail (g c C : ℝ) (n : ℕ) :
    MeasurableSet {x : Scene g | x.Fine ∧ ∀ N ≥ n, Shape (x.viewAt N) c C N} := by
  convert MeasurableSet.iInter (fun N : ℕ => MeasurableSet.iInter (fun _ : n ≤ N =>
    win_measurable (g := g) N (recognizedShape c C N))) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact ⟨fun h N hN => ⟨h.1, h.2 N hN⟩,
    fun h => ⟨(h n le_rfl).1, fun N hN => (h N hN).2⟩⟩

/-- For large windows the shape persists at all larger scales, and at the
current scale a finite alphabet in a number field suffices with high probability. -/
theorem goodLemma (hh : HighLemma) (hc : CatalogHigh) (hu : Usual) (hf : FieldRLemma) :
    GoodLemma := by
  intro g d μ h
  obtain ⟨c, C, hcpos, hC, hshape⟩ := shapeLemma h
  refine ⟨c, C, hcpos, hC, ?_⟩
  intro ε hε hdim τ hτ
  have htail := hh μ hτ (measurable_shape_tail g c C) <| by
    filter_upwards [h.best.spend.fine h.ext.1, hshape] with x hx hs
    obtain ⟨m, hm⟩ := eventually_atTop.mp hs
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨hx, fun N hN => hm N (hn.trans hN)⟩
  have hcount : algReals.Countable := Algebraic.countable ℚ ℝ
  have halg := hh μ (half_pos hτ) (fun n => win_measurable n ((recognizedShape c C n).and
    ((recognizedSparse d (ε*n)).and (recognizedWritten d hcount)))) <| by
    have hall := ae_all_iff.mpr fun n : ℕ => hu h n (ε*n)
    filter_upwards [sparse_view h hε, hshape, hall] with x hx hs hw
    filter_upwards [hx, hs, eventually_gt_atTop 0] with n hn hsn hnpos
    refine ⟨hn.1, hsn, hn.2, hw n hn.2 ?_⟩
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hdim (Nat.cast_pos.mpr hnpos)).trans_le
      ((hsn.1 0).trans (Nat.cast_le.mpr (card_filter_le _ _)))
  filter_upwards [htail, halg] with n htn han
  obtain ⟨A, hA, hcat⟩ := hc h hcount n (τ/2) (half_pos hτ)
  obtain ⟨K, hK, hAK⟩ := hf hA
  have hi := han.inter hcat
  rw [add_halves] at hi
  refine ⟨htn, A, K, hK, hAK, hi.mono (win_measurable n ((recognizedShape c C n).and
    ((recognizedSparse d (ε*n)).and (recognizedWritten d A.finite_toSet.countable)))) ?_⟩
  rintro x ⟨⟨hx, hs, hsp, hw⟩, _, hcatx⟩
  exact ⟨hx, hs, hsp, hcatx _ (Finset.Subset.refl _) hw⟩

end Scene
end
end Four

/- The projective charts can be selected from finitely many templates. -/
namespace Four.Scene

theorem goodWindows : GoodLemma := goodLemma highLemma catalogHigh usual fieldRLemma
theorem listed : ListLemma := listLemma highLemma catalogHigh fieldR_countable

end Four.Scene
