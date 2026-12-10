import Submission.Proof.Work.RQERankLocus
import Submission.Proof.Work.SingularPolySlots5

/-! # Uniform real QE for bounded-degree matrix traces on witness walls

Keep the real coordinates in the order `((matrix slots ⊕ wall params) ⊕ label) ⊕ witness`.
In particular, eliminating the blue column coefficients or testing a witness-fiber rank never
freezes the matrix. Only the matrix shape, degree bound and semialgebraic wall *family* are
fixed. The wall parameter index need not be finite.
-/

noncomputable section
namespace Erdos1083.MatrixQE5

open MvPolynomial RQE SingularPolySlots5

variable {κ α ω σ K : Type*}

/-- The actual red incidence predicate. The right block is the witness, not the label. -/
def redTest [Fintype κ] (M : κ → α → MvPolynomial ω ℝ) (V : Set (ω → ℝ))
    (v : κ ⊕ ω → ℝ) : Prop :=
  v ∘ Sum.inr ∈ V ∧ ∀ j, ∑ i, v (.inl i) * eval (v ∘ Sum.inr) (M i j) = 0

/-- Column-space membership on the actual wall. No minor choice or rank assumption on `M`. -/
def blueTest [Fintype α] (M : κ → α → MvPolynomial ω ℝ) (V : Set (ω → ℝ))
    (v : κ ⊕ ω → ℝ) : Prop :=
  v ∘ Sum.inr ∈ V ∧ ∃ c : α → ℝ, ∀ i, v (.inl i) = ∑ j, eval (v ∘ Sum.inr) (M i j) * c j

theorem mem_redTest_fiber [Fintype κ] (M : κ → α → MvPolynomial ω ℝ) (V : Set (ω → ℝ))
    (q : κ → ℝ) (w : ω → ℝ) :
    w ∈ fiberSet (redTest M V) q ↔ w ∈ V ∧ ∀ j, ∑ i, q i * eval w (M i j) = 0 := Iff.rfl

theorem mem_blueTest_fiber [Fintype α] (M : κ → α → MvPolynomial ω ℝ) (V : Set (ω → ℝ))
    (b : κ → ℝ) (w : ω → ℝ) : w ∈ fiberSet (blueTest M V) b ↔
      w ∈ V ∧ ∃ c : α → ℝ, ∀ i, b i = ∑ j, eval w (M i j) * c j := Iff.rfl

/-- Normalization is a test on the label, *outside* the rank test on its witness trace. -/
def highLabels (P : (κ ⊕ ω → ℝ) → Prop) (t : ℕ) : Set (κ → ℝ) :=
  {q | 1 ∈ Set.range q ∧ RankGE P t q}

/-- Base coordinates (common to all labels): one padded slot per row, column and exponent,
then the freely varying parameters of the wall. -/
abbrev Base (κ α ω σ : Type*) (D : ℕ) := (κ × α × Slot ω D) ⊕ σ

/-- The particular base tuple for `M` and the wall parameter `u`. -/
def parameters [Fintype ω] (D : ℕ) (M : κ → α → MvPolynomial ω ℝ) (u : σ → ℝ) :
    Base κ α ω σ D → ℝ :=
  Sum.elim (fun ijs => coeffSlots D (M ijs.1 ijs.2.1) ijs.2.2) u

private abbrev Vars (κ α ω σ : Type*) (D : ℕ) := (Base κ α ω σ D ⊕ κ) ⊕ ω

private def wallCoord {D : ℕ} : σ ⊕ ω → Vars κ α ω σ D :=
  Sum.elim (fun s => .inl (.inl (.inr s))) Sum.inr

private def slotCoord {D : ℕ} (i : κ) (j : α) (s : Slot ω D) : Vars κ α ω σ D :=
  .inl (.inl (.inl (i, j, s)))

private def entry [Fintype ω] {D : ℕ} (v : Vars κ α ω σ D → ℝ) (i : κ) (j : α) : ℝ :=
  slotEval (v ∘ slotCoord i j) (v ∘ Sum.inr)

/-- The joint red family, even on arbitrary (not necessarily degree-`D`) padded tables. -/
def redFamily [Fintype κ] [Fintype ω] (D : ℕ) (W : (σ ⊕ ω → ℝ) → Prop)
    (v : (Base κ α ω σ D ⊕ κ) ⊕ ω → ℝ) : Prop :=
  W (v ∘ wallCoord) ∧ ∀ j : α, ∑ i, v (.inl (.inr i)) * entry v i j = 0

/-- The joint blue family. The auxiliary `c` is bound; its coordinates are not parameters. -/
def blueFamily [Fintype α] [Fintype ω] (D : ℕ) (W : (σ ⊕ ω → ℝ) → Prop)
    (v : (Base κ α ω σ D ⊕ κ) ⊕ ω → ℝ) : Prop :=
  W (v ∘ wallCoord) ∧ ∃ c : α → ℝ, ∀ i, v (.inl (.inr i)) = ∑ j, entry v i j * c j

/-- After the witness rank test, keep the label in the *active* right summand. -/
def highFamily {β : Type*} (P : ((β ⊕ κ) ⊕ ω → ℝ) → Prop) (t : ℕ) (v : β ⊕ κ → ℝ) : Prop :=
  1 ∈ Set.range (v ∘ Sum.inr) ∧ RankGE P t v

section Definability
variable [CommRing K] (h : K →+* ℝ)

private def entryPoly [Fintype ω] {D : ℕ} (i : κ) (j : α) : MvPolynomial (Vars κ α ω σ D) K :=
  rename (Sum.elim (slotCoord i j) Sum.inr) (universal ω K D)

private theorem eval_entryPoly [Fintype ω] {D : ℕ} (v : Vars κ α ω σ D → ℝ) (i : κ) (j : α) :
    eval₂ h v (entryPoly i j) = entry v i j := by
  classical
  simp only [entryPoly, eval₂_rename, universal, entry, slotEval, eval₂_sum, eval₂_mul,
    eval₂_prod, eval₂_pow, eval₂_X, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]

variable [Fintype κ] [Fintype α] [Fintype ω] (D : ℕ) {W : (σ ⊕ ω → ℝ) → Prop}

theorem redFamily_semialgebraic (hW : Semialgebraic h W) :
    Semialgebraic h (redFamily (κ := κ) (α := α) D W) := by
  apply (hW.reindex h wallCoord).and h
  apply Semialgebraic.finite_all
  intro j
  apply (Semialgebraic.poly_eq h (∑ i : κ, X (.inl (.inr i)) *
    entryPoly (ω := ω) (σ := σ) (D := D) i j) 0).congr h
  intro x
  simp only [eval₂_sum, eval₂_mul, eval₂_X, eval_entryPoly, eval₂_zero]

theorem blueFamily_semialgebraic (hW : Semialgebraic h W) :
    Semialgebraic h (blueFamily (κ := κ) (α := α) D W) := by
  apply (hW.reindex h wallCoord).and h
  have hs : Semialgebraic h (fun v : α ⊕ Vars κ α ω σ D → ℝ => ∀ i : κ,
      v (.inr (.inl (.inr i))) = ∑ j, entry (v ∘ Sum.inr) i j * v (.inl j)) := by
    apply Semialgebraic.finite_all
    intro i
    apply (Semialgebraic.poly_eq h (X (.inr (.inl (.inr i))))
      (∑ j : α, rename Sum.inr (entryPoly (ω := ω) (σ := σ) (D := D) i j) * X (.inl j))).congr h
    intro x
    simp only [eval₂_sum, eval₂_mul, eval₂_X, eval₂_rename, eval_entryPoly]
  exact hs.exBlock h

/-- This eliminates only finite blocks; no finiteness assumption on `β`. -/
theorem highFamily_semialgebraic {β : Type*} {P : ((β ⊕ κ) ⊕ ω → ℝ) → Prop}
    (hP : Semialgebraic h P) (t : ℕ) : Semialgebraic h (highFamily P t) := by
  have hn : Semialgebraic h (fun v : β ⊕ κ → ℝ => ∃ i : κ, v (.inr i) = 1) := by
    apply Semialgebraic.finite_ex
    intro i
    simpa only [eval₂_X, eval₂_one] using
      Semialgebraic.poly_eq h (X (.inr i) : MvPolynomial (β ⊕ κ) K) 1
  exact hn.and h (hP.rankGE h t)

end Definability

private theorem high_fiber_of {β : Type*} {P : ((β ⊕ κ) ⊕ ω → ℝ) → Prop} {a : β → ℝ}
    {Q : (κ ⊕ ω → ℝ) → Prop} (hf : ∀ q, fiberSet P (Sum.elim a q) = fiberSet Q q) (t : ℕ) :
    fiberSet (highFamily P t) a = highLabels Q t := by
  ext q
  change (1 ∈ Set.range q ∧ RankGE P t (Sum.elim a q)) ↔ (1 ∈ Set.range q ∧ RankGE Q t q)
  simp only [RankGE, hf]

section Specialization
variable [Fintype ω] (D : ℕ) (W : (σ ⊕ ω → ℝ) → Prop) (M : κ → α → MvPolynomial ω ℝ)
    (hM : ∀ i j, (M i j).totalDegree ≤ D) (u : σ → ℝ)

private theorem wall_at (q : κ → ℝ) (w : ω → ℝ) :
    Sum.elim (Sum.elim (parameters D M u) q) w ∘ wallCoord = Sum.elim u w := by
  funext k
  cases k <;> rfl

include hM

private theorem entry_at (q : κ → ℝ) (w : ω → ℝ) (i : κ) (j : α) :
    entry (Sum.elim (Sum.elim (parameters D M u) q) w) i j = eval w (M i j) :=
  (eval_eq_slotEval (M i j) (hM i j) w).symm

theorem redFamily_fiber [Fintype κ] (q : κ → ℝ) :
    fiberSet (redFamily D W) (Sum.elim (parameters D M u) q) =
      fiberSet (redTest M (fiberSet W u)) q := by
  ext w
  rw [mem_redTest_fiber]
  change (W (_ ∘ wallCoord) ∧ ∀ j, ∑ i, q i * entry _ i j = 0) ↔ _
  simp only [wall_at, entry_at D M hM, fiberSet, Set.mem_ofPred_eq]

theorem blueFamily_fiber [Fintype α] (b : κ → ℝ) :
    fiberSet (blueFamily D W) (Sum.elim (parameters D M u) b) =
      fiberSet (blueTest M (fiberSet W u)) b := by
  ext w
  rw [mem_blueTest_fiber]
  change (W (_ ∘ wallCoord) ∧ ∃ c : α → ℝ, ∀ i, b i = ∑ j, entry _ i j * c j) ↔ _
  simp only [wall_at, entry_at D M hM, fiberSet, Set.mem_ofPred_eq]

theorem redHigh_fiber [Fintype κ] (t : ℕ) :
    fiberSet (highFamily (redFamily D W) t) (parameters D M u) =
      highLabels (redTest M (fiberSet W u)) t := high_fiber_of (redFamily_fiber D W M hM u) t

theorem blueHigh_fiber [Fintype α] (t : ℕ) :
    fiberSet (highFamily (blueFamily D W) t) (parameters D M u) =
      highLabels (blueTest M (fiberSet W u)) t := high_fiber_of (blueFamily_fiber D W M hM u) t

end Specialization

section Bounds
variable {η β : Type*}

/-- Bounded sign tests, usable either over `ℝ` or over the indicated coefficient field. -/
structure Dictionaries (L : Subfield ℝ) (S : Set (η → ℝ)) (B : ℕ) : Prop where
  dictionary : ∃ T : Finset (MvPolynomial η ℝ), IsBoundedDictionary (RingHom.id ℝ) S B T
  fieldDictionary : ∃ T : Finset (MvPolynomial η L), IsBoundedDictionary L.subtype S B T

/-- The actual coordinate image, not its algebraic or topological closure. -/
abbrev coords (J : Finset η) (S : Set (η → ℝ)) : Set (J → ℝ) :=
  (fun x : η → ℝ => x ∘ ((↑) : J → η)) '' S

/-- `B` simultaneously bounds dictionary sizes, test degrees and relation degrees. A relation
is a *single nonzero polynomial in the selected coordinates* vanishing on the whole image. -/
structure FiberFormat (L : Subfield ℝ) (S : Set (η → ℝ)) (B : ℕ) : Prop
    extends Dictionaries L S B where
  projected (J : Finset η) : Dictionaries L (coords J S) B
  relation (J : Finset η) : interior (coords J S) = ∅ →
    HasPolynomialRelation L.subtype (coords J S) B

private theorem widen_dictionary {A : Type*} [CommRing A] {g : A →+* ℝ} {S : Set (η → ℝ)} {b B : ℕ}
    (H : ∃ T, IsBoundedDictionary g S b T) (hb : b ≤ B) : ∃ T, IsBoundedDictionary g S B T := by
  obtain ⟨T, hT⟩ := H
  exact ⟨T, hT.card_le.trans hb, fun p hp => (hT.degree_le p hp).trans hb, hT.controls⟩

private theorem Dictionaries.widen {L : Subfield ℝ} {S : Set (η → ℝ)} {b B : ℕ}
    (d : Dictionaries L S b) (hb : b ≤ B) : Dictionaries L S B :=
  ⟨widen_dictionary d.dictionary hb, widen_dictionary d.fieldDictionary hb⟩

private theorem widen_relation {L : Subfield ℝ} {S : Set (η → ℝ)} {b B : ℕ}
    (r : HasPolynomialRelation L.subtype S b) (hb : b ≤ B) : HasPolynomialRelation L.subtype S B := by
  obtain ⟨p, hp, hd, hv⟩ := r
  exact ⟨p, hp, hd.trans hb, hv⟩

private theorem FiberFormat.widen {L : Subfield ℝ} {S : Set (η → ℝ)} {b B : ℕ}
    (f : FiberFormat L S b) (hb : b ≤ B) : FiberFormat L S B :=
  ⟨f.toDictionaries.widen hb, fun J => (f.projected J).widen hb,
    fun J hi => widen_relation (f.relation J hi) hb⟩

variable [CommRing K] (h : K →+* ℝ)

private theorem uniform_dicts {P : (β ⊕ η → ℝ) → Prop} (hP : Semialgebraic h P) :
    ∃ b : ℕ, ∀ a, Dictionaries (parameterField h a) (fiberSet P a) b := by
  obtain ⟨b, H⟩ := hP.uniform_fiberDictionary h
  refine ⟨b, fun a => ⟨H ℝ h (RingHom.id ℝ) (RingHom.id_comp _) a, ?_⟩⟩
  let L := parameterField h a
  have hh (c : K) : h c ∈ L := Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  exact H L (h.codRestrict L hh) L.subtype rfl
    (fun i => ⟨a i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩)

private theorem uniform_fibers [Fintype η] {P : (β ⊕ η → ℝ) → Prop} (hP : Semialgebraic h P) :
    ∃ B : ℕ, ∀ a, FiberFormat (parameterField h a) (fiberSet P a) B := by
  classical
  obtain ⟨d, hr⟩ := hP.allCoordinateRelations h
  obtain ⟨b, hb⟩ := uniform_dicts h hP
  choose n hn using fun J : Finset η => uniform_dicts h (hP.coordinateImage h ((↑) : J → η))
  let s := Finset.univ.sup n
  refine ⟨max d (max b s), fun a => ⟨(hb a).widen ((le_max_left b s).trans (le_max_right ..)),
    fun J => (hn J a).widen ?_, fun J hi => widen_relation (hr J a hi) (le_max_left ..)⟩⟩
  exact (Finset.le_sup (f := n) (Finset.mem_univ J)).trans ((le_max_right b s).trans (le_max_right ..))

-- There are only card ω + 2 different threshold tests, even including the always-false one.
private theorem highFamily_cap [Fintype ω] (P : ((β ⊕ κ) ⊕ ω → ℝ) → Prop) (t : ℕ) :
    highFamily P (min t (Fintype.card ω + 1)) = highFamily P t := by
  rcases le_total t (Fintype.card ω + 1) with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht]
    have hn (m : ℕ) (hm : Fintype.card ω < m) (v : β ⊕ κ → ℝ) : ¬ RankGE P m v := by
      rintro ⟨j, _⟩
      exact hm.not_ge (by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding j)
    funext v
    simp only [highFamily, hn _ (Nat.lt_succ_self _) v, hn _ ((Nat.lt_succ_self _).trans_le ht) v]

private theorem trace_and_high [Fintype κ] [Fintype ω] {P : ((β ⊕ κ) ⊕ ω → ℝ) → Prop}
    (hP : Semialgebraic h P) : ∃ B : ℕ,
      (∀ v, FiberFormat (parameterField h v) (fiberSet P v) B) ∧
      ∀ t a, FiberFormat (parameterField h a) (fiberSet (highFamily P t) a) B := by
  classical
  obtain ⟨b, hb⟩ := uniform_fibers h hP
  let n := Fintype.card ω + 1
  choose d hd using fun k : Fin (n + 1) => uniform_fibers h (highFamily_semialgebraic h hP k.val)
  let s := Finset.univ.sup d
  refine ⟨max b s, fun v => (hb v).widen (le_max_left ..), fun t a => ?_⟩
  let k : Fin (n + 1) := ⟨min t n, Nat.lt_succ_of_le (min_le_right ..)⟩
  rw [← highFamily_cap P t]
  exact (hd k a).widen ((Finset.le_sup (f := d) (Finset.mem_univ k)).trans (le_max_right b s))

/-- One format for both colors, **before** the actual matrix, wall parameters, label, rank
threshold and coordinate subset. The low-trace conclusion in fact works for *every* label.
In the high-label conclusion even the coefficient field of the certificates excludes the
variable label: it is generated just by `h(K)`, the padded coefficient table and `u`. -/
theorem uniform_format [Fintype κ] [Fintype α] [Fintype ω] (D : ℕ) {W : (σ ⊕ ω → ℝ) → Prop}
    (hW : Semialgebraic h W) : ∃ B : ℕ, ∀ (M : κ → α → MvPolynomial ω ℝ),
      (∀ i j, (M i j).totalDegree ≤ D) → ∀ u : σ → ℝ,
      let p := parameters D M u
      let V := fiberSet W u
      (∀ q, FiberFormat (parameterField h (Sum.elim p q)) (fiberSet (redTest M V) q) B ∧
            FiberFormat (parameterField h (Sum.elim p q)) (fiberSet (blueTest M V) q) B) ∧
      ∀ t, FiberFormat (parameterField h p) (highLabels (redTest M V) t) B ∧
           FiberFormat (parameterField h p) (highLabels (blueTest M V) t) B := by
  obtain ⟨r, rlo, rhi⟩ := trace_and_high h (redFamily_semialgebraic (κ := κ) (α := α) h D hW)
  obtain ⟨b, blo, bhi⟩ := trace_and_high h (blueFamily_semialgebraic (κ := κ) (α := α) h D hW)
  refine ⟨max r b, fun M hM u => ⟨fun q => ?_, fun t => ?_⟩⟩
  · rw [← redFamily_fiber D W M hM u q, ← blueFamily_fiber D W M hM u q]
    exact ⟨(rlo _).widen (le_max_left ..), (blo _).widen (le_max_right ..)⟩
  · rw [← redHigh_fiber D W M hM u t, ← blueHigh_fiber D W M hM u t]
    exact ⟨(rhi t _).widen (le_max_left ..), (bhi t _).widen (le_max_right ..)⟩

end Bounds

end Erdos1083.MatrixQE5
