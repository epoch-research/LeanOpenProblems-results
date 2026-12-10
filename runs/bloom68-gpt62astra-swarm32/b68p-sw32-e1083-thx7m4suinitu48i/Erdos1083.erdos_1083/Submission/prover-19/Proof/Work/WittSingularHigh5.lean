import Submission.Proof.Work.MatrixTransport5
import Submission.Proof.Work.MatrixWallRank5
import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.PolarFamily32

/-! # High supports and low witness traces for the singular bare Witt charts

The format constant is chosen at fixed budgets and input format, not at a chosen
wall, matrix, quadratic space, finite population, threshold or coordinate projection.
The sets on the witness side include membership in the current real wall. On the
endpoint side the supports are whole real high loci; the masks are their pullbacks
to the original carriers. This is a scene bound, not a price or a forest recursion.
-/

noncomputable section
namespace Erdos1083.WittSingularHigh5
open Module MvPolynomial MatrixTransport5 MatrixQE5 RQE RealRank
open PolarClaims5 (Space Annihilates flags RealCanon)

abbrev Format {σ : Type*} (S : Set (σ → ℝ)) (B : ℕ) := HasFormat (RingHom.id ℝ) S B

/-- One relation on the entire projected set. There is no choice of polynomial per point. -/
def FiberRelations {σ : Type*} (S : Set (σ → ℝ)) (B : ℕ) : Prop :=
  ∀ I : Finset σ, interior (coords I S) = ∅ → HasPolynomialRelation (RingHom.id ℝ) (coords I S) B

/-- All bounds here, including the elimination degree, are the same preselected `B`. -/
structure Cert {σ : Type*} (S : Set (σ → ℝ)) (B : ℕ) : Prop where
  format : Format S B
  projected (I : Finset σ) : Format (coords I S) B
  relations : FiberRelations S B

variable {σ : Type*} {S : Set (σ → ℝ)} {B k t : ℕ}

private theorem realCert {L : Subfield ℝ} (F : FiberFormat L S B) : Cert S B := by
  refine ⟨F.dictionary, fun I ↦ (F.projected I).dictionary, fun I hi ↦ ?_⟩
  obtain ⟨p, hp, hd, hv⟩ := F.relation I hi
  refine ⟨MvPolynomial.map L.subtype p, (map_ne_zero_iff _ (MvPolynomial.map_injective _ L.subtype_injective)).mpr hp,
    ?_, fun y hy ↦ ?_⟩
  · simpa only [totalDegree, support_map_of_injective _ L.subtype_injective] using hd
  · rw [eval₂_id, eval_map]; exact hv y hy

/-- Same finset-indexed certificate in evaluation form, over `ℝ` itself. -/
theorem Cert.fiberRelations (c : Cert S B) (I : Finset σ) (hi : interior (coords I S) = ∅) :
    ∃ p : MvPolynomial I ℝ, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ y ∈ coords I S, eval y p = 0 := by
  simpa only [HasPolynomialRelation, eval₂_id] using c.relations I hi

theorem Cert.projectionDicts (c : Cert S B) [Fintype σ] : ProjectionDicts ℝ S := by
  intro I
  obtain ⟨T, hT⟩ := c.projected I
  exact ⟨T, fun x hx y he ↦ (hT.controls x y he).mp hx⟩

/-- Enumerated coordinates, including the empty tuple when `k = 0`. -/
abbrev HasOpen (S : Set (σ → ℝ)) (k : ℕ) := ∃ f : Fin k ↪ σ, (interior (project f S)).Nonempty

private theorem open_comp {τ ι : Type*} [Fintype τ] [Fintype ι] (f : τ → σ) (e : ι ↪ τ)
    (h : (interior (project f S)).Nonempty) : (interior (project (f ∘ e) S)).Nonempty := by
  let L := LinearMap.funLeft ℝ ℝ (e : ι → τ)
  have ho : IsOpenMap L := L.isOpenMap_of_finiteDimensional e.injective.surjective_comp_right
  have h' : (interior (project e (project f S))).Nonempty := (h.image L).mono (ho.image_interior_subset _)
  simpa only [project, Set.image_image, Function.comp_def] using h'

private theorem open_of_le (h : HasOpen S t) (hle : k ≤ t) : HasOpen S k := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(Fin.castLEEmb hle).trans f, open_comp f (Fin.castLEEmb hle) hf⟩

/-- Read the projected relation in the caller's own order of coordinates. -/
theorem Cert.enumRelation (c : Cert S B) (f : Fin t ↪ σ) (hf : interior (project f S) = ∅) :
    ∃ p : MvPolynomial (Fin t) ℝ, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ x ∈ S, eval (x ∘ f) p = 0 := by
  let I := Finset.univ.map f
  let e : Fin t ≃ I := (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := Fin t))).symm.trans
    (Finset.equivMap f Finset.univ)
  have he : (f : Fin t → σ) ∘ e.symm = ((↑) : I → σ) := by
    funext i; exact congrArg Subtype.val (e.apply_symm_apply i)
  have hi : interior (coords I S) = ∅ := Set.not_nonempty_iff_eq_empty.mp fun h ↦
    Set.not_nonempty_iff_eq_empty.mpr hf (open_comp ((↑) : I → σ) e.toEmbedding h)
  obtain ⟨p, hp, hd, hz⟩ := c.fiberRelations I hi
  refine ⟨rename e.symm p, (rename_eq_zero_iff_of_injective _ e.symm.injective).not.mpr hp,
    (totalDegree_rename_le _ _).trans hd, fun x hx ↦ ?_⟩
  rw [eval_rename, Function.comp_assoc, he]; exact hz _ ⟨x, hx, rfl⟩

/-- Image version: also applies verbatim to an empty projection with `t = 0`. -/
theorem Cert.enumRelations (c : Cert S B) (t : ℕ) (f : Fin t ↪ σ) (hf : interior (project f S) = ∅) :
    ∃ p : MvPolynomial (Fin t) ℝ, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ y ∈ project f S, eval y p = 0 := by
  obtain ⟨p, hp, hd, hv⟩ := c.enumRelation f hf
  exact ⟨p, hp, hd, fun _ ⟨x, hx, he⟩ ↦ he ▸ hv x hx⟩

/-- Real input to a wall cutter (no dependency on a particular cut implementation). -/
abbrev WallDep (S : Set (σ → ℝ)) (j B : ℕ) := ∀ f : Fin (j+1) ↪ σ,
  ∃ p : MvPolynomial (Fin (j+1)) ℝ, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ x ∈ S, eval (x ∘ f) p = 0

structure LowTrace (S : Set (σ → ℝ)) (k B : ℕ) : Prop extends Cert S B where
  small : ¬ HasOpen S k

theorem LowTrace.relation (h : LowTrace S k B) (ht : k ≤ t) (f : Fin t ↪ σ) :
    ∃ p : MvPolynomial (Fin t) ℝ, p ≠ 0 ∧ p.totalDegree ≤ B ∧ ∀ x ∈ S, eval (x ∘ f) p = 0 :=
  h.toCert.enumRelation f (Set.not_nonempty_iff_eq_empty.mp fun ho ↦ h.small (open_of_le ⟨f, ho⟩ ht))

theorem LowTrace.wallDep (h : LowTrace S k B) : WallDep S (k-1) B := h.relation (by omega)

theorem LowTrace.dim_le [Fintype σ] (h : LowTrace S k B) : dim S ≤ k-1 := by
  apply Finset.sup_le
  intro I hI
  have ho : HasOpen S I.card := ⟨I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _),
    open_comp _ I.equivFin.symm.toEmbedding (mem_active.mp hI)⟩
  have := mt (open_of_le ho) h.small
  omega

section Matrices
variable {n a b m : ℕ}

abbrev redHigh (M : ChartMatrix n a) (W : Set (Tuple (n-2))) (k : ℕ) := highLabels (redTest M W) k
abbrev blueHigh (M : ChartMatrix n a) (W : Set (Tuple (n-2))) (k : ℕ) := highLabels (blueTest M W) k

structure MatrixBounds (M : ChartMatrix n a) (W : Set (Tuple (n-2))) (B : ℕ) : Prop where
  wall : Cert W B
  red (q : Tuple n) : Cert (fiberSet (redTest M W) q) B
  blue (q : Tuple n) : Cert (fiberSet (blueTest M W) q) B
  redSupport (k : ℕ) : Cert (redHigh M W k) B
  blueSupport (k : ℕ) : Cert (blueHigh M W k) B

def MatrixRule (n a m B : ℕ) : Prop := ∀ (M : ChartMatrix n a),
  (∀ i j, (M i j).totalDegree ≤ 8) → ∀ W, Format W m → MatrixBounds M W B

/-- The only QE template is the integer universal family of format `m`. Its code and
all degree-eight entry coefficients are specialized *after* the format bound is chosen. -/
theorem uniform_matrix (n a m : ℕ) : ∃ B, MatrixRule n a m B := by
  obtain ⟨B, run⟩ := MatrixQE5.uniform_format (κ := Fin n) (α := Fin a) (Int.castRingHom ℝ) 8
    (semialgebraic_universal (Fin (n-2)) m)
  refine ⟨B, fun M hM W hW ↦ ?_⟩
  obtain ⟨u, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hW
  obtain ⟨lo, hi⟩ := run M hM (RingHom.id ℝ ∘ u)
  refine ⟨?_, fun q ↦ realCert (lo q).1, fun q ↦ realCert (lo q).2,
    fun k ↦ realCert (hi k).1, fun k ↦ realCert (hi k).2⟩
  -- The zero row imposes no equation, so its actual fiber certifies the wall too.
  have e (W : Set (Tuple (n-2))) : fiberSet (redTest M W) (0 : Tuple n) = W := by
    apply Set.ext; intro w
    change (w ∈ W ∧ ∀ j : Fin a, (∑ i : Fin n, (0 : ℝ) * eval w (M i j)) = 0) ↔ w ∈ W
    simp
  simpa only [e] using realCert (lo 0).1

end Matrices

section Scenes
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V}
variable {a b m : ℕ} {C : Charts Q a} {bits : Bits} {W : Set (Tuple (finrank ℝ V - 2))}

abbrev redCut (a b z : ℕ) := MatrixWallRank5.highCut z (b-1) (a+b-1)
abbrev blueCut (a b z : ℕ) := MatrixWallRank5.highCut z (a-1) (a+b-1)

/-- Properness of the whole supports, without assuming a bound on their populations. -/
structure SceneBounds (b B : ℕ) (C : Charts Q a) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2)))
    : Prop extends MatrixBounds (C.M bits) W B where
  proper : ∀ z, dim W ≤ z → z ≤ a+b-1 →
    dim (redHigh (C.M bits) W (redCut a b z)) ≤ a+b-1 ∧
    dim (blueHigh (C.M bits) W (blueCut a b z)) ≤ a+b-2
  wallDim : dim W ≤ a+b-1

theorem SceneBounds.high_dims (s : SceneBounds b B C bits W) :
    dim (redHigh (C.M bits) W (redCut a b (dim W))) ≤ a+b-1 ∧
    dim (blueHigh (C.M bits) W (blueCut a b (dim W))) ≤ a+b-2 := s.proper _ le_rfl s.wallDim

private theorem dim_le_card {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) : dim S ≤ Fintype.card ι :=
  Finset.sup_le fun I _ ↦ I.card_le_univ

theorem dim_univ (ι : Type*) [Fintype ι] : dim (Set.univ : Set (ι → ℝ)) = Fintype.card ι := by
  apply le_antisymm (dim_le_card _)
  let I : Finset ι := Finset.univ
  have h : I ∈ active (Set.univ : Set (ι → ℝ)) := by
    apply mem_active.mpr
    unfold OpenProjection project
    have surj : Function.Surjective (fun x : ι → ℝ ↦ x ∘ ((↑) : I → ι)) :=
      Subtype.val_injective.surjective_comp_right
    rw [Set.image_univ_of_surjective surj, interior_univ]
    exact Set.univ_nonempty
  simpa only [dim, I, Finset.card_univ] using Finset.le_sup (f := Finset.card) h

/-- Constructor at fixed budgets. `finrank` is used only to specialize a bound which
has already been obtained at the numerical shape `a+b+1`. All four charts use it. -/
theorem uniform_charts (a b m : ℕ) (hb : 1 ≤ b) : ∃ B : ℕ,
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = a+b+1 →
    ∀ {Q : QuadraticForm ℝ V} (C : Charts Q a) bits W, Format W m → SceneBounds b B C bits W := by
  obtain ⟨B, run⟩ := uniform_matrix (a+b+1) a m
  refine ⟨B, fun V _ _ _ hd Q C bits W hW ↦ ?_⟩
  have run' : MatrixRule (finrank ℝ V) a m B := hd.symm ▸ run
  have c := run' (C.M bits) (C.degree bits) W hW
  have ha := C.ha
  refine ⟨c, fun z hz htop ↦ ?_, ?_⟩
  · obtain ⟨hr, hb'⟩ := MatrixWallRank5.proper_high (a := a) (b := b) (H := a+b-1)
      (C.M bits) W (by simpa) (Fintype.card_fin a) (by omega) hb (by omega)
      c.wall.projectionDicts (fun w _ ↦ C.independent bits w) hz htop
    exact ⟨hr, by simpa only [Nat.sub_sub] using hb'⟩
  · have h := dim_le_card W
    simp only [Fintype.card_fin, hd] at h
    omega

/-- The wall is intersected *before* testing, projecting or selecting a witness. -/
abbrev redTrace (C : Charts Q a) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2))) (U : Space (Dual ℝ V)) :=
  {w | w ∈ W ∧ Annihilates U (C.plane bits w)}

abbrev blueTrace (C : Charts Q a) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2))) (T : Space V) :=
  {w | w ∈ W ∧ T ≤ C.plane bits w}

section Labels
variable {I J : Type*} {X : I → Space (Dual ℝ V)} {Y : J → Space V}

/-- The same real certificates work for all labels, even those retained as high. -/
theorem SceneBounds.red_trace (s : SceneBounds b B C bits W) (P : C.Presents X Y) (i : I) :
    Cert (redTrace C bits W (X i)) B :=
  (congrArg (fun T ↦ Cert T B) (P.red_fiber bits W i)).mp (s.red (P.red i))

theorem SceneBounds.blue_trace (s : SceneBounds b B C bits W) (P : C.Presents X Y) (j : J) :
    Cert (blueTrace C bits W (Y j)) B :=
  (congrArg (fun T ↦ Cert T B) (P.blue_fiber bits W j)).mp (s.blue (P.blue j))

theorem SceneBounds.red_low (s : SceneBounds b B C bits W) (P : C.Presents X Y) (k : ℕ) (i : I)
    (hl : P.red i ∉ redHigh (C.M bits) W k) : LowTrace (redTrace C bits W (X i)) k B :=
  ⟨s.red_trace P i, mt (P.red_high_iff bits W k i).mpr hl⟩

theorem SceneBounds.blue_low (s : SceneBounds b B C bits W) (P : C.Presents X Y) (k : ℕ) (j : J)
    (hl : P.blue j ∉ blueHigh (C.M bits) W k) : LowTrace (blueTrace C bits W (Y j)) k B :=
  ⟨s.blue_trace P j, mt (P.blue_high_iff bits W k j).mpr hl⟩
end Labels

section Flags
variable {X : Finset (Space (Dual ℝ V))} {Y : Finset (Space V)}

/-- Finite subfamilies of the *original* carriers, not samples used to infer a dimension. -/
abbrev redMask (P : OnFinsets C X Y) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2))) (k : ℕ) :=
  P.redSlice (redHigh (C.M bits) W k)

abbrev blueMask (P : OnFinsets C X Y) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2))) (k : ℕ) :=
  P.blueSlice (blueHigh (C.M bits) W k)

theorem mem_redMask (P : OnFinsets C X Y) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2)))
    (k : ℕ) (u : X) : u.val ∈ redMask P bits W k ↔ HasOpen (redTrace C bits W u.val) k :=
  (P.mem_redSlice _ u).trans (P.red_high_iff bits W k u)

theorem mem_blueMask (P : OnFinsets C X Y) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2)))
    (k : ℕ) (v : Y) : v.val ∈ blueMask P bits W k ↔ HasOpen (blueTrace C bits W v.val) k :=
  (P.mem_blueSlice _ v).trans (P.blue_high_iff bits W k v)

theorem SceneBounds.red_off (s : SceneBounds b B C bits W) (P : OnFinsets C X Y) (k : ℕ)
    {u : Space (Dual ℝ V)} (hu : u ∈ X) (hl : u ∉ redMask P bits W k) : LowTrace (redTrace C bits W u) k B :=
  s.red_low P k ⟨u, hu⟩ (mt (P.mem_redSlice _ ⟨u, hu⟩).mpr hl)

theorem SceneBounds.blue_off (s : SceneBounds b B C bits W) (P : OnFinsets C X Y) (k : ℕ)
    {v : Space V} (hv : v ∈ Y) (hl : v ∉ blueMask P bits W k) : LowTrace (blueTrace C bits W v) k B :=
  s.blue_low P k ⟨v, hv⟩ (mt (P.mem_blueSlice _ ⟨v, hv⟩).mpr hl)

/-- Endpoint fallback preserves the full original flag count, without requiring these
pairs to have a chosen site on this chart or wall. The two thresholds may differ. -/
theorem card_high_flags (P : OnFinsets C X Y) (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2))) (k l : ℕ) :
    (flags Annihilates (redMask P bits W k) (blueMask P bits W l)).card =
      (dotFlags (P.redSites (redHigh (C.M bits) W k)) (P.blueSites (blueHigh (C.M bits) W l))).card :=
  P.card_flags_slices ..

/-- A single chart and witness on each original flag, fixed before all cuts. Values off
eligible pairs are arbitrary; no injectivity on pairs or surjectivity onto `W` is asserted. -/
structure FlagSites (C : Charts Q a) (X : Finset (Space (Dual ℝ V))) (Y : Finset (Space V)) where
  chart : Space (Dual ℝ V) × Space V → Bits
  point : Space (Dual ℝ V) × Space V → Tuple (finrank ℝ V - 2)
  valid : ∀ e ∈ flags Annihilates X Y,
    Annihilates e.1 (C.plane (chart e) (point e)) ∧ e.2 ≤ C.plane (chart e) (point e)

private theorem exists_site (P : OnFinsets C X Y) (e : Space (Dual ℝ V) × Space V) (h : e ∈ flags Annihilates X Y) :
    ∃ p : Bits × Tuple (finrank ℝ V - 2), Annihilates e.1 (C.plane p.1 p.2) ∧ e.2 ≤ C.plane p.1 p.2 := by
  obtain ⟨hu, hv, he⟩ := PolarClaims5.mem_flags.mp h
  obtain ⟨bits, w, hr, hb⟩ := P.cover ⟨e.1, hu⟩ ⟨e.2, hv⟩ he
  exact ⟨(bits, w), hr, hb⟩

def flagSites (P : OnFinsets C X Y) : FlagSites C X Y := by
  classical
  let f (e : Space (Dual ℝ V) × Space V) := if h : e ∈ flags Annihilates X Y then (exists_site P e h).choose else default
  refine ⟨fun e ↦ (f e).1, fun e ↦ (f e).2, fun e he ↦ ?_⟩
  simpa only [f, dif_pos he] using (exists_site P e he).choose_spec

namespace FlagSites
variable (g : FlagSites C X Y) (E : Finset (Space (Dual ℝ V) × Space V))

open Classical in
/-- Stay on the selected original edges. In particular entering a smaller wall never
reselects a chart or a point for an edge. -/
def mask (bits : Bits) (W : Set (Tuple (finrank ℝ V - 2))) := E.filter (fun e ↦ g.chart e = bits ∧ g.point e ∈ W)

@[simp] theorem mem_mask {e : Space (Dual ℝ V) × Space V} :
    e ∈ g.mask E bits W ↔ e ∈ E ∧ g.chart e = bits ∧ g.point e ∈ W := by classical exact Finset.mem_filter

theorem mask_valid (hE : E ⊆ flags Annihilates X Y) {e : Space (Dual ℝ V) × Space V} (he : e ∈ g.mask E bits W) :
    g.point e ∈ redTrace C bits W e.1 ∧ g.point e ∈ blueTrace C bits W e.2 := by
  obtain ⟨hm, rfl, hw⟩ := (g.mem_mask E).mp he
  obtain ⟨hr, hb⟩ := g.valid e (hE hm)
  exact ⟨⟨hw, hr⟩, hw, hb⟩

open Classical in
theorem root_cover : Finset.univ.biUnion (fun bits ↦ g.mask E bits Set.univ) = E := by
  ext e
  simp

end FlagSites
end Flags
end Scenes

/-- A disjoint three-way screen of any original edge mask; red gets ties. -/
inductive Arm | red | blue | low deriving DecidableEq

section Screening
variable {L R : Type*} (Xh : Finset L) (Yh : Finset R) (E : Finset (L × R))

open Classical in
def armEdges : Arm → Finset (L × R)
  | .red => E.filter (fun e ↦ e.1 ∈ Xh)
  | .blue => E.filter (fun e ↦ e.1 ∉ Xh ∧ e.2 ∈ Yh)
  | .low => E.filter (fun e ↦ e.1 ∉ Xh ∧ e.2 ∉ Yh)

theorem mem_redEdges {e : L × R} : e ∈ armEdges Xh Yh E .red ↔ e ∈ E ∧ e.1 ∈ Xh := by
  classical exact Finset.mem_filter

theorem mem_blueEdges {e : L × R} : e ∈ armEdges Xh Yh E .blue ↔ e ∈ E ∧ e.1 ∉ Xh ∧ e.2 ∈ Yh := by
  classical exact Finset.mem_filter

theorem mem_lowEdges {e : L × R} : e ∈ armEdges Xh Yh E .low ↔ e ∈ E ∧ e.1 ∉ Xh ∧ e.2 ∉ Yh := by
  classical exact Finset.mem_filter

open Classical in
theorem arm_cover : armEdges Xh Yh E .red ∪ armEdges Xh Yh E .blue ∪ armEdges Xh Yh E .low = E := by
  ext e; simp only [armEdges, Finset.mem_union, Finset.mem_filter]; tauto

theorem arm_disjoint {i j : Arm} (h : i ≠ j) : Disjoint (armEdges Xh Yh E i) (armEdges Xh Yh E j) := by
  classical
  cases i <;> cases j <;> simp_all [armEdges, Finset.disjoint_left]

end Screening

section Input
open PolarForest32

abbrev BareInput (a b : ℕ) := TermInput RealCanon .witt a b 0 0

/-- The chart and flag sites are drawn just once for the entire input. -/
structure InputData {a b : ℕ} (i : BareInput a b) (m B : ℕ) where
  charts : Charts i.A.Q a
  labels : OnFinsets charts i.X i.Y
  bounds : ∀ bits W, Format W m → SceneBounds b B charts bits W

abbrev InputData.sites {a b m B : ℕ} {i : BareInput a b} (d : InputData i m B) := flagSites d.labels

/-- For a transverse/off-center singular input, construct the actual f778 atlas from
`Good` and `Admissible`. The format does not depend even on the ambient realization. -/
theorem uniform_input (a b m : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) : ∃ B : ℕ, ∀ i : BareInput a b,
    0 < finrank ℝ i.A.Q.radical → (∀ U ∈ i.X, ¬ U ≤ i.A.Q.radical.dualAnnihilator) →
    (∀ T ∈ i.Y, ¬ T ≤ i.A.Q.radical) → Nonempty (InputData i m B) := by
  obtain ⟨B, run⟩ := uniform_charts a b m (by omega)
  refine ⟨B, fun i hr hx hy ↦ ?_⟩
  obtain ⟨C, P⟩ := exists_of_good_witt i.A.Q ha hr i.hX i.hY i.hadm hx hy
  exact ⟨⟨C, P, run _ i.hdim C⟩⟩

open Classical in
/-- The actual singular chart sector of an arbitrary parent. No claim is made about
the price of the other radical sectors. No original carrier is renamed. -/
def residual {a b : ℕ} (i : BareInput a b) : BareInput a b :=
  { i with
    X := i.X.filter (fun U ↦ ¬ U ≤ i.A.Q.radical.dualAnnihilator)
    Y := i.Y.filter (fun T ↦ ¬ T ≤ i.A.Q.radical)
    hX := i.hX.mono (Finset.filter_subset ..)
    hY := i.hY.mono (Finset.filter_subset ..)
    hadm := ⟨i.hadm.1, Or.inr (fun _ h ↦ (Finset.mem_filter.mp h).2)⟩ }

theorem residual_flags {a b : ℕ} (i : BareInput a b) {e : Space (Dual ℝ i.A.V) × Space i.A.V} :
    e ∈ flags Annihilates (residual i).X (residual i).Y ↔ e ∈ flags Annihilates i.X i.Y ∧
      ¬ e.1 ≤ i.A.Q.radical.dualAnnihilator ∧ ¬ e.2 ≤ i.A.Q.radical := by
  classical
  change e ∈ flags Annihilates (i.X.filter (fun U ↦ ¬ U ≤ i.A.Q.radical.dualAnnihilator))
      (i.Y.filter (fun T ↦ ¬ T ≤ i.A.Q.radical)) ↔ _
  simp only [PolarClaims5.mem_flags, Finset.mem_filter]; tauto

theorem uniform_residual (a b m : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) : ∃ B : ℕ, ∀ i : BareInput a b,
    0 < finrank ℝ i.A.Q.radical → Nonempty (InputData (residual i) m B) := by
  classical
  obtain ⟨B, run⟩ := uniform_input a b m ha hab
  exact ⟨B, fun i hr ↦ run (residual i) hr (fun _ h ↦ (Finset.mem_filter.mp h).2) (fun _ h ↦ (Finset.mem_filter.mp h).2)⟩

theorem format_univ (σ : Type*) (m : ℕ) : Format (Set.univ : Set (σ → ℝ)) m :=
  ⟨∅, by simp, by simp, fun _ _ _ ↦ Iff.rfl⟩

theorem InputData.root {a b m B : ℕ} {i : BareInput a b} (d : InputData i m B) (bits : Bits) :
    SceneBounds b B d.charts bits Set.univ := d.bounds bits _ (format_univ _ _)

namespace InputData
variable {a b m B : ℕ} {i : BareInput a b} (d : InputData i m B)

/-- The actual scene screen at dimension `dim W`, including the original chart-site mask. -/
abbrev screen (bits : Bits) (W : Set (Tuple (finrank ℝ i.A.V - 2)))
    (E : Finset (Space (Dual ℝ i.A.V) × Space i.A.V)) (arm : Arm) :=
  armEdges (redMask d.labels bits W (redCut a b (dim W))) (blueMask d.labels bits W (blueCut a b (dim W)))
    (d.sites.mask E bits W) arm

/-- Ready-to-use low side: both real trace certificates and the *same* old site in
both traces. Only the caller's eligible mask is screened; no full rectangle is assumed. -/
theorem low_edge (bits : Bits) (W : Set (Tuple (finrank ℝ i.A.V - 2))) (hW : Format W m)
    (E : Finset (Space (Dual ℝ i.A.V) × Space i.A.V)) (hE : E ⊆ flags Annihilates i.X i.Y)
    {e : Space (Dual ℝ i.A.V) × Space i.A.V} (he : e ∈ d.screen bits W E .low) :
    LowTrace (redTrace d.charts bits W e.1) (redCut a b (dim W)) B ∧
    LowTrace (blueTrace d.charts bits W e.2) (blueCut a b (dim W)) B ∧
    d.sites.point e ∈ redTrace d.charts bits W e.1 ∧ d.sites.point e ∈ blueTrace d.charts bits W e.2 := by
  obtain ⟨hm, hr, hb⟩ := (mem_lowEdges ..).mp he
  obtain ⟨hx, hy, _⟩ := PolarClaims5.mem_flags.mp (hE ((d.sites.mem_mask E).mp hm).1)
  have s := d.bounds bits W hW
  exact ⟨s.red_off d.labels _ hx hr, s.blue_off d.labels _ hy hb, d.sites.mask_valid E hE hm⟩

theorem root_dim (i : BareInput a b) : dim (Set.univ : Set (Tuple (finrank ℝ i.A.V - 2))) = a+b-1 := by
  rw [dim_univ, Fintype.card_fin, i.hdim]; omega

/-- On the full witness space one can simply use the thresholds `b` and `a`. -/
theorem root_dims (bits : Bits) (hb : 1 ≤ b) :
    dim (redHigh (d.charts.M bits) Set.univ b) ≤ a+b-1 ∧
    dim (blueHigh (d.charts.M bits) Set.univ a) ≤ a+b-2 := by
  have s := d.root bits
  have ha := d.charts.ha
  have hH : 0 < a+b-1 := by omega
  have red : redCut a b (a+b-1) = b := by
    unfold redCut MatrixWallRank5.highCut
    rw [Nat.mul_div_cancel_left _ hH]; omega
  have blue : blueCut a b (a+b-1) = a := by
    unfold blueCut MatrixWallRank5.highCut
    rw [Nat.mul_div_cancel_left _ hH]; omega
  simpa only [red, blue] using s.proper _ s.wallDim le_rfl

end InputData
end Input
end Erdos1083.WittSingularHigh5
