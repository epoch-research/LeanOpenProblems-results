import Submission.Proof.Work.BareEndpointRank
import Submission.Proof.Work.WCutGate14

/-!
# Uniform real sign formats for the bare node supports

A node stores just a natural number `fmt` and `Fmt S fmt` for its support(s).
`rootFmt`, `projFmt`, and `jointFmt` are choices of uniform bounds from the real
QE API, **not** maxima over a particular finite instance. All geometry here is
in the original normalized marker / matrix coordinates of `BareRankGlue`.
-/

noncomputable section
namespace Erdos1083.BareFmt27
open RQE RealRank BareRankGlue BareFormat8

/-- At most `fmt` real sign tests, each of total degree at most `fmt`, with
arbitrary accepted sign patterns. No coefficient field on the node. -/
abbrev Fmt {σ : Type*} (S : Set (σ → ℝ)) (fmt : ℕ) : Prop := HasFormat (RingHom.id ℝ) S fmt

variable {σ : Type*} {S : Set (σ → ℝ)} {b c : ℕ}

theorem Fmt.mono (hS : Fmt S b) (h : b ≤ c) : Fmt S c := by
  obtain ⟨T,hT⟩ := hS
  exact ⟨T,hT.card_le.trans h, fun p hp => (hT.degree_le p hp).trans h, hT.controls⟩

/-- Recover a whole-set format from the identity projection. -/
theorem format_of_proj [Finite σ] {K : Type*} [Field K] [Algebra K ℝ]
    (H : BoundedProjectionDicts K S b) : HasFormat (algebraMap K ℝ) S b := by
  have h := H.embedding (Function.Embedding.refl σ)
  change BoundedDict K (id '' S) b b at h
  exact hasFormat_iff_boundedDict.mpr (by simpa only [Set.image_id] using h)

/-- The integer universal family is also a convenient transport of the dictionary's
coefficients to `ℝ`, with no change to its size or degree. -/
theorem fmt_of_field [Finite σ] {K : Type*} [Field K] [Algebra K ℝ]
    (hS : HasFormat (algebraMap K ℝ) S b) : Fmt S b := by
  obtain ⟨a,ha⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  exact (hasFormat_iff_exists_code _ _ _).mpr ⟨algebraMap K ℝ ∘ a,ha⟩

/-- Uniform projection budget over a real subfield (or `ℝ`). -/
def projFmt (σ : Type*) [Finite σ] (b : ℕ) : ℕ := (uniform_format_projectDicts.{0} σ b).choose

theorem proj_dicts [Finite σ] {K : Type} [Field K] [Algebra K ℝ]
    (hS : HasFormat (algebraMap K ℝ) S b) : BoundedProjectionDicts K S (projFmt σ b) :=
  (uniform_format_projectDicts.{0} σ b).choose_spec K S hS

theorem Fmt.projections [Finite σ] (hS : Fmt S b) : BoundedProjectionDicts ℝ S (projFmt σ b) :=
  proj_dicts hS

/-- The finset-typed vanishing relation used, e.g., by `Terminal.relations_of_rank_zero`.
No dictionary or elimination premise on the projection. -/
theorem subsetRelation [Finite σ] {K : Type} [Field K] [Algebra K ℝ]
    (hS : HasFormat (algebraMap K ℝ) S b) (I : Finset σ) (hi : interior (project ((↑) : I → σ) S) = ∅) :
    ∃ p : MvPolynomial I K, p ≠ 0 ∧ p.totalDegree ≤ projFmt σ b * projFmt σ b ∧
      ∀ x ∈ project ((↑) : I → σ) S, MvPolynomial.eval₂ (algebraMap K ℝ) x p = 0 := by
  obtain ⟨_,hT,hc,hd⟩ := proj_dicts hS I
  obtain ⟨p,hp,hD,he⟩ := vanisher hT (Set.not_nonempty_iff_eq_empty.mpr hi) hd
  exact ⟨p,hp,hD.trans (Nat.mul_le_mul_right _ hc),he⟩

/-- A single budget for cone and both normalized endpoint roots. -/
def rootFmt (ι : Type*) [Fintype ι] := (uniform_base_format.{0} ι).choose

theorem fmt_simpleCone (ι : Type*) [Fintype ι] : Fmt (simpleCone ι) (rootFmt ι) :=
  ((uniform_base_format.{0} ι).choose_spec ℝ (RingHom.id ℝ)).1

theorem fmt_normalized (ι : Type*) [Fintype ι] : Fmt (normalizedSet ι) (rootFmt ι) :=
  ((uniform_base_format.{0} ι).choose_spec ℝ (RingHom.id ℝ)).2.1

/-- Budget for *projected* bare joint tests, at every parameter and threshold. -/
def jointFmt (ι : Type*) [Fintype ι] (b : ℕ) := (uniform_end_witness.{0} ι b).choose

variable {ι : Type*} [Fintype ι] {V : Set (Label ι → ℝ)} {W : Set (Witness ι → ℝ)}

abbrev traceAt (W : Set (Witness ι → ℝ)) (q : Label ι → ℝ) :=
  Trace W (q ∘ Sum.inl) (q ∘ Sum.inr)

abbrev neighbor (V : Set (Label ι → ℝ)) (q : Label ι → ℝ) : Set (Label ι → ℝ) :=
  {y ∈ V | BarePolarWitness.eval q y = 0}

/-- High and low always mean relative to f456's normalization (on *either* pivot).
The low locus is formed **before** projecting. -/
abbrev lowAt (W : Set (Witness ι → ℝ)) (k : ℕ) := normalizedSet ι \ highLabelsAt W k

abbrev endHighAt (V : Set (Label ι → ℝ)) (k : ℕ) := normalizedSet ι ∩ rankMask (jointEnd V) k
abbrev endLowAt (V : Set (Label ι → ℝ)) (k : ℕ) := normalizedSet ι \ rankMask (jointEnd V) k

theorem witness_bounds {K : Type} [Field K] [Algebra K ℝ] (hW : HasFormat (algebraMap K ℝ) W b) :
    JointBounds K (normalizedSet ι) (jointWitness W) (jointFmt ι b) :=
  (((uniform_end_witness.{0} ι b).choose_spec K).2 W hW).1

theorem common_bounds {K : Type} [Field K] [Algebra K ℝ] (hW : HasFormat (algebraMap K ℝ) W b) :
    JointBounds K (endPairs ι) (commonWitness W) (jointFmt ι b) :=
  (((uniform_end_witness.{0} ι b).choose_spec K).2 W hW).2

theorem end_bounds {K : Type} [Field K] [Algebra K ℝ] (hV : HasFormat (algebraMap K ℝ) V b) :
    JointBounds K (normalizedSet ι) (jointEnd V) (jointFmt ι b) :=
  ((uniform_end_witness.{0} ι b).choose_spec K).1 V hV

/-- The same field, using the caller's literal high and normalized low predicates. -/
theorem label_dicts {K : Type} [Field K] [Algebra K ℝ] (hW : HasFormat (algebraMap K ℝ) W b) (k : ℕ) :
    BoundedProjectionDicts K (highLabelsAt W k) (jointFmt ι b) ∧
      BoundedProjectionDicts K (lowAt W k) (jointFmt ι b) := by
  rw [lowAt, ← low_eq W k]
  exact ⟨(witness_bounds hW).high k,(witness_bounds hW).low k⟩

theorem Fmt.joint_witness (hW : Fmt W b) : Fmt (jointWitness W) (jointFmt ι b) :=
  format_of_proj (witness_bounds (K := ℝ) hW).joint

theorem Fmt.common_witness (hW : Fmt W b) : Fmt (commonWitness W) (jointFmt ι b) :=
  format_of_proj (common_bounds (K := ℝ) hW).joint

theorem Fmt.joint_end (hV : Fmt V b) : Fmt (jointEnd V) (jointFmt ι b) :=
  format_of_proj (end_bounds (K := ℝ) hV).joint

theorem Fmt.trace (hW : Fmt W b) (q : Label ι → ℝ) : Fmt (traceAt W q) (jointFmt ι b) :=
  format_of_proj ((witness_bounds (K := ℝ) hW).fieldFiber q)

theorem Fmt.neighbor (hV : Fmt V b) (q : Label ι → ℝ) : Fmt (neighbor V q) (jointFmt ι b) :=
  format_of_proj ((end_bounds (K := ℝ) hV).fieldFiber q)

theorem Fmt.high (hW : Fmt W b) (k : ℕ) : Fmt (highLabelsAt W k) (jointFmt ι b) :=
  format_of_proj (label_dicts (K := ℝ) hW k).1

theorem Fmt.low (hW : Fmt W b) (k : ℕ) : Fmt (lowAt W k) (jointFmt ι b) :=
  format_of_proj (label_dicts (K := ℝ) hW k).2

theorem Fmt.endHigh (hV : Fmt V b) (k : ℕ) : Fmt (endHighAt V k) (jointFmt ι b) :=
  format_of_proj ((end_bounds (K := ℝ) hV).high k)

theorem Fmt.endLow (hV : Fmt V b) (k : ℕ) : Fmt (endLowAt V k) (jointFmt ι b) :=
  format_of_proj ((end_bounds (K := ℝ) hV).low k)

section Families
/- These are literal integer-coefficient QE families, not existential choices of a
new formula after looking at a wall or opposite marker. -/
variable (ι : Type*) [Fintype ι] (b k : ℕ)

abbrev traceFamily := operatorFamily (universal (Witness ι) b) (jointWitness (ι := ι))
abbrev endFamily := operatorFamily (universal (Label ι) b) (jointEnd (ι := ι))
abbrev highFamily := operatorFamily (universal (Witness ι) b) (fun W => highLabelsAt W k)
abbrev lowFamily := operatorFamily (universal (Witness ι) b) (fun W => lowAt W k)

theorem traceFamily_sa : Semialgebraic (Int.castRingHom ℝ) (traceFamily ι b) :=
  onWall_family (incidence_sa _ ι) b

theorem endFamily_sa : Semialgebraic (Int.castRingHom ℝ) (endFamily ι b) :=
  onWall_family (evalZero_sa _ ι) b

theorem highFamily_sa : Semialgebraic (Int.castRingHom ℝ) (highFamily ι b k) :=
  ((normalized_sa _ ι).reindex _ Sum.inr).and _ ((traceFamily_sa ι b).rankMaskFamily _ k)

theorem lowFamily_sa : Semialgebraic (Int.castRingHom ℝ) (lowFamily ι b k) :=
  ((normalized_sa _ ι).reindex _ Sum.inr).and _ ((highFamily_sa ι b k).not _)

/-- One code for the given support, all actual traces, and all high and low thresholds,
including the nontrivial empty-tuple test at zero. -/
theorem realize_witness {W : Set (Witness ι → ℝ)} (hW : Fmt W b) :
    ∃ a : Slots (Witness ι) b → ℝ, fiberSet (universal (Witness ι) b) a = W ∧
      (∀ q, fiberSet (fiberSet (traceFamily ι b) a) q = traceAt W q) ∧
      ∀ t, fiberSet (highFamily ι b t) a = highLabelsAt W t ∧
        fiberSet (lowFamily ι b t) a = lowAt W t := by
  obtain ⟨a,rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hW
  exact ⟨a,rfl,fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem realize_end {V : Set (Label ι → ℝ)} (hV : Fmt V b) :
    ∃ a : Slots (Label ι) b → ℝ, fiberSet (universal (Label ι) b) a = V ∧
      ∀ q, fiberSet (fiberSet (endFamily ι b) a) q = neighbor V q := by
  obtain ⟨a,rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hV
  exact ⟨a,rfl,fun _ => rfl⟩

end Families

/- ## Common coefficient models

The field can depend on the real input dictionaries. It does **not** depend on
which coordinate projection, sign threshold, or vanisher will be requested.
Adjoin a countable list of real parameters when all of its specializations are
wanted over that very same field, rather than over the individual `PointField`s.
-/

/-- A same-format definition over `K` plus uniformly bounded dictionaries on its
actual projections. The numeric budgets are independent of `K` and `S`. -/
structure Model (K : Type) [Field K] [Algebra K ℝ] {τ : Type*} [Finite τ]
    (S : Set (τ → ℝ)) (b : ℕ) : Prop where
  format : HasFormat (algebraMap K ℝ) S b
  dicts : BoundedProjectionDicts K S (projFmt τ b)

theorem Fmt.model [Finite σ] (hS : Fmt S b) :
    ∃ L : IntermediateField ℚ ℝ, Countable L ∧ Model L S b := by
  obtain ⟨L,hL,hS'⟩ := hS.exists_countable_model ℚ
  exact ⟨L,hL,hS',proj_dicts hS'⟩

/-- Simultaneous models of *any countable list* of supports, with possibly different
coordinate spaces and formats. The input supports and optional real parameters are
allowed to vary. No uniform field for uncountably many arbitrary real coefficients
is asserted. One may take the old countable field to be `ℚ`. -/
theorem common_models (K : Type*) [Field K] [Algebra K ℝ] [Countable K]
    {I ρ : Type*} [Countable I] [Countable ρ] {τ : I → Type*} [∀ i, Finite (τ i)]
    {S : (i : I) → Set (τ i → ℝ)} {n : I → ℕ} (hS : ∀ i, Fmt (S i) (n i)) (params : ρ → ℝ) :
    ∃ L : IntermediateField K ℝ, Countable L ∧ (∀ i, params i ∈ L) ∧ ∀ i, Model L (S i) (n i) := by
  choose a ha using fun i => (hasFormat_iff_exists_code _ _ _).mp (hS i)
  let t : (ρ ⊕ (Σ i, Slots (τ i) (n i))) → ℝ := Sum.elim params (fun u => a u.1 u.2)
  let L := PointField K t
  have hm (j) : t j ∈ L := IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  refine ⟨L,countable_pointField t,fun i => hm (.inl i),fun i => ?_⟩
  have h : HasFormat (algebraMap L ℝ) (S i) (n i) := (hasFormat_iff_exists_code _ _ _).mpr
    ⟨fun j => (⟨a i j, hm (.inr ⟨i,j⟩)⟩ : L), ha i⟩
  exact ⟨h,proj_dicts h⟩

/-- A ready-to-use common base for a witness support, both original endpoint
supports and all specified real coefficients. For example, `params` can enumerate
the coordinates of every marker in a finite parent and of both new wall polynomials. -/
theorem node_model {ρ : Type*} [Countable ρ] {X Y : Set (Label ι → ℝ)}
    (hW : Fmt W b) (hX : Fmt X b) (hY : Fmt Y b) (params : ρ → ℝ) :
    ∃ L : IntermediateField ℚ ℝ, Countable L ∧ (∀ r, params r ∈ L) ∧
      Model L W b ∧ Model L X b ∧ Model L Y b := by
  let τ : Option Bool → Type _ := fun | none => Witness ι | some _ => Label ι
  let (i : Option Bool) : Finite (τ i) := by cases i <;> dsimp [τ] <;> infer_instance
  let T : (i : Option Bool) → Set (τ i → ℝ) := fun | none => W | some false => X | some true => Y
  have h (i : Option Bool) : Fmt (T i) b := by
    rcases i with _ | u
    · exact hW
    · cases u <;> first | exact hX | exact hY
  obtain ⟨L,hL,hp,H⟩ := common_models ℚ h params
  exact ⟨L,hL,hp,H none,H (some false),H (some true)⟩

/-- Query coordinates lying in `L` need no per-query enlargement. -/
theorem trace_dicts_over {K : Type*} [Field K] [Algebra K ℝ] {L : IntermediateField K ℝ}
    (hW : HasFormat (algebraMap L ℝ) W b) {q : Label ι → ℝ} (hq : ∀ i, q i ∈ L) :
    BoundedProjectionDicts L (traceAt W q) (jointFmt ι b) :=
  (witness_bounds hW).fieldFiber (fun j => ⟨q j, hq j⟩)

theorem neighbor_dicts_over {K : Type*} [Field K] [Algebra K ℝ] {L : IntermediateField K ℝ}
    (hV : HasFormat (algebraMap L ℝ) V b) {q : Label ι → ℝ} (hq : ∀ i, q i ∈ L) :
    BoundedProjectionDicts L (neighbor V q) (jointFmt ι b) :=
  (end_bounds hV).fieldFiber (fun j => ⟨q j, hq j⟩)

/-- In particular **one countable field** gives all the projected high/low and joint
dictionaries, and the trace dictionaries for every requested label in a countable
query list. For labels not on the list use `.realFiber` over `PointField L q`. -/
theorem Fmt.witness_model (hW : Fmt W b) {ρ : Type*} [Countable ρ] (q : ρ → Label ι → ℝ) :
    ∃ L : IntermediateField ℚ ℝ, Countable L ∧ Model L W b ∧
      JointBounds L (normalizedSet ι) (jointWitness W) (jointFmt ι b) ∧
      (∀ r j, q r j ∈ L) ∧ ∀ r, BoundedProjectionDicts L (traceAt W (q r)) (jointFmt ι b) := by
  obtain ⟨L,hL,hq,H⟩ := common_models ℚ (τ := fun _ : Unit => Witness ι)
    (fun _ : Unit => hW) (fun x : ρ × Label ι => q x.1 x.2)
  exact ⟨L,hL,H (),witness_bounds (H ()).format,fun r j => hq (r,j),
    fun r => trace_dicts_over (H ()).format (fun j => hq (r,j))⟩

/- ## Dimensions and vanishing relations for the actual fibers -/

/-- A product of at most `jointFmt` tests of degree at most `jointFmt`. -/
def relDeg (ι : Type*) [Fintype ι] (b : ℕ) := jointFmt ι b * jointFmt ι b

theorem trace_relations {K : Type} [Field K] [Algebra K ℝ] (hW : HasFormat (algebraMap K ℝ) W b)
    (q : Label ι → ℝ) (t : ℕ) : RelationsAt (PointField K q) (traceAt W q) t (relDeg ι b) :=
  relations_of_dicts fun f => ((witness_bounds hW).realFiber q).embedding f

theorem end_relations {K : Type} [Field K] [Algebra K ℝ] (hV : HasFormat (algebraMap K ℝ) V b)
    (q : Label ι → ℝ) (t : ℕ) : RelationsAt (PointField K q) (neighbor V q) t (relDeg ι b) :=
  relations_of_dicts fun f => ((end_bounds hV).realFiber q).embedding f

/-- A `k`-slot vanisher over the field generated by the arbitrary real label. This
remains true for `k=0`; the empty trace is then cut out by a nonzero constant. -/
theorem low_relation {K : Type} [Field K] [Algebra K ℝ] (hW : HasFormat (algebraMap K ℝ) W b)
    {k : ℕ} {q : Label ι → ℝ} (hl : q ∈ lowAt W k) (f : Fin k ↪ Witness ι) :
    ∃ p : MvPolynomial (Fin k) (PointField K q), p ≠ 0 ∧ p.totalDegree ≤ relDeg ι b ∧
      ∀ m ∈ traceAt W q, MvPolynomial.aeval (m ∘ f) p = 0 := by
  have he : SkewWall.projectCoords (q ∘ Sum.inl) (q ∘ Sum.inr) = q := by funext i; cases i <;> rfl
  exact low_threshold_relation hl.1 (he.symm ▸ hl.2) (trace_relations hW q k) f

/-- No countability, irreducibility, or dimension premise on `W` itself. The
threshold may be based on an upper bound `z`, not just the exact dimension. -/
theorem Fmt.dim_highAt (hW : Fmt W b) (hn : 3 ≤ Fintype.card ι) {z : ℕ} (hz : dim W ≤ z) :
    dim (highLabelsAt W (halfUp z)) ≤ 2*Fintype.card ι-4 := by
  obtain ⟨L,hL,H⟩ := hW.model
  let : Countable L := hL
  exact dim_le_of_rank (high_rank hn H.dicts.projectionDicts hz)

theorem Fmt.dim_high (hW : Fmt W b) (hn : 3 ≤ Fintype.card ι) :
    dim (highLabels W) ≤ 2*Fintype.card ι-4 := Fmt.dim_highAt hW hn le_rfl

theorem Fmt.highWall (hW : Fmt W b) (hn : 3 ≤ Fintype.card ι) :
    WallDep (highLabels W) (2*Fintype.card ι-4) (relDeg ι b) := by
  obtain ⟨L,hL,H⟩ := hW.model
  let : Countable L := hL
  exact high_wallDep hn H.dicts.projectionDicts
    (relations_of_dicts fun f => ((witness_bounds H.format).high (halfUp (dim W))).embedding f)

/-- The per-label **whole** trace, so `WallDep.of_subset_project` applies to any
actual projected sample. The degree is fixed before the support, label or threshold. -/
theorem Fmt.lowWallAt (hW : Fmt W b) {q : Label ι → ℝ} {k j : ℕ} (h : q ∈ lowAt W k) (hj : k ≤ j+1) :
    WallDep (traceAt W q) j (relDeg ι b) :=
  wallDep_of_not_hasOpen (fun ho => h.2 ⟨h.1,ho⟩) hj (trace_relations (K := ℝ) hW q _)

theorem Fmt.lowWall (hW : Fmt W b) {q : Label ι → ℝ} (h : q ∈ normalizedSet ι \ highLabels W) :
    WallDep (traceAt W q) (halfUp (dim W)-1) (relDeg ι b) := hW.lowWallAt h (by omega)

/-- For endpoints the format alone says nothing about properness on a reducible
support. This accepts a true rank gate on the neighbor, not merely `q ≠ 0`. -/
theorem Fmt.endWallAt (hV : Fmt V b) {q : Label ι → ℝ} {k j : ℕ}
    (h : ¬ HasOpen (BareFmt27.neighbor V q) k) (hj : k ≤ j+1) : WallDep (BareFmt27.neighbor V q) j (relDeg ι b) :=
  wallDep_of_not_hasOpen h hj (end_relations (K := ℝ) hV q _)

/-- Any format-bounded support with an actual dimension bound. -/
theorem Fmt.wallDep [Fintype σ] (hS : Fmt S b) {j : ℕ} (hd : dim S ≤ j) :
    WallDep S j (projFmt σ b * projFmt σ b) :=
  wallDep_of_not_hasOpen (fun ho => (Nat.not_succ_le_self j) (ho.le_dim.trans hd)) le_rfl
    (relations_of_dicts fun f => hS.projections.embedding f)

/- ## Boolean masks and projected polynomial wall children -/

theorem Fmt.compl (hS : Fmt S b) : Fmt Sᶜ b := by
  obtain ⟨T,hT⟩ := hS
  exact ⟨T,hT.card_le,hT.degree_le,fun x y m => (hT.controls x y m).not⟩

theorem Fmt.inter {T : Set (σ → ℝ)} (hS : Fmt S b) (hT : Fmt T c) : Fmt (S ∩ T) (b+c) := by
  classical
  obtain ⟨U,hU⟩ := hS
  obtain ⟨V,hV⟩ := hT
  refine ⟨U ∪ V,(Finset.card_union_le ..).trans (Nat.add_le_add hU.card_le hV.card_le),?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hU.degree_le p hp).trans (Nat.le_add_right ..)
    · exact (hV.degree_le p hp).trans (Nat.le_add_left ..)
  · intro x y hm
    exact and_congr (hU.controls x y fun p hp => hm p (Finset.mem_union_left _ hp))
      (hV.controls x y fun p hp => hm p (Finset.mem_union_right _ hp))

theorem Fmt.diff {T : Set (σ → ℝ)} (hS : Fmt S b) (hT : Fmt T c) : Fmt (S \ T) (b+c) :=
  hS.inter hT.compl

/-- Adding one projected real wall test raises the cardinal bound by at most one
and does not raise the degree above the larger of the old and new degree. -/
def wallFmt (b D : ℕ) := max (b+1) D

theorem Fmt.gate (hS : Fmt S b) (J : Finset σ) (p : HamCut.Partition.Poly J.card)
    {D : ℕ} (hd : p.totalDegree ≤ D) : Fmt (WitnessCut14.Gate.child S J p) (wallFmt b D) := by
  obtain ⟨T,hT,hc,ht⟩ := (hasFormat_iff_boundedDict (K := ℝ)).mp hS
  obtain ⟨U,hU,hc',ht'⟩ := WitnessCut14.Gate.child_dictionary hT ht J p
  apply (hasFormat_iff_boundedDict (K := ℝ)).mpr
  exact ⟨U,hU,hc'.trans ((Nat.add_le_add_right hc 1).trans (le_max_left ..)),
    fun v hv => (ht' v hv).trans (max_le ((Nat.le_succ b).trans (le_max_left ..)) (hd.trans (le_max_right ..)))⟩

/-- The *same* child has the promised format and strict active-list progress. Works
on matrix coordinates or original normalized markers, without recharting either. -/
theorem Fmt.gate_progress [Fintype σ] (hS : Fmt S b) {J : Finset σ} (hJ : J ∈ active S)
    {p : HamCut.Partition.Poly J.card} (hp : p ≠ 0) {D : ℕ} (hd : p.totalDegree ≤ D) :
    Fmt (WitnessCut14.Gate.child S J p) (wallFmt b D) ∧
      (active (WitnessCut14.Gate.child S J p)).card < (active S).card :=
  ⟨hS.gate J p hd,WitnessCut14.Gate.progress hJ hp⟩

/-- At most `t` projected polynomial tests, with any selection of their sign
patterns (strict ordinary sign cells, complements, zero walls, etc.). Repeated
coordinate slots and identically zero tests do not cause degree growth. -/
theorem Fmt.signMask (hS : Fmt S b) {τ : Type*} (e : τ → σ) {t D : ℕ}
    (P : Fin t → MvPolynomial τ ℝ) (hd : ∀ i, (P i).totalDegree ≤ D)
    (accept : (Fin t → SignType) → Prop) :
    Fmt {x ∈ S | accept (fun i => SignType.sign (MvPolynomial.eval (x ∘ e) (P i)))} (max (b+t) D) := by
  classical
  obtain ⟨T,hT⟩ := hS
  let F (i : Fin t) := MvPolynomial.rename e (P i)
  let U := Finset.univ.image F
  have hc : U.card ≤ t := by simpa only [Finset.card_univ,Fintype.card_fin] using
    (Finset.card_image_le (s := Finset.univ) (f := F))
  refine ⟨T ∪ U,(Finset.card_union_le ..).trans ((Nat.add_le_add hT.card_le hc).trans (le_max_left ..)),?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT.degree_le p h).trans ((Nat.le_add_right ..).trans (le_max_left ..))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (MvPolynomial.totalDegree_rename_le ..).trans ((hd i).trans (le_max_right ..))
  · intro x y m
    have eqn : (fun i => SignType.sign (MvPolynomial.eval (x ∘ e) (P i))) =
        (fun i => SignType.sign (MvPolynomial.eval (y ∘ e) (P i))) := by
      funext i
      have hh := m (F i) (Finset.mem_union_right _ (Finset.mem_image_of_mem F (Finset.mem_univ i)))
      change SignType.sign (MvPolynomial.eval x (MvPolynomial.rename e (P i))) =
        SignType.sign (MvPolynomial.eval y (MvPolynomial.rename e (P i))) at hh
      simpa only [MvPolynomial.eval_rename] using hh
    exact and_congr (hT.controls x y (fun p hp => m p (Finset.mem_union_left _ hp))) (eqn ▸ Iff.rfl)

/-- A single next-node format through one high/low split (or inherited shore, or
fresh normalized shore), followed optionally by a projected wall of degree `≤ D`. -/
def splitFmt (ι : Type*) [Fintype ι] (b : ℕ) := max (rootFmt ι) (b + jointFmt ι b)

def nextFmt (ι : Type*) [Fintype ι] (b D : ℕ) := wallFmt (splitFmt ι b) D

theorem Fmt.inherit (hS : Fmt S b) (ι : Type*) [Fintype ι] : Fmt S (splitFmt ι b) :=
  hS.mono ((Nat.le_add_right ..).trans (le_max_right ..))

theorem normalized_splitFmt (ι : Type*) [Fintype ι] (b : ℕ) : Fmt (normalizedSet ι) (splitFmt ι b) :=
  (fmt_normalized ι).mono (le_max_left ..)

theorem Fmt.high_part (hV : Fmt V b) (hW : Fmt W b) (k : ℕ) : Fmt (V ∩ highLabelsAt W k) (splitFmt ι b) :=
  (hV.inter (hW.high k)).mono (le_max_right ..)

theorem Fmt.low_part (hV : Fmt V b) (hW : Fmt W b) (k : ℕ) : Fmt (V ∩ lowAt W k) (splitFmt ι b) :=
  (hV.inter (hW.low k)).mono (le_max_right ..)

theorem Fmt.uncut {D : ℕ} (hS : Fmt S b) : Fmt S (wallFmt b D) :=
  hS.mono ((Nat.le_succ _).trans (le_max_left ..))

end Erdos1083.BareFmt27
