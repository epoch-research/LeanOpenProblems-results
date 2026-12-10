import Submission.DustAdapter24
import Submission.StrictCore24
import Submission.LatticeColumns21
import Submission.OrdinaryRosterAPI29

/-! # From the actual numbered ordinary layout to minimal-quotient dust
`source` pulls a destination line name back with the INVERSE permutation.
`chart` uses the original ordinary slopes, intercepts, finite slabs and columns.
`exists_ordinary_dust` additionally accepts only a.e. ray transport: its one null
repair changes no reads on a Borel invariant conull set and no dust probabilities.
No projected span, rate, ray distinctness or ergodicity of the selected lift is
needed at this stage. -/
noncomputable section
namespace E101OrdinaryDust21
open Set Function Filter MeasureTheory Erdos101.Ordinary29 E101QuotChart24 E101Minimal24
open E101MaxFlat24 E101Kernel24 E101DustAdapter24
open scoped MatrixGroups E101Minimal24 Topology

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)

def source : E101Names24.Source Ω where
  T := (· +ᵥ ·)
  A x i := i ∈ O.layout.line x
  parent g x i := (O.lineMove.perm g x).symm i
  hT g := (O.preserving g).measurable
  hA := O.layout.hline
  hparent g i := by
    apply measurable_to_countable'
    intro j
    change MeasurableSet {x | (O.lineMove.perm g x).symm i ∈ ({j} : Set ℕ)}
    simp only [mem_singleton_iff, Equiv.symm_apply_eq]
    exact measurableSet_eq_fun measurable_const ((O.lineMove.joint j).comp (measurable_const.prodMk measurable_id))
  Tzero := zero_vadd _
  Tadd g h x := (add_vadd g h x).symm
  prior g x i hi := (O.lineMove.live g x _).mp (by simpa using hi)
  pzero x i _ := (O.lineMove.perm 0 x).symm_apply_eq.mpr (O.lineMove.zero x i).symm
  padd g h x i _ := by
    apply (O.lineMove.perm (g+h) x).injective
    rw [O.lineMove.add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def B : ℝ := max O.M 0

theorem integrable_slab (R : ℝ) : Integrable (fun x => ((O.layout.slab x R).card : ℝ)) μ := by
  obtain ⟨n, hn⟩ := exists_nat_ge R
  apply (O.finite_first n).mono_nonneg
    ((measurable_of_countable (fun s : Finset ℕ => (s.card : ℝ))).comp (O.layout.measurable_slab R)).aestronglyMeasurable
    (.of_forall fun _ => Nat.cast_nonneg _)
  exact .of_forall fun x => Nat.cast_le.mpr <| Finset.card_le_card (fun i hi =>
    (O.layout.mem_slab).mpr ⟨((O.layout.mem_slab).mp hi).1, ((O.layout.mem_slab).mp hi).2.trans hn⟩)

variable {K : Type*} [Field K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] {r : ℕ}
variable (C : Site → Ω → PGL(r,K)) (q : Ω → ℕ → Fin r → K)

/-- The old-to-new equation only constrains actual source names. -/
def MovesAt (x : Ω) : Prop := ∀ (g : Site) i, i ∈ O.layout.line x →
  RayMap (C g x) (q x i) (q (g +ᵥ x) (O.lineMove.perm g x i))

omit [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
/-- `rep` denotes the existing f21 section, not a multiplicative GL lift. -/
theorem movesAt_of_rep {x : Ω} (h : ∀ (g : Site) i, i ∈ O.layout.line x → ∃ c : Kˣ,
    q (g +ᵥ x) (O.lineMove.perm g x i) = (c : K) • (E101ArithmeticWork21.rep (C g x) • q x i)) :
    MovesAt O C q x := by
  intro g i hi
  obtain ⟨c,hc⟩ := h g i hi
  exact ⟨_, E101ArithmeticWork21.mk_rep _, c, c.ne_zero, hc⟩

variable (hC : ∀ g, Measurable (C g))
  (mulC : ∀ g h x, C (g+h) x = C g (h +ᵥ x) * C h x)
  (hq : ∀ i, Measurable (q · i))

/-- On strict data no rectification or change of coordinates whatsoever. -/
def chart (move : ∀ x, MovesAt O C q x) : Chart (source O) K r where
  C := C
  hC := hC
  cocycle := mulC
  q := q
  hq i W := (hq i) (W : Set (Fin r → K)).to_countable.measurableSet
  move g x i hi := by
    have hp := (source O).prior g x i hi
    simpa only [source, Equiv.apply_symm_apply] using move x g _ hp
  m := O.layout.m
  b := O.layout.b
  hm := O.layout.hm
  hb := O.layout.hb
  slope_shift g x i hi := by
    simpa only [source, Equiv.apply_symm_apply] using O.m_cov g x _ ((source O).prior g x i hi)
  intercept_shift g x i hi := by
    simpa only [source, Equiv.apply_symm_apply, show (lattice g).1 = (g.1 : ℝ) from rfl,
      show (lattice g).2 = (g.2 : ℝ) from rfl] using O.b_cov g x _ ((source O).prior g x i hi)
  B := B O
  Bnonneg := le_max_right ..
  bound x i hi := (O.bound x i hi).trans (le_max_left ..)
  clip R x := O.layout.slab x R
  hclip := O.layout.measurable_slab
  mem_clip _ _ _ := O.layout.mem_slab

/-- Bad set in original labels and projected readings, not completion dummies. -/
def rawBad (e : ℕ) (ε R : ℝ) : Set (Ω × Flat K (Fin r) e) := by
  classical exact {z | ∃ W : Submodule K (Fin e → K), W ≠ ⊤ ∧ ε * R ≤
    (((O.layout.slab z.1 R).filter (fun i => proj z.2 (q z.1 i) ≠ 0 ∧ proj z.2 (q z.1 i) ∈ W)).card : ℝ)}

include hC mulC hq in
theorem exists_strict_chart (move : ∀ᵐ x ∂μ, MovesAt O C q x) :
    ∃ D : Chart (source O) K r, D.C = C ∧ D.q =ᵐ[μ] q ∧
      D.clip = (fun R x => O.layout.slab x R) ∧ D.B = B O := by
  classical
  obtain ⟨G,hG,hmem,stable,good⟩ := E101Strict24.strict_core O.preserving
    (ae_of_all _ (zero_vadd _)) (fun g h => ae_of_all _ (fun x => (add_vadd g h x).symm)) move
  let q' (x : Ω) (i : ℕ) : Fin r → K := if x ∈ G then q x i else 0
  have hq' (i) : Measurable (q' · i) := (hq i).ite hG measurable_const
  have hmove (x) : MovesAt O C q' x := by
    intro g i hi
    by_cases hx : x ∈ G
    · simpa only [q', if_pos hx, if_pos (stable g hx)] using (good x hx).1 g i hi
    · have hout : g +ᵥ x ∉ G := fun h => hx (by simpa only [neg_vadd_vadd] using stable (-g) h)
      simp only [q',if_neg hx,if_neg hout]
      exact ⟨_, E101ArithmeticWork21.mk_rep _, 1, one_ne_zero, by simp⟩
  exact ⟨chart O C q' hC mulC hq' hmove, rfl, hmem.mono (fun x hx => funext fun i => if_pos hx),rfl,rfl⟩

include hC mulC hq in
/-- The same minimal η has dust on ordinary slabs. No no-flat hypothesis, UI,
or independent choice of suspension is hidden in this interface. -/
theorem exists_ordinary_dust [Nonempty (Fin r)]
    (he : JointErgodic μ (fun (g : Site) (x : Ω) => g +ᵥ x)) (move : ∀ᵐ x ∂μ, MovesAt O C q x) :
    ∃ (D : Chart (source O) K r) (e : ℕ) (_ : 0 < e) (η : ProbabilityMeasure (Ω × Flat K (Fin r) e)),
      D.C = C ∧ D.q =ᵐ[μ] q ∧ D.clip = (fun R x => O.layout.slab x R) ∧
      IsLift μ (qStep (source O).T C e) η ∧ NoFlat (source O).T C μ e ∧
      E101Flat.Glue.NoStationaryFlat (D.quotient e).roster (susLaw (η : Measure _)) ∧
      ∀ ε > (0 : ℝ), Tendsto (fun R : ℝ => (η : Measure _).real (rawBad O q e ε R)) atTop (𝓝 0) := by
  classical
  obtain ⟨D,hDC,hDq,hslab,hB⟩ := exists_strict_chart O C q hC mulC hq move
  have hint : Integrable (fun x => ((D.clip (1+(D.B+1)) x).card : ℝ)) μ := by
    simpa only [hslab] using integrable_slab O (1+(D.B+1))
  obtain ⟨e,he',η,hl,hn,hns,hdust⟩ := D.exists_quotient_dust μ he O.preserving hint
  have hπ : MeasurePreserving (fun z : Ω × Flat K (Fin r) e => z.1) (η : Measure (Ω × Flat K (Fin r) e)) μ := ⟨measurable_fst,hl.2.1⟩
  refine ⟨D,e,he',η,hDC,hDq,hslab,hDC ▸ hl,hDC ▸ hn,hns,fun ε hε => ?_⟩
  apply (hdust ε hε).congr
  intro R
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hπ.quasiMeasurePreserving.ae hDq] with z hz
  apply propext
  change (∃ W : Submodule K (Fin e → K), W ≠ ⊤ ∧ ε*R ≤
    (((D.clip R z.1).filter (fun i => proj z.2 (D.q z.1 i) ≠ 0 ∧ proj z.2 (D.q z.1 i) ∈ W)).card : ℝ)) ↔ _
  rw [hslab, hz]
  rfl

end E101OrdinaryDust21
