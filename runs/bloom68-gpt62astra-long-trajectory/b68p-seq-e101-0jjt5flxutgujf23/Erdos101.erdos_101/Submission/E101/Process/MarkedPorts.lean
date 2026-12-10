import Submission.E101.Process.Mask
import Submission.E101.Process.MarkedMarginal

/-! # Retaining one deterministic tuple of speed ports

A positive-gap drawing admits a positive-intensity, equivariant whole-row
mask for which *fixed*, pairwise disjoint rational closed intervals contain
the four speeds. The carrier types themselves are transverse, including
padding values. No conditioning of the ergodic base law is involved.
-/
namespace E101.Process
open MeasureTheory Stationary Set Filter
open scoped Classical ENNReal
noncomputable section

/-- Four nonempty ordered rational windows, clipped to the speed cap. -/
@[ext] structure SpeedPorts where
  lo : Role → ℚ
  hi : Role → ℚ
  lower : ∀ k, -1 ≤ (lo k : ℝ)
  ordered : ∀ k, (lo k : ℝ) ≤ hi k
  upper : ∀ k, (hi k : ℝ) ≤ 1
  apart : ∀ i j, i < j → (hi i : ℝ) < lo j

namespace SpeedPorts
instance : Countable SpeedPorts :=
  (show Function.Injective (fun P : SpeedPorts => (P.lo,P.hi)) from
    fun _ _ h => SpeedPorts.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

variable (P : SpeedPorts)

def window (k : Role) : Set ℝ := Icc (P.lo k : ℝ) (P.hi k : ℝ)

/-- Compact standard Borel speed marks with a deterministic default, even
when no live flag of a sample uses this role. -/
abbrev Carrier (k : Role) := ↥(Icc (P.lo k : ℝ) (P.hi k : ℝ))

instance (k : Role) : Inhabited (P.Carrier k) := ⟨⟨P.lo k,le_rfl,P.ordered k⟩⟩

theorem disjoint_window (i j : Role) (h : i < j) : Disjoint (P.window i) (P.window j) :=
  Set.disjoint_left.mpr fun _ hi hj => ((P.apart i j h).trans_le hj.1).not_ge hi.2

theorem exists_cover {u : Role → ℝ} {gap : ℝ} (hg : 0 < gap) (cap : ∀ k, u k ∈ Icc (-1:ℝ) 1)
    (sep : ∀ i j, i < j → u i + gap ≤ u j) : ∃ P : SpeedPorts, ∀ k, u k ∈ P.window k := by
  choose l h₁ h₂ using fun k => exists_rat_btwn (show u k - gap/3 < u k by linarith)
  choose t h₃ h₄ using fun k => exists_rat_btwn (show u k < u k + gap/3 by linarith)
  let lo (k : Role) := max (-1:ℚ) (l k)
  let hi (k : Role) := min (1:ℚ) (t k)
  have low k : (lo k : ℝ) ≤ u k := by dsimp [lo]; push_cast; exact max_le (cap k).1 (h₂ k).le
  have high k : u k ≤ (hi k : ℝ) := by dsimp [hi]; push_cast; exact le_min (cap k).2 (h₃ k).le
  refine ⟨⟨lo,hi,fun k => ?_,fun k => (low k).trans (high k),fun k => ?_,fun i j hij => ?_⟩,
    fun k => ⟨low k,high k⟩⟩
  · dsimp [lo]; push_cast; exact le_max_left _ _
  · dsimp [hi]; push_cast; exact min_le_left _ _
  · dsimp [lo,hi]; push_cast
    exact (min_le_right _ _).trans_lt ((show (t i : ℝ) < l j by linarith [sep i j hij,h₄ i,h₁ j]).trans_le (le_max_right _ _))

/-- The bit observes the *entire* tuple at one live cell. -/
def accepts (x : Code) (p : Cell) : Prop := x.live p = true ∧ ∀ k, x.vel (p,k) ∈ P.window k

def bits (x : Code) : Keep.Bits := fun p => if P.accepts x p then true else false

@[simp] theorem bits_true (x : Code) (p : Cell) : P.bits x p = true ↔ P.accepts x p := by simp [bits]

theorem measurableSet_accepts (p : Cell) : MeasurableSet {x | P.accepts x p} := by
  change MeasurableSet (liveEvent id p ∩ {x : Code | ∀ k, x.vel (p,k) ∈ P.window k})
  rw [ofPred_forall]; exact (measurableSet_liveEvent measurable_id p).inter
    (.iInter fun k => measurableSet_Icc.preimage (Code.measurable_vel (p,k)))

@[fun_prop] theorem measurable_bits : Measurable P.bits := measurable_pi_lambda _ fun p =>
  Measurable.ite (P.measurableSet_accepts p) measurable_const measurable_const

theorem bits_shift (x : Code) (g : Cell) : P.bits (Code.shift g x) = Keep.shift g (P.bits x) := by
  funext p; apply Bool.eq_iff_iff.mpr; simp only [bits_true,Keep.shift_apply]; rfl

def retain (x : Code) : Code := x.mask (P.bits x)

@[simp] theorem retain_live_iff (x : Code) (p : Cell) : (P.retain x).live p = true ↔ P.accepts x p := by
  rw [retain,Code.mask_live_iff,bits_true]; exact ⟨And.left,fun h => ⟨h,h.1⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- Port marks on any already localized drawing. Projecting onto the closed
interval is Borel and total; it is the identity on all live speed readings. -/
def staticMarks (D : IsDrawing μ gap X)
    (inside : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → (X z).vel (p,k) ∈ P.window k) :
    StaticMarks μ X P.Carrier where
  mark z p k := projIcc _ _ (P.ordered k) ((X z).vel (p,k))
  measurable_mark p k := continuous_projIcc.measurable.comp ((Code.measurable_vel (p,k)).comp D.measurable)
  named := by filter_upwards [D.valid] with z v p q k h; rw [(v.same_data h).2.2.1]
  covariant g := by filter_upwards [D.equivariant g] with z hz p k _; rw [hz]; rfl
  speed _ := Subtype.val
  measurable_speed _ := measurable_subtype_coe
  speed_bound k a := abs_le.mpr ⟨(P.lower k).trans a.property.1,a.property.2.trans (P.upper k)⟩
  speed_eq := by filter_upwards [inside] with z hz p k hl; rw [projIcc_of_mem _ (hz p k hl)]
  transverse i j h a b e := (a.property.2.trans_lt ((P.apart i j h).trans_le b.property.1)).ne e

/-- No extra `inside` hypothesis for the actual whole-row mask. -/
def retainedMarks (D : IsDrawing μ gap (P.retain ∘ X)) : StaticMarks μ (P.retain ∘ X) P.Carrier :=
  P.staticMarks D (.of_forall fun z p k hl => ((P.retain_live_iff (X z) p).mp hl).2 k)

end SpeedPorts

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- Retain one fixed rational speed tuple on positive row mass. All fields
of `IsDrawing`, including ergodicity, activity, liftability and strip moments,
are those of the real masked factor (not a new assumption about the ports). -/
theorem IsDrawing.exists_speedPorts (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∃ P : SpeedPorts, IsDrawing μ gap (P.retain ∘ X) := by
  let E (P : SpeedPorts) := {z | P.bits (X z) 0 = true}
  have cover : liveEvent X 0 ≤ᵐ[μ] ⋃ P : SpeedPorts, E P := by
    filter_upwards [D.valid] with z v hl
    obtain ⟨P,hp⟩ := SpeedPorts.exists_cover (u := fun k => (X z).vel (0,k)) hg
      (fun k => ((X z).1 0).2.2 k |>.property) (fun i j hij => v.cross_vel (i := (0,i)) (j := (0,j)) hl hl hij)
    exact mem_iUnion.mpr ⟨P,(P.bits_true _ _).mpr ⟨hl,hp⟩⟩
  have pos : ∃ P, 0 < μ (E P) := by
    by_contra! hn
    exact D.liveEvent_pos.not_ge (cover.measure_le.trans_eq (measure_iUnion_null fun P => nonpos_iff_eq_zero.mp (hn P)))
  obtain ⟨P,hP⟩ := pos
  have sub : E P ⊆ liveEvent X 0 := fun z hz => ((P.bits_true _ _).mp hz).1
  have active := D.active; rw [integral_liveAtZero_eq D.measurable, measureReal_def] at active
  have fin := (measure_mono sub).trans_lt (ENNReal.toReal_pos_iff.mp active).2
  refine ⟨P,D.mask (P.measurable_bits.comp D.measurable) (fun g => (D.equivariant g).mono fun z hz => ?_)
    (.of_forall fun z p h => ((P.bits_true _ _).mp h).1) ?_⟩
  · rw [hz,P.bits_shift]
  · change 0 < ∫ z, Keep.score ((P.bits ∘ X) z) ∂μ
    rw [Keep.integral_score_eq_real (P.measurable_bits.comp D.measurable), measureReal_def]
    exact ENNReal.toReal_pos hP.ne' fin.ne

namespace StaticMarks
variable {A B : Role → Type*} [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (B k)]

/-- Keep the old marks when whole rows are masked. The new name bits only
remove incidences; no invariance of the padding or choice of new representatives
is needed. Use `IsDrawing.mask` separately to prove activity of the new factor. -/
def mask (M : StaticMarks μ X A) (b : Ω → Keep.Bits) : StaticMarks μ (fun z => (X z).mask (b z)) A where
  mark := M.mark
  measurable_mark := M.measurable_mark
  named := by
    filter_upwards [M.named] with z hz p q k h
    simp only [Code.mask_same,Bool.and_eq_true] at h; exact hz _ _ _ h.2
  covariant g := (M.covariant g).mono fun _ h p k hl => h p k (Code.mask_live_iff.mp hl).2
  speed := M.speed
  measurable_speed := M.measurable_speed
  speed_bound := M.speed_bound
  speed_eq := M.speed_eq.mono fun _ h p k hl => h p k (Code.mask_live_iff.mp hl).2
  transverse := M.transverse

section Padding
variable [∀ k, Inhabited (A k)]

/-- Canonical padding by a fixed default, for clients that read *all* cells.
Only dead values change; in particular no atom in the counting kernel changes. -/
def padded (M : StaticMarks μ X A) (D : IsDrawing μ gap X) : StaticMarks μ X A where
  mark z p k := if (X z).live p = true then M.mark z p k else default
  measurable_mark p k := Measurable.ite (measurableSet_liveEvent D.measurable p) (M.measurable_mark p k) measurable_const
  named := by
    filter_upwards [M.named,D.valid] with z hn v p q k h
    obtain ⟨hp,hq,_⟩ := v.same_data h
    simp only [if_pos hp,if_pos hq,hn p q k h]
  covariant g := by
    filter_upwards [M.covariant g,D.equivariant g] with z hc hx p k hl
    simp only [hx,Code.shift_live,if_pos hl,hc p k hl]
  speed := M.speed
  measurable_speed := M.measurable_speed
  speed_bound := M.speed_bound
  speed_eq := M.speed_eq.mono fun z hs p k hl => by simpa only [if_pos hl] using hs p k hl
  transverse := M.transverse

/-- Unconditional-on-liveness shift covariance, including the default values. -/
theorem padded_covariant (M : StaticMarks μ X A) (D : IsDrawing μ gap X) (g : Cell) :
    ∀ᵐ z ∂μ, ∀ p k, (M.padded D).mark (g +ᵥ z) p k = (M.padded D).mark z (g+p) k := by
  filter_upwards [D.equivariant g,M.covariant g] with z hx hc p k
  simp only [padded,hx,Code.shift_live]; by_cases h : (X z).live (g+p) = true
  · simp only [if_pos h,hc p k h]
  · simp only [if_neg h]

@[simp] theorem padded_kernel (M : StaticMarks μ X A) (D : IsDrawing μ gap X) (k : Role) :
    (M.padded D).kernel D k = M.kernel D k := by
  apply DFunLike.ext; intro z; rw [kernel_apply,kernel_apply]; congr 1; funext r
  simp only [padded,if_pos r.property.1]

end Padding

/-- Attach an arbitrary static measurable payload, e.g. coefficients or a
countable vector of readings. Products preserve standard Borel spaces and
defaults; the original speed projection (hence transversality) is unchanged. -/
def withPayload (M : StaticMarks μ X A) (label : Ω → Cell → (k : Role) → B k)
    (hm : ∀ p k, Measurable fun z => label z p k)
    (hn : ∀ᵐ z ∂μ, ∀ p q k, (X z).same (p,k) (q,k) = true → label z p k = label z q k)
    (hc : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p k, (X z).live (g+p) = true → label (g +ᵥ z) p k = label z (g+p) k) :
    StaticMarks μ X (fun k => A k × B k) where
  mark z p k := (M.mark z p k,label z p k)
  measurable_mark p k := (M.measurable_mark p k).prodMk (hm p k)
  named := by filter_upwards [M.named,hn] with z hz hl p q k h using Prod.ext (hz p q k h) (hl p q k h)
  covariant g := by filter_upwards [M.covariant g,hc g] with z hz hl p k h using Prod.ext (hz p k h) (hl p k h)
  speed k a := M.speed k a.1
  measurable_speed k := (M.measurable_speed k).comp measurable_fst
  speed_bound k a := M.speed_bound k a.1
  speed_eq := M.speed_eq
  transverse i j h a b := M.transverse i j h a.1 b.1

end StaticMarks
end
end E101.Process
