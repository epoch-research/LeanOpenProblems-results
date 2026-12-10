import Submission.E101.Field.PeriodsSelect
import Submission.E101.Process.CoreLimit

/-! # Promote the first descent rank with fixed-marginal keep bits

A single peeled crop supplies a single parent component. Its unconditional
expected density loses at most the constant `rankBound+1`. Apply Keep to
*parent* Borel component and numerator-span tests, then exhaust finite
lists on the selected ergodic extension. No closedness of an algebraicity
or `k₀`-rank test under weak convergence of drawings is used.
-/
namespace E101.Periods.Crop
open CodeGraph Process Stationary MeasureTheory Filter Module Gauge Matrix Finset
noncomputable section
variable {K : Subfield ℝ} {z : Base} {gap : ℝ}

/-- Distinct **parent names** used at the final retained true rows. -/
abbrev Used (z : Base) := {i : Flag // ∃ (p : Site z) (a : Role), label z.1 p a = i}

def retainedWire (V : Valid gap z.1) (hg : 0 < gap) (p : Site z) : Fin 4 ↪ Used z where
  toFun a := ⟨_,p,a,rfl⟩
  inj' _ _ e := ((drawing V hg).wire p).injective (congrArg (fun i : Used z => i.val) e)

def retainedDrawing (V : Valid gap z.1) (hg : 0 < gap) : Drawing (Used z) (Site z) :=
  pullDrawing (drawing (z := parent z.1) V hg) (fun p => ⟨p.val,p.property.1,rfl⟩)
    Subtype.val (retainedWire V hg) (fun _ _ => rfl)

def retainedScale (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges (parent z.1)) z.1.vel) :
    Scale K (retainedDrawing (z := z) V hg) := (scale (z := parent z.1) V hg hc).pull _ _ _ (fun _ _ => rfl)

abbrev usedCol (z : Base) (i : Used z) := C (parent z.1) i

/-- The name model lives in the *actual* common span. The clauses concern
one sample (the span of an empty retained table is zero). -/
structure Ranked (K : Subfield ℝ) (r : ℕ) (z : Base) : Prop where
  component (i j : Used z) : Connected (edges (parent z.1)) i.val j.val
  finite : FiniteDimensional K (NameSpan K (usedCol z))
  bound : finrank K (NameSpan K (usedCol z)) ≤ r

theorem ranked_of_good {r : ℕ} (h : ∀ q : Test, (∀ p ∈ cells q, z.2 p = true) → Good K r q z.1) : Ranked K r z := by
  choose site role he using fun i : Used z => i.property
  let occ (i : Used z) : Flag := ((site i).val,role i)
  have tests {m : ℕ} (l : Fin m → Used z) := h ⟨m,occ ∘ l⟩ ((List.forall_mem_ofFn_iff (P := fun p => z.2 p = true)).mpr
    fun j => (site (l j)).property.2)
  have read_eq {m : ℕ} (l : Fin m → Used z) : read z.1 ∘ (occ ∘ l) = usedCol z ∘ l :=
    funext fun j => congrArg (C (parent z.1)) (he _)
  obtain ⟨hf,hr⟩ := finite_of_lists (usedCol z) (K := K) (r := r) (fun m l => by
    have hs := (spanned_iff ..).mp (tests l).2; rw [← read_eq l]; exact hs.2)
  refine ⟨fun i j => ?_,hf,hr⟩
  have e := (tests ![i,j]).1 0 1
  change ref (parent z.1) (label z.1 (site i) (role i)) = ref (parent z.1) (label z.1 (site j) (role j)) at e
  rw [he,he] at e
  exact ((root_connected _ _ i.val).symm (rowEdges_symm _)).trans
    (show Connected (edges (parent z.1)) (ref (parent z.1) i) j by rw [e]; exact root_connected ..)

/-- A real camera can have a kernel on scalar extension, but not an
identification of two distinct retained lab rays of a valid record. -/
theorem used_eq_of_proportional (V : Valid gap z.1) (hg : 0 < gap) (i j : Used z) {c : ℝ}
    (proportional : usedCol z i = c • usedCol z j) : i = j := by
  have hi (l : Used z) : isRep z.1 l.val := by
    obtain ⟨p,a,e⟩ := l.property; exact e ▸ V.nameLaw.isRep_repOf (i := (p.val,a)) p.property.1
  have h0 : u (parent z.1) i.val = c*u (parent z.1) j.val := by
    simpa [usedCol,C,column,labCol] using congrFun proportional 0
  have eqn {a b : ℝ} (h : u (parent z.1) i.val * a = c*(u (parent z.1) j.val*b)) : a = b := by
    apply mul_left_cancel₀ (unit_pos _ (regular (z := parent z.1) V hg) i.val).ne'
    change u (parent z.1) i.val * a = u (parent z.1) i.val * b
    rw [h,h0,mul_assoc]
  have bit := (V.same_iff_vel_off hg (hi i).1 (hi j).1).2 ⟨eqn (congrFun proportional 1),eqn (congrFun proportional 2)⟩
  exact Subtype.ext (V.nameLaw.eq_of_isRep_same (hi i) (hi j) bit)

theorem Ranked.camera {r : ℕ} (H : Ranked K r z) (V : Valid gap z.1) (hg : 0 < gap)
    (hc : ClosedIn K (edges (parent z.1)) z.1.vel) :
    let N := retainedScale (z := z) V hg hc
    ∃ m ≤ r, ∃ (q : Used z → Fin m → K) (A : Matrix (Fin 3) (Fin m) ℝ),
      (∀ i, A *ᵥ (fun d => (q i d : ℝ)) = usedCol z i) ∧ ∀ p o,
        q (retainedWire V hg p (Scale.output o)) = (N.left p o : K) • q (retainedWire V hg p 0) +
          (N.right p o : K) • q (retainedWire V hg p 1) := by
  let N := retainedScale (z := z) V hg hc
  have : FiniteDimensional K (NameSpan K N.C) := H.finite
  exact ⟨_,H.bound,N.finite_chart⟩

section Extension
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Code} (D : IsDrawing μ gap X) (hg : 0 < gap)
include D hg

/-- Under the usual active crop hypotheses, the output is a positive ergodic
extension over the **unchanged parent**, with a uniform finite name dimension
and just one parent component. The field can be any fixed countable real
subfield with these periods; the critical specialization is `k₀`. -/
theorem exists_ranked_thinning [Countable K] (periods : ∀ᵐ ω ∂μ, ClosedIn K (edges (parent (X ω))) (X ω).vel) :
    ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧
      IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (X ∘ Prod.fst) ∧ 0 < ∫ z, Keep.score z.2 ∂(ν : Measure (Ω × Keep.Bits)) ∧
      ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), (∀ p, z.2 p = true → (X z.1).live p = true) ∧ Ranked K r (X z.1,z.2) := by
  obtain ⟨Q⟩ := Core.exists_source D hg
  let T (n : ℕ) (ω : Ω) := selected hg Q.B_pos Q.θ_pos n (X ω)
  let k (n : ℕ) (ω : Ω) := Keep.ofFinset (T n ω)
  have mT (n) : Measurable (T n) := (measurable_selected hg Q.B_pos Q.θ_pos n).comp D.measurable
  have mk (n) : Measurable (k n) := Keep.measurable_ofFinset (fun p => (measurableSet_mem_finset p).preimage (mT n))
  have sub (n ω) : T n ω ⊆ Q.cells n ω := selected_sub ..
  have hW (n ω) : T n ω ⊆ rootWindow n := (sub n ω).trans ((Q.sub_liveRows n ω).trans ((Finset.filter_subset ..).trans (Core.square_sub_root n)))
  let loss : ℝ := Q.rank+1
  have pos : 0 < loss := by dsimp [loss]; positivity
  let activity := (2 * ∫ z, liveAtZero (X z) ∂μ)/49
  have hd : ∀ᶠ n : ℕ in atTop, activity/loss ≤ (∫ ω, (Keep.count (rootWindow n) (k n ω) : ℝ) ∂μ)/(rootWindow n).card := by
    filter_upwards [Q.root_density] with n hn
    have size (ω) : (Q.cells n ω).card ≤ (Q.rank+1)*(T n ω).card := selected_size ..
    have hcard : (∫ ω, ((Q.cells n ω).card : ℝ) ∂μ) ≤ loss * ∫ ω, ((T n ω).card : ℝ) ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono (Core.integrable_card (Q.measurable_cells n) fun ω => card_le_card ((Q.sub_liveRows n ω).trans (filter_subset ..)))
        ((Core.integrable_card (mT n) fun ω => card_le_card (hW n ω)).const_mul loss)
      intro ω; change ((Q.cells n ω).card : ℝ) ≤ ((Q.rank : ℝ)+1) * (T n ω).card; exact_mod_cast size ω
    have hw : 0 < ((rootWindow n).card : ℝ) := Nat.cast_pos.mpr (rootWindow_nonempty n).card_pos
    have hcount (ω) : Keep.count (rootWindow n) (k n ω) = (T n ω).card := by change Keep.count _ (Keep.ofFinset (T n ω)) = _; rw [Keep.count_ofFinset,inter_eq_right.mpr (hW ..)]
    simp_rw [hcount]; rw [div_le_div_iff₀ pos hw]
    exact ((le_div_iff₀ hw).mp hn).trans (by simpa only [mul_comm loss] using hcard)
  have hm : Measurable fun ω => (X ω).live := measurable_pi_lambda _ fun p => (Code.continuous_live p).measurable.comp D.measurable
  obtain ⟨ν,H⟩ := Keep.exists_extension (r := id) (k := k) D.erg tendsto_id mk hm
    (fun g => (D.equivariant g).mono fun ω h => by rw [h]; rfl)
    (fun n => .of_forall fun ω p hp => (Core.mem_liveRows.mp (Q.sub_liveRows n ω (sub n ω (Keep.ofFinset_apply.mp hp)))).2)
    (P := cells) (Good := fun q => {ω | Good K Q.rank q (X ω)}) (fun q => ((measurable_good _ q).comp D.measurable).setOf)
    (fun q n g _ => by
      filter_upwards [D.valid,periods,D.equivariant g] with ω V hp he
      intro hl; rw [he]
      exact translated hg Q.B_pos Q.θ_pos V hp n g q fun p h => Keep.ofFinset_apply.mp (hl p h)) hd
  refine ⟨Q.rank,ν,H.projection,D.comap H.projection H.ergodic (fun _ => .of_forall fun _ => rfl),H.score_pos (div_pos ?_ pos),?_⟩
  · exact div_pos (mul_pos (by norm_num) D.active) (by norm_num)
  · filter_upwards [H.retained,H.good] with z hl hs; exact ⟨hl,ranked_of_good hs⟩

end Extension
end
end E101.Periods.Crop
