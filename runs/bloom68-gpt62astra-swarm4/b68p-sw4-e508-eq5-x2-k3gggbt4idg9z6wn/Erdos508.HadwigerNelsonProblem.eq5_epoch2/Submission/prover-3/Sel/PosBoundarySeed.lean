import Submission.Sel.PosBoundarySpindle

/-! The flip transports the double essential support pointwise. Positive measure
of the double support supplies an open set of successful *angle-offset tuples*
for the saturated spindle, before support substitution. -/
namespace HNSel.PosBoundary
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

def frontierSet (A : Set ℝ) := esupp A ∩ esupp Aᶜ

lemma esupp_translate {A B : Set ℝ} (hA : MeasurableSet A) {s : ℝ}
    (h : (fun t => t + s) ⁻¹' A =ᵐ[volume] B) (x : ℝ) : x+s ∈ esupp A ↔ x ∈ esupp B := by
  unfold esupp; simp only [mem_ofPred_eq]
  have hm (r : ℝ) : volume (ball (x+s) r ∩ A) = volume (ball x r ∩ B) := by
    rw [← (measurePreserving_add_right volume s).measure_preimage
      ((isOpen_ball.measurableSet.inter hA).nullMeasurableSet), preimage_inter,
      (isometry_add_right s).preimage_ball]
    exact measure_congr ((EventuallyEq.rfl : ball x r =ᵐ[volume] ball x r).inter h)
  simp only [hm]

lemma frontier_step {A : Set ℝ} (hA : MeasurableSet A) (hf : flip A) (x : ℝ) :
    x+sixth ∈ frontierSet A ↔ x ∈ frontierSet A := by
  have he : (fun t => t + sixth) ⁻¹' A =ᵐ[volume] Aᶜ := by
    filter_upwards [hf] with t ht using propext ht
  have hc : (fun t => t + sixth) ⁻¹' Aᶜ =ᵐ[volume] A := by
    filter_upwards [hf] with t ht using propext (show t+sixth ∉ A ↔ t ∈ A by simpa using not_congr ht)
  exact (and_congr (esupp_translate hA he x) (esupp_translate hA.compl hc x)).trans and_comm

lemma frontier_steps {A : Set ℝ} (hA : MeasurableSet A) (hf : flip A) (t : ℝ) (n : ℕ)
    (ht : t ∈ frontierSet A) : t + n*sixth ∈ frontierSet A := by
  induction n with
  | zero => simpa using ht
  | succ n ih => simpa [Nat.cast_add_one,add_mul,add_assoc] using (frontier_step hA hf _).mpr ih

lemma one_support {A : Set ℝ} (hA : MeasurableSet A) (x : ℝ) : x ∈ esupp A ∨ x ∈ esupp Aᶜ := by
  change x ∈ esupp A ∪ esupp Aᶜ
  rw [esupp_eq,esupp_eq,← Measure.support_add,Measure.restrict_add_restrict_compl hA,
    Measure.support_eq_univ]; trivial

abbrev MarkIx := Fin 7 × Bool
noncomputable def markAngle (i : Fin 7) : ℝ := (mark i : ℝ) * sixth

/-- `true` denotes the marked endpoint; `s i` chooses which endpoint takes sign `A`. -/
def prescribed (A : Set ℝ) (s : Fin 7 → Bool) (k : MarkIx) : Set ℝ :=
  if k.2 = s k.1 then A else Aᶜ

lemma measurable_prescribed {A : Set ℝ} (hA : MeasurableSet A) (s : Fin 7 → Bool) (k : MarkIx) :
    MeasurableSet (prescribed A s k) := by unfold prescribed; split <;> first | exact hA | exact hA.compl

def pairVec (a d : Fin 7 → ℝ) (k : MarkIx) : ℝ := if k.2 then a k.1 else d k.1

lemma nominal_open {A : Set ℝ} (hA : MeasurableSet A) (hf : flip A)
    (hF : volume (frontierSet A) ≠ 0) (d : Fin 7 → ℝ) :
    ∃ (s : Fin 7 → Bool) (O : Set (MarkIx → ℝ)), IsOpen O ∧ pairVec markAngle d ∈ O ∧
      ∀ v ∈ O, volume {t : ℝ | ∀ k, t + v k ∈ esupp (prescribed A s k)} ≠ 0 := by
  classical
  let v₀ := pairVec markAngle d
  let G (s : Fin 7 → Bool) := {t : ℝ | ∀ k, t + v₀ k ∈ esupp (prescribed A s k)}
  obtain ⟨s,hs⟩ : ∃ s, volume (G s) ≠ 0 := by
    by_contra! H
    apply hF; refine measure_mono_null ?_ (measure_iUnion_null H)
    intro t ht
    let s (i : Fin 7) : Bool := if t + d i ∈ esupp A then false else true
    refine mem_iUnion.mpr ⟨s,?_⟩
    intro ⟨i,k⟩
    have hm := frontier_steps hA hf t (mark i) ht
    by_cases hi : t+d i ∈ esupp A
    · cases k <;> simp [prescribed,s,hi,v₀,pairVec,markAngle,hm.2]
    · have hn := (one_support hA (t+d i)).resolve_left hi
      cases k <;> simp [prescribed,s,hi,v₀,pairVec,markAngle,hm.1,hn]
  obtain ⟨n,hn⟩ : ∃ n : ℕ, volume (G s ∩ ball 0 (n : ℝ)) ≠ 0 := by
    by_contra! h
    refine hs (measure_mono_null ?_ (measure_iUnion_null h))
    intro t ht
    obtain ⟨n,hn⟩ := exists_nat_gt (dist t 0)
    exact mem_iUnion.mpr ⟨n,ht,hn⟩
  let μ : Measure ℝ := volume.restrict (ball 0 (n:ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hac : μ.map id ≪ volume := by simpa [μ] using (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := ball 0 (n:ℝ))).absolutelyContinuous
  let S (k : MarkIx) := esupp (prescribed A s k)
  let O := {v : MarkIx → ℝ | μ {t : ℝ | ∀ k, v k + t ∈ S k} ≠ 0}
  refine ⟨s,O,isOpen_positive_fibers (fun _ => id) (fun _ => measurable_id) (fun _ => hac) S
    (fun k => measurable_esupp _) ,?_,?_⟩
  · have hm : MeasurableSet (G s) := by
      simp only [G,ofPred_forall]; exact MeasurableSet.iInter fun k =>
        (measurable_esupp _).preimage (measurable_id.add_const _)
    have hμ : μ (G s) ≠ 0 := by simpa [μ,Measure.restrict_apply hm] using hn
    change μ {t | ∀ k, v₀ k + t ∈ S k} ≠ 0
    simpa only [G,add_comm] using hμ
  · intro v hv H
    exact hv (Measure.restrict_le_self.absolutelyContinuous (by simpa [add_comm,S] using H))

end HNSel.PosBoundary
