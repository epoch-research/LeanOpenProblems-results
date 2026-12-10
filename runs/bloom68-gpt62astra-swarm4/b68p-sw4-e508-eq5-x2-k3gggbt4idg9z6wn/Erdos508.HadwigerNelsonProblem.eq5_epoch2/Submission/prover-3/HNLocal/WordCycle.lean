import Submission.HNLocal.Square
import Submission.HNLocal.Words

/-! The closed word strata of a square trace cannot cycle under a one-slot shift. -/
namespace HNLocal
namespace WordCycle

open Set MeasureTheory Filter Square Hub508

/-- The six slots, least significant first, in the encoding of `HNLocal.Words`. -/
private def encode (a : Fin 6 → Fin 3) : ℕ :=
  (a 0).val + 3*(a 1).val + 9*(a 2).val + 27*(a 3).val + 81*(a 4).val + 243*(a 5).val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem encode_spec : ∀ a : Fin 6 → Fin 3,
    encode a < 729 ∧ ∀ j : Fin 6, (a j).val = digit (encode a) j.val := by decide

private theorem shift_bound (w : Fin 729) : shift w.val < 729 := by
  have := w.isLt
  unfold shift
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem shift_spec : ∀ (w : Fin 729) (j : Fin 6),
    digit (shift w.val) j.val = digit w.val (j.val+1) := by decide

private theorem digit_shift (w : Fin 729) (n : ℕ) :
    digit (shift w.val) n = digit w.val (n+1) := by
  simpa only [digit, Nat.mod_mod, Nat.mod_add_mod] using
    shift_spec w ⟨n%6, Nat.mod_lt _ (by decide)⟩

/-- Read slots on the real lift; `digit` already wraps its index modulo six. -/
private def stratum (T : ℝ → Fin 3) (w : ℕ) : Set ℝ :=
  {t | ∀ n : ℕ, (T (t + (n : ℝ)*step)).val = digit w n}

variable {T : ℝ → Fin 3} {w v : ℕ} {t : ℝ}

private theorem stratum_meas (hT : Measurable T) (w : ℕ) : MeasurableSet (stratum T w) := by
  rw [stratum, ofPred_forall]
  apply MeasurableSet.iInter; intro n
  exact (MeasurableSet.of_discrete (s := {a : Fin 3 | a.val = digit w n})).preimage
    (hT.comp (measurable_id.add_const ((n : ℝ)*step)))

private theorem stratum_cover (hp : Function.Periodic T Trace.period) (t : ℝ) :
    ∃ w : Fin 729, t ∈ stratum T w.val := by
  let a (n : ℕ) := T (t + (n : ℝ)*step)
  have ha : Function.Periodic a 6 := by
    intro n
    change T (t + ((n+6 : ℕ) : ℝ)*step) = T (t + (n : ℝ)*step)
    rw [show t + ((n+6 : ℕ) : ℝ)*step = (t + (n : ℝ)*step) + Trace.period by
      push_cast; unfold step Trace.period; ring]
    exact hp _
  let b (j : Fin 6) := a j.val
  refine ⟨⟨encode b, (encode_spec b).1⟩, ?_⟩
  intro n
  change (a n).val = digit (encode b) n
  rw [← ha.map_mod_nat n]
  simpa only [b, digit, Nat.mod_mod] using (encode_spec b).2 ⟨n%6, Nat.mod_lt _ (by decide)⟩

private theorem support_cover (hT : Measurable T) (hp : Function.Periodic T Trace.period) :
    ∀ t, ∃ w : Fin 729, t ∈ ess (stratum T w.val) := by
  have hc := isClosed_iUnion_of_finite fun w : Fin 729 => ess_isClosed (stratum T w.val)
  have ha : ∀ᵐ t : ℝ, t ∈ ⋃ w : Fin 729, ess (stratum T w.val) := by
    filter_upwards [ae_all_iff.2 fun w : Fin 729 => ae_mem_ess (stratum_meas hT w.val)] with t ht
    obtain ⟨w,hw⟩ := stratum_cover hp t
    exact mem_iUnion_of_mem w (ht w hw)
  have h := Measure.support_subset_of_isClosed hc ha
  rw [Measure.support_eq_univ] at h
  exact fun t => mem_iUnion.mp (h (mem_univ t))

private theorem transport {A B : Set ℝ} {s d : ℝ}
    (h : A ⊆ (fun x : ℝ => x+d) ⁻¹' B) (hs : s ∈ ess A) : s+d ∈ ess B := by
  have he : A ≤ᵐ[volume] (fun x : ℝ => x+d) ⁻¹' B := .of_forall fun _ hx => h hx
  have hm := ess_mono_ae he hs
  rwa [ess_preimage_add] at hm

private theorem coordinate (hw : t ∈ ess (stratum T w)) (n : ℕ) (c : Fin 3)
    (hc : digit w n = c.val) : t + (n : ℝ)*step ∈ ess {s | T s = c} :=
  transport (fun _ hs => Fin.ext ((hs n).trans hc)) hw

private theorem slot_succ (t : ℝ) (n : ℕ) :
    t + ((n+1 : ℕ) : ℝ)*step = t + (n : ℝ)*step + step := by push_cast; ring

private theorem slot_opp (t : ℝ) (n : ℕ) :
    t + ((n+3 : ℕ) : ℝ)*step = t + (n : ℝ)*step + Real.pi := by push_cast; unfold step; ring

private theorem shift_support (w : Fin 729) (hw : t ∈ ess (stratum T w.val)) :
    t+step ∈ ess (stratum T (shift w.val)) := by
  apply transport ?_ hw
  intro s hs n
  change (T (s + step + (n : ℝ)*step)).val = digit (shift w.val) n
  rw [digit_shift, add_right_comm s step, ← slot_succ]
  exact hs (n+1)

/-- Properness is an a.e. condition *within a word*; it is not asserted across
boundaries for the special digit `2`. -/
private theorem proper (hadj : ∀ᵐ t : ℝ, T t ≠ T (t+step)) (hw : t ∈ ess (stratum T w))
    (n : ℕ) : digit w n ≠ digit w (n+1) := by
  intro he
  have h : stratum T w ≤ᵐ[volume] (∅ : Set ℝ) := by
    filter_upwards [(measurePreserving_add_right volume ((n : ℝ)*step)).quasiMeasurePreserving.ae hadj]
      with s hs hw'
    apply hs
    apply Fin.ext
    rw [← slot_succ]
    exact (hw' n).trans (he.trans (hw' (n+1)).symm)
  simpa [ess] using ess_mono_ae h hw

private theorem pair_flags (hg : SupportGaps {s | T s = 0} {s | T s = 1})
    (hw : t ∈ ess (stratum T w)) (hv : t ∈ ess (stratum T v)) (n : ℕ) :
    ((!(digit w n == digit v (n+1) && digit w n < 2)) = true) ∧
    ((!xy (digit w n) (digit v (n+3))) = true) := by
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, xy, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨he,hl⟩
    rcases (show digit w n = 0 ∨ digit w n = 1 by omega) with ha | ha
    · exact hg.left_step _ (coordinate hw n 0 ha)
        (by rw [← slot_succ]; exact coordinate hv _ 0 (he.symm.trans ha))
    · exact hg.right_step _ (coordinate hw n 1 ha)
        (by rw [← slot_succ]; exact coordinate hv _ 1 (he.symm.trans ha))
  · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact hg.left_opposite _ (coordinate hw n 0 ha)
        (by rw [← slot_opp]; exact coordinate hv _ 1 hb)
    · exact hg.right_opposite _ (coordinate hw n 1 ha)
        (by rw [← slot_opp]; exact coordinate hv _ 0 hb)

private theorem support_valid (hadj : ∀ᵐ t : ℝ, T t ≠ T (t+step))
    (hg : SupportGaps {s | T s = 0} {s | T s = 1}) (hw : t ∈ ess (stratum T w)) :
    valid w = true :=
  List.all_eq_true.mpr fun n _ => (Bool.and_eq_true ..).mpr
    ⟨bne_iff_ne.mpr (proper hadj hw n), (pair_flags hg hw hw n).2⟩

private theorem support_compat (hg : SupportGaps {s | T s = 0} {s | T s = 1})
    (hw : t ∈ ess (stratum T w)) (hv : t ∈ ess (stratum T v)) : compat w v = true := by
  have hm (a : ℕ) (ha : a ∈ [w,v]) : t ∈ ess (stratum T a) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  exact List.all_eq_true.mpr fun n _ => List.all_eq_true.mpr fun a ha =>
    List.all_eq_true.mpr fun b hb => (Bool.and_eq_true ..).mpr (pair_flags hg (hm a ha) (hm b hb) n)

/-- In a finite closed cover of the line, labels that agree on intersections
agree on all nonempty pieces. -/
private theorem label_constant {ι : Type*} [Finite ι] (K : ι → Set ℝ) (C : ι → ℕ)
    (hc : ∀ i, IsClosed (K i)) (hcov : ∀ t, ∃ i, t ∈ K i)
    (he : ∀ {s i j}, s ∈ K i → s ∈ K j → C i = C j)
    {i j : ι} (hi : (K i).Nonempty) (hj : (K j).Nonempty) : C i = C j := by
  classical
  by_contra hn
  let U (p : ι → Prop) := ⋃ a : Subtype p, K a.val
  have hU (p : ι → Prop) : IsClosed (U p) := isClosed_iUnion_of_finite fun a => hc a.val
  have incl {p : ι → Prop} {a : ι} (ha : p a) : K a ⊆ U p :=
    fun _ hs => mem_iUnion_of_mem (⟨a, ha⟩ : Subtype p) hs
  let p (a : ι) := C a = C i
  have hcover : (univ : Set ℝ) ⊆ U p ∪ U (fun a => ¬ p a) := by
    intro t _
    obtain ⟨a,ha⟩ := hcov t
    by_cases h : p a
    · exact Or.inl (incl h ha)
    · exact Or.inr (incl (p := fun a => ¬ p a) h ha)
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  obtain ⟨s, _, hL, hR⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
    _ _ (hU _) (hU _) hcover ⟨x, mem_univ x, incl (p := p) rfl hx⟩
      ⟨y, mem_univ y, incl (p := fun a => ¬ p a) (Ne.symm hn) hy⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hL
  obtain ⟨b,hb⟩ := mem_iUnion.mp hR
  exact b.property ((he hb ha).trans a.property)

end WordCycle

open Set MeasureTheory Square WordCycle Hub508 in
/-- The square support gaps are incompatible with a periodic three-type trace
that has unequal neighbors almost everywhere. -/
theorem word_cycle_false {T : ℝ → Fin 3} (hT : Measurable T) (hp : Function.Periodic T Trace.period)
    (hadj : ∀ᵐ t : ℝ, T t ≠ T (t+step)) (hg : Square.SupportGaps {t | T t = 0} {t | T t = 1}) : False := by
  let K (w : Fin 729) := ess (stratum T w.val)
  have he {s : ℝ} {u v : Fin 729} (hu : s ∈ K u) (hv : s ∈ K v) : component u.val = component v.val :=
    admissible_compatible u.isLt v.isLt (support_valid hadj hg hu) (support_valid hadj hg hv)
      (support_compat hg hu hv)
  obtain ⟨w, hw⟩ := support_cover hT hp 0
  let v : Fin 729 := ⟨shift w.val, shift_bound w⟩
  exact no_shift w.isLt (support_valid hadj hg hw) (label_constant K (fun u => component u.val)
    (fun _ => ess_isClosed _) (support_cover hT hp) he (i := w) (j := v) ⟨0, hw⟩ ⟨_, shift_support w hw⟩)

end HNLocal
