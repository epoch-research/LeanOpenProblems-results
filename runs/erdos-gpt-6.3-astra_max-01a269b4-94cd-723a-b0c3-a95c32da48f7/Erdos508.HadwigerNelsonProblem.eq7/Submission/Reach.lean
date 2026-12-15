import Submission.Direction
import Submission.Retain

/-! # Positive angular incidence

An angular sweep of a finite intersection of sweeps, allowing open
alternatives, is open. We use the absolute continuity of the two-step
displacement and retain witnesses for a subsequence of translations.
-/

namespace Erdos508.Average.Direction
open Filter MeasureTheory Set Topology

def hit (B : Set ℂ) := {x : ℂ | ∃ᶠ t in ae volume, x + u t ∈ B}
def back (B : Set ℂ) := {x : ℂ | ∃ᶠ t in ae volume, x - u t ∈ B}

lemma hit_iff {B : Set ℂ} {x : ℂ} : x ∈ hit B ↔ volume {t | x + u t ∈ B} ≠ 0 := by
  change (¬ ∀ᵐ t, x + u t ∉ B) ↔ _
  simp only [ae_iff,not_not,ne_eq]

lemma measurable_hit {B : Set ℂ} (h : MeasurableSet B) : MeasurableSet (hit B) := by
  have m := measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
    (h.preimage (show Measurable (fun p : ℂ × ℝ => p.1+u p.2) from
      measurable_fst.add (cont.measurable.comp measurable_snd)))
  simp only [show hit B = {x | volume {t | x + u t ∈ B} ≠ 0} from Set.ext fun _ => hit_iff]
  exact (measurableSet_eq_fun m measurable_const).compl

lemma hit_open_iff {B : Set ℂ} (h : IsOpen B) {x : ℂ} :
    x ∈ hit B ↔ ∃ t, x + u t ∈ B := by
  constructor
  · exact fun hx => Frequently.exists hx
  · intro hx
    rw [hit_iff]
    exact (IsOpen.measure_pos volume (h.preimage ((continuous_const (y := x)).add cont)) hx).ne'

lemma open_hit {B : Set ℂ} (h : IsOpen B) : IsOpen (hit B) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨t,ht⟩ := (hit_open_iff h).mp hx
  filter_upwards [(h.preimage (continuous_id.add (continuous_const (y := u t)))).mem_nhds ht] with z hz
  exact (hit_open_iff h).mpr ⟨t,hz⟩

lemma unit {B : Set ℂ} (h : IsOpen B) {x y : ℂ} (hy : y ∈ B) (d : dist x y = 1) : x ∈ hit B := by
  have e : ‖y-x‖ = 1 := by rw [← dist_eq_norm_sub,dist_comm]; exact d
  obtain ⟨_,hm,t,rfl⟩ := mem_closure_iff.mp (dense e) _
    (h.preimage (continuous_const (y := x) |>.add continuous_id)) (by simpa)
  exact (hit_open_iff h).mpr ⟨t,hm⟩

lemma move_ae (q : ℂ → Prop) (z : ℂ) : (∀ᵐ x, q x) ↔ ∀ᵐ y, q (y+z) := by
  constructor
  · exact (measurePreserving_add_right volume z).quasiMeasurePreserving.ae
  · intro h
    simpa only [add_assoc,neg_add_cancel,add_zero] using
      (measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae h

lemma switch {A B : Set ℂ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∀ᵐ x, x ∈ A → x ∉ hit B) ↔ ∀ᵐ y, y ∈ B → y ∉ back A := by
  have a (x) : (x ∈ A → x ∉ hit B) ↔ ∀ᵐ t, ¬(x ∈ A ∧ x+u t ∈ B) := by
    by_cases h : x ∈ A
    · simp only [h,true_implies,hit,mem_ofPred_eq,not_frequently,true_and]
    · simp [h]
  have b (y) : (y ∈ B → y ∉ back A) ↔ ∀ᵐ t, ¬(y-u t ∈ A ∧ y ∈ B) := by
    by_cases h : y ∈ B
    · simp only [h,true_implies,back,mem_ofPred_eq,not_frequently,and_true]
    · simp [h]
  simp_rw [a,b]
  rw [Measure.ae_ae_comm (p := fun x t => ¬(x ∈ A ∧ x+u t ∈ B))
    ((ha.preimage measurable_fst).inter
      (hb.preimage (measurable_fst.add (cont.measurable.comp measurable_snd)))).compl,
    Measure.ae_ae_comm (p := fun y t => ¬(y-u t ∈ A ∧ y ∈ B))
    ((ha.preimage (measurable_fst.sub (cont.measurable.comp measurable_snd))).inter
      (hb.preimage measurable_fst)).compl]
  apply eventually_congr
  apply Eventually.of_forall
  intro t
  rw [move_ae (fun y => ¬(y-u t ∈ A ∧ y ∈ B)) (u t)]
  simp

variable {I : Type} [Finite I]

lemma witness {B : Set ℂ} {x : ℂ} (h : x ∈ hit B) {d : ℕ → ℂ}
    (e : ∀ᵐ s, x+u s ∈ B → ∀ᶠ n in atTop, x+u s+d n ∈ B) :
    ∀ᶠ n in atTop, x + d n ∈ hit B := by
  have t : ∀ᵐ s, ∀ n, x+d n ∉ hit B → x+d n+u s ∉ B := by
    apply ae_all_iff.mpr
    intro n
    by_cases r : x+d n ∈ hit B
    · simp [r]
    · have q : ∀ᵐ s, x+d n+u s ∉ B := not_frequently.mp r
      exact q.mono fun _ hs _ => hs
  obtain ⟨s,hs,he,ht⟩ := Frequently.exists (Frequently.and_eventually h (e.and t))
  filter_upwards [he hs] with n hn
  exact by_contra fun hm => ht n hm (by rw [add_right_comm];exact hn)

lemma open_back (O B : I → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hb : ∀ i, MeasurableSet (B i)) :
    IsOpen (back (⋂ i, O i ∪ hit (B i))) := by
  let A := ⋂ i, O i ∪ hit (B i)
  apply isClosed_compl_iff.mp
  apply IsSeqClosed.isClosed
  intro v x hv hx
  let d n := v n-x
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hx.sub (tendsto_const_nhds (x := x))
  obtain ⟨r,tr,k⟩ := retain B hb hd
  have b : ∀ᵐ t, ∀ n, v (r n)-u t ∉ A :=
    ae_all_iff.mpr (fun n => not_frequently.mp (hv (r n)))
  intro he
  obtain ⟨t,ht,hn,hk⟩ := Frequently.exists (Frequently.and_eventually he (b.and (difference_ae k x)))
  have m : ∀ᶠ n in atTop, ∀ i, v (r n) - u t ∈ O i ∪ hit (B i) := by
    apply eventually_all.mpr
    intro i
    rcases mem_iInter.mp ht i with l|l
    · exact (((hx.comp tr).sub (tendsto_const_nhds (x := u t))).eventually
        ((ho i).mem_nhds l)).mono fun _ h => Or.inl h
    · have r' := witness l (d := fun n => d (r n)) (hk.mono fun _ z => z i)
      filter_upwards [r'] with n u'
      right
      rw [show v (r n)-u t = x-u t + d (r n) by unfold d;abel]
      exact u'
  obtain ⟨n,hm⟩ := m.exists
  exact hn n (mem_iInter.mpr hm)

end Erdos508.Average.Direction
