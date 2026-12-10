import Submission.R970.FlowGain6
import Submission.R970.FlowMertens6
import Submission.R970.Mertens9

/-! # Full prime cells on a log mesh

Only broad intervals are tested by first Mertens. The mesh filter below uses the
cardinality of the *whole* prime cell, not of a cell intersected with a request.
The reciprocal mass bound for the bad cells is deterministic, before taking limits.
-/
namespace Forced12
open Finset Real Flow6
open scoped Classical
noncomputable section

/-- The only arithmetic input: elementary first Mertens, in p6's real log coordinate. -/
theorem firstMertens : ∃ C : ℝ, 0 ≤ C ∧ MassError C := by
  obtain ⟨C,hC,h⟩ := JacobPoly.Mertens.log_mass_error
  exact ⟨C+2,by linarith,massError_of_primesLE h⟩

def idx (η : ℝ) (p : ℕ) := ⌊ell p / η⌋₊
def left (η : ℝ) (j : ℕ) := (j:ℝ)*η
def cell (η : ℝ) (j : ℕ) := (upto (left η j + η)).filter (fun p => idx η p = j)
def Good (η : ℝ) (j : ℕ) : Prop := exp ((87/100)*left η j) ≤ ((cell η j).card : ℝ)
def pool (η l u : ℝ) := (upto u).filter fun p =>
  Good η (idx η p) ∧ l ≤ left η (idx η p) ∧ left η (idx η p) + η ≤ u

def badIn (η l u : ℝ) := (band l u).filter fun p => ¬Good η (idx η p)
def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, wt p
lemma wt_nn (p : ℕ) : 0 ≤ wt p := by dsimp [wt]; positivity
lemma mass_nn (S : Finset ℕ) : 0 ≤ mass S := sum_nonneg fun p _ => wt_nn p
lemma mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => wt_nn p

lemma idx_bounds {η : ℝ} (hη : 0 < η) {p : ℕ} (hp : p.Prime) :
    left η (idx η p) ≤ ell p ∧ ell p < left η (idx η p) + η := by
  have hlog : 0 ≤ ell p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hl := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hlog hη.le))
  have hu := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (ell p/η))
  exact ⟨hl, by simpa only [left,idx,add_mul,one_mul] using hu⟩

theorem mem_cell {η : ℝ} (hη : 0 < η) {j p : ℕ} :
    p ∈ cell η j ↔ p.Prime ∧ idx η p = j := by
  simp only [cell,mem_filter,mem_upto]
  constructor
  · rintro ⟨⟨hp,_⟩,hj⟩; exact ⟨hp,hj⟩
  · rintro ⟨hp,rfl⟩; exact ⟨⟨hp,(idx_bounds hη hp).2.le⟩,rfl⟩

/-- Closed containment of the entire cell, with the right endpoint *not* rounded down. -/
theorem mem_pool {η l u : ℝ} (hη : 0 < η) {p : ℕ} : p ∈ pool η l u ↔
    p.Prime ∧ Good η (idx η p) ∧ l ≤ left η (idx η p) ∧ left η (idx η p) + η ≤ u := by
  simp only [pool,mem_filter,mem_upto]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(idx_bounds hη h.1).2.le.trans h.2.2.2⟩,h.2⟩⟩

theorem full_cell_subset {η l u : ℝ} (hη : 0 < η) {p : ℕ} (hp : p ∈ pool η l u) :
    cell η (idx η p) ⊆ pool η l u := by
  intro q hq; obtain ⟨hprime,hi⟩ := (mem_cell hη).1 hq
  exact (mem_pool hη).2 ⟨hprime,hi.symm ▸ ((mem_pool hη).1 hp).2⟩

theorem bad_cell_mass {η : ℝ} (hη : 0 < η) {j : ℕ} (hj : ¬Good η j) :
    mass (cell η j) ≤ exp (-(13/100)*left η j) := by
  have hwt (p) (hp : p ∈ cell η j) : wt p ≤ exp (-left η j) := by
    obtain ⟨hr,hi⟩ := (mem_cell hη).1 hp
    have h := (idx_bounds hη hr).1; rw [hi] at h
    calc wt p = exp (-ell p) := by rw [exp_neg,ell,exp_log (Nat.cast_pos.mpr hr.pos),wt]
         _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg h)
  calc mass (cell η j) ≤ ∑ _p ∈ cell η j, exp (-left η j) := sum_le_sum hwt
       _ = ((cell η j).card : ℝ)*exp (-left η j) := by simp
       _ ≤ exp ((87/100)*left η j) * exp (-left η j) :=
          mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hj)) (exp_pos _).le
       _ = _ := by rw [← exp_add]; congr 1; ring

/-- Count fibers of the literal floor map. The exponent is `.13 * least possible cell left`,
not `.13 * starting state height` when the requested log-primes are smaller than that height. -/
theorem bad_band_mass {η l u : ℝ} (hη : 0 < η) (hu : 0 ≤ u) :
    mass (badIn η l u) ≤ (1+u/η)*exp (-(13/100)*(l-η)) := by
  let B := badIn η l u
  let J := B.image (idx η)
  have hJ : J ⊆ range (⌊u/η⌋₊ + 1) := by
    intro j hj; obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (mem_band.mp (mem_filter.mp hp).1).2.2 hη.le)))
  have hc : (J.card:ℝ) ≤ 1+u/η := by
    have hnat : J.card ≤ ⌊u/η⌋₊+1 := by simpa using card_le_card hJ
    have hr : (J.card:ℝ) ≤ (⌊u/η⌋₊:ℝ)+1 := by exact_mod_cast hnat
    linarith [Nat.floor_le (div_nonneg hu hη.le)]
  have hf (j) (hj : j ∈ J) : mass (B.filter (fun p => idx η p = j)) ≤ exp (-(13/100)*(l-η)) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨hb,hn⟩ := mem_filter.mp hp
    obtain ⟨hprime,hlo,_⟩ := mem_band.mp hb
    have hsub : B.filter (fun q => idx η q = idx η p) ⊆ cell η (idx η p) := by
      intro q hq; obtain ⟨hbq,hi⟩ := mem_filter.mp hq
      exact (mem_cell hη).2 ⟨(mem_band.mp (mem_filter.mp hbq).1).1,hi⟩
    exact (mass_mono hsub).trans ((bad_cell_mass hη hn).trans (exp_le_exp.mpr
      (by linarith only [(idx_bounds hη hprime).2,hlo])))
  calc mass B = ∑ j ∈ J, mass (B.filter fun p => idx η p = j) :=
        (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem (idx η) (show p ∈ B from hp)) wt).symm
       _ ≤ ∑ _j ∈ J, exp (-(13/100)*(l-η)) := sum_le_sum hf
       _ = (J.card:ℝ) * exp (-(13/100)*(l-η)) := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right hc (exp_pos _).le

/-- A finite real parameter check, shared by every requested axis; it makes no prime-count
or local-density assumption. `d` is the interior halfwidth, in units of the initial `Y`. -/
structure Ready (C d η Y : ℝ) : Prop where
  Ypos : 0 < Y
  meshpos : 0 < η
  room : η ≤ d*Y
  broad : 4*C ≤ (2*d)*Y
  loss : (1+Y/η)*exp (-(13/100)*((39/100)*Y)) ≤ d/2

/-- First Mertens on `(c±d)Y`, remove only deficient cells; the output is a UNION of full
cells with closed spans contained in `[(c-2d)Y,(c+2d)Y]`. -/
theorem full_slot_mass {C d η Y c : ℝ} (hM : MassError C) (h : Ready C d η Y)
    (hd : 0 < d) (hc : 39/100 ≤ c-2*d) (hc' : c+2*d ≤ 1) :
    d/2 ≤ mass (pool η ((c-2*d)*Y) ((c+2*d)*Y)) := by
  let B := band ((c-d)*Y) ((c+d)*Y)
  let S := pool η ((c-2*d)*Y) ((c+2*d)*Y)
  have hband : d ≤ mass B := by
    apply le_trans _ (broad_band_mass_lower (a:=c-d) (b:=c+d) hM (by linarith) (by linarith) h.Ypos
      (by linarith only [h.broad]))
    apply (le_div_iff₀ (by linarith only [hc,hd] : 0 < 2*(c+d))).2
    nlinarith only [mul_nonneg hd.le (show 0 ≤ 1-(c+d) by linarith only [hd,hc'])]
  have hbad : mass (badIn η ((c-d)*Y) ((c+d)*Y)) ≤ d/2 := by
    apply (bad_band_mass h.meshpos (mul_nonneg (by linarith only [hc,hd]) h.Ypos.le)).trans
    apply le_trans _ h.loss
    apply mul_le_mul
    · have hu : (c+d)*Y ≤ Y := mul_le_of_le_one_left h.Ypos.le (by linarith only [hd,hc'])
      exact add_le_add_right (div_le_div_of_nonneg_right hu h.meshpos.le) 1
    · apply exp_le_exp.mpr
      have hmin := mul_le_mul_of_nonneg_right hc h.Ypos.le; linarith only [hmin,h.room]
    · exact (exp_pos _).le
    · exact add_nonneg zero_le_one (div_nonneg h.Ypos.le h.meshpos.le)
  have hsub : B.filter (fun p => Good η (idx η p)) ⊆ S := by
    intro p hp; obtain ⟨hb,hgood⟩ := mem_filter.mp hp
    obtain ⟨hr,hl,hu⟩ := mem_band.mp hb
    obtain ⟨hil,hir⟩ := idx_bounds h.meshpos hr
    exact (mem_pool h.meshpos).2 ⟨hr,hgood,by linarith only [hl,hir,h.room],by linarith only [hu,hil,h.room]⟩
  have hsplit := sum_filter_add_sum_filter_not B (fun p => Good η (idx η p)) wt
  change mass (B.filter _) + mass (badIn η ((c-d)*Y) ((c+d)*Y)) = mass B at hsplit
  linarith only [hband,hbad,hsplit,mass_mono hsub]

end
end Forced12
