import Submission.E773.GapMult
import Submission.E773.QuarticRare16
import Submission.E773.TrianglePeaks15

/-!
# Physical labels, their canonical residue tables, and a total selected modulus

The comparison on bad gcd rows goes from **gaps to labels**, by an injection
(no division by the number of labels and no multiplicity cost). In the other
direction, the reduction of a **sum of tail energies** to gap maxima uses
`GapMult.fiber_le` and `GapMult.max_reps`. Inactive gaps, including possible
dependent fourth corners, have modulus one, not a modulus at an arbitrary label.
-/

noncomputable section
namespace E773.LabelTail
open Finset TrianglePeaks15 CombLift

abbrev Label := ℕ × ℕ × ℤ
abbrev window (Y : ℕ) := intBox (2 * rootN Y)

/-- The two bounded legs are `1` and `2`, in that order. -/
abbrev leg (i : Fin 3) : GapMult.Leg := ![GapMult.Leg.prod, .plus, .revMinus] i
abbrev shift (i : Fin 3) (l : Label) : ℤ := GapMult.gap (leg i) l

abbrev quartic (l : Label) : ℕ := l.1*l.2.1*((l.1:ℤ)^4-(l.2.1:ℤ)^4).natAbs
abbrev faceQ (i : Fin 3) (l : Label) : ℕ := PythAxes.q l.1 l.2.1 i

theorem label_data {Y : ℕ} {l : Label} (hl : l ∈ GapMult.labels Y) :
    l.1 ∈ palette Y ∧ l.2.1 ∈ palette Y ∧ l.2.2 ∈ intBox (8*gapH Y) ∧
      l.1 ≠ l.2.1 ∧ l.2.2 ≠ 0 := GapMult.mem_labels.mp hl

theorem face_data {Y : ℕ} {l : Label} (hY : 5 ≤ Y) (hl : l ∈ GapMult.labels Y) (i : Fin 3) :
    faceQ i l ∣ quartic l ∧ faceQ i l ≤ Y^4 := by
  obtain ⟨hm,hn,-⟩ := label_data hl
  exact ⟨PythAxes.q_dvd_quartic_of_palette hY hm hn i, ((PythAxes.palette_size_bounds hm hn).2 i).2⟩

/-- A section on precisely the active gaps. No condition on `pick` elsewhere. -/
def SectionOn {α : Type*} (S : Finset α) (gap : α → ℤ) (I : Finset ℤ) (pick : ℤ → α) : Prop :=
  ∀ h ∈ I, pick h ∈ S ∧ gap (pick h) = h

/-- Only active gaps read the record, even when the function `pick` is total. -/
def selectedQ {α : Type*} (I : Finset ℤ) (pick : ℤ → α) (q : α → ℕ) (h : ℤ) : ℕ :=
  if h ∈ I then q (pick h) else 1

@[simp] theorem selectedQ_on {α : Type*} {I : Finset ℤ} {pick : ℤ → α} {q : α → ℕ} {h : ℤ}
    (hh : h ∈ I) : selectedQ I pick q h = q (pick h) := if_pos hh

@[simp] theorem selectedQ_off {α : Type*} {I : Finset ℤ} {pick : ℤ → α} {q : α → ℕ} {h : ℤ}
    (hh : h ∉ I) : selectedQ I pick q h = 1 := if_neg hh

theorem selectedQ_bounds {α : Type*} {S : Finset α} {g : α → ℤ} {I : Finset ℤ}
    {pick : ℤ → α} {q : α → ℕ} {H : ℕ} (hp : SectionOn S g I pick)
    (hH : 0 < H) (hq : ∀ a ∈ S, 0 < q a ∧ q a ≤ H) (h : ℤ) :
    0 < selectedQ I pick q h ∧ selectedQ I pick q h ≤ H := by
  by_cases hh : h ∈ I
  · simpa only [selectedQ_on hh] using hq _ (hp h hh).1
  · simp only [selectedQ_off hh]; exact ⟨Nat.zero_lt_one,hH⟩

/-- The strict bad-row filter ignores inactive gaps, even if its input is a
larger box or contains corners outside the image/window. -/
theorem bad_card_le_labels {α : Type*} {S : Finset α} {g : α → ℤ} {I : Finset ℤ}
    {pick : ℤ → α} (hp : SectionOn S g I pick) (q : α → ℕ) (T : Finset ℤ)
    (B : ℕ) {k : ℕ} (hk : 0 < k) :
    (T.filter fun h => k < Nat.gcd (selectedQ I pick q h) B).card ≤
      (S.filter fun l => k < Nat.gcd (q l) B).card := by
  have hactive {h : ℤ} (hh : k < Nat.gcd (selectedQ I pick q h) B) : h ∈ I := by
    by_contra hn
    rw [selectedQ_off hn, Nat.gcd_one_left] at hh
    omega
  apply card_le_card_of_injOn pick
  · intro h hh
    have hbad := (mem_filter.mp hh).2
    have hi := hactive hbad
    rw [selectedQ_on hi] at hbad
    exact mem_filter.mpr ⟨(hp h hi).1,hbad⟩
  · intro x hx y hy hxy
    exact (hp x (hactive (mem_filter.mp hx).2)).2.symm.trans
      ((congrArg g hxy).trans (hp y (hactive (mem_filter.mp hy).2)).2)

/-- With positive cutoffs even the three pairs involving an absent fourth
corner contribute no bad gcds. The first three need not be in `I` either. -/
theorem fourth_off {α : Type*} (I : Finset ℤ) (pick : ℤ → α) (q : α → ℕ)
    (t : TailPrice.Triple) (h4 : TailPrice.fourth t ∉ I) (h : ℤ) :
    Nat.gcd (selectedQ I pick q h) (selectedQ I pick q (TailPrice.fourth t)) = 1 := by
  simp [h4]

/-- Only nonzero genuine labels can occur in a physical image. -/
theorem image_ne_zero {Y : ℕ} {S : Finset Label} (hS : S ⊆ GapMult.labels Y)
    (g : GapMult.Leg) {h : ℤ} (hh : h ∈ S.image (GapMult.gap g)) : h ≠ 0 := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
  exact GapMult.gap_ne_zero_of_mem_labels g (hS hl)

theorem image_card_le {Y : ℕ} {S : Finset Label} (hS : S ⊆ GapMult.labels Y)
    (g : GapMult.Leg) (hwin : ∀ l ∈ S, GapMult.gap g l ∈ window Y) :
    (S.image (GapMult.gap g)).card ≤ 4 * rootN Y := by
  have hsub : S.image (GapMult.gap g) ⊆ (window Y).erase 0 := by
    intro h hh
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
    exact mem_erase.mpr ⟨GapMult.gap_ne_zero_of_mem_labels g (hS hl),hwin l hl⟩
  refine (card_le_card hsub).trans ?_
  have hz : (0:ℤ) ∈ window Y := by simp [intBox]
  rw [card_erase_of_mem hz]; change (Icc _ (_ : ℤ)).card - 1 ≤ _
  rw [Int.card_Icc]; push_cast; omega

theorem fiber_le {Y : ℕ} {S : Finset Label} (hS : S ⊆ GapMult.labels Y)
    (g : GapMult.Leg) {h : ℤ} (hh : h ∈ S.image (GapMult.gap g)) :
    (S.filter fun l => GapMult.gap g l = h).card ≤ 4 * GapMult.tau h ^ 2 :=
  GapMult.fiber_le g S (image_ne_zero hS g hh)

theorem fiber_budget {Y M : ℕ} {S : Finset Label} (hS : S ⊆ GapMult.labels Y)
    (g : GapMult.Leg) (hwin : ∀ l ∈ S, GapMult.gap g l ∈ window Y)
    (hτ : ∀ n : ℕ, n ≤ 2*rootN Y → 4*n.divisors.card^2 ≤ M)
    {h : ℤ} (hh : h ∈ S.image (GapMult.gap g)) :
    (S.filter fun l => GapMult.gap g l = h).card ≤ M := by
  apply (fiber_le hS g hh).trans
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
  exact hτ _ (GapMult.mem_intBox_iff.mp (hwin l hl))

/-- The weighted version lets a caller use the exact local `4 τ(h)^2`,
not its supremum and not a multiplicity charged to the rare-gcd count. -/
theorem max_weighted {Y : ℕ} {S : Finset Label} (hS : S ⊆ GapMult.labels Y)
    (g : GapMult.Leg) (w : Label → ℝ) (hw : ∀ l ∈ S, 0 ≤ w l) :
    ∃ pick : ℤ → Label, SectionOn S (GapMult.gap g) (S.image (GapMult.gap g)) pick ∧
      (∀ l ∈ S, w l ≤ w (pick (GapMult.gap g l))) ∧
      ∑ l ∈ S, w l ≤ ∑ h ∈ S.image (GapMult.gap g), 4*(GapMult.tau h:ℝ)^2*w (pick h) := by
  classical
  let f := GapMult.gap g
  obtain ⟨pick,hp,hm,-⟩ := GapMult.max_reps S f w S.card hw
    (fun h _ => Nat.cast_le.mpr (card_filter_le ..))
  refine ⟨pick,hp,hm,?_⟩
  rw [← sum_fiberwise_of_maps_to (t := S.image f) (g := f) (fun _ hl => mem_image_of_mem f hl) w]
  apply sum_le_sum
  intro h hh
  calc _ ≤ ∑ _l ∈ S.filter (fun l => f l = h), w (pick h) := by
            apply sum_le_sum; intro l hl
            obtain ⟨hl,he⟩ := mem_filter.mp hl
            simpa only [he] using hm l hl
       _ = ((S.filter fun l => f l = h).card:ℝ)*w (pick h) := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_le hS g hh) (hw _ (hp h hh).1)

/-- The physical shift and parity, with the entire parity mask on the
untranslated wave. No parity condition on `h` or common choice of offsets. -/
theorem weight_untranslated (p : Fin 2) (u : Wave) (h : ℤ) :
    part p (fun z => u (z+h) * star (u z)) = fun z => u (z+h) * star (part p u z) := by
  funext z; by_cases hz : z % 2 = (p.val : ℤ) <;> simp [part,hz]

theorem supported_part {Y : ℕ} {u : Wave} (hu : Supported Y u) (p : Fin 2) :
    Supported Y (part p u) := by intro z hz; simp [part,hu z hz]

theorem unitBound_part {u : Wave} (hu : UnitBound u) (p : Fin 2) :
    UnitBound (part p u) := by
  intro z; by_cases hz : z % 2 = (p.val : ℤ) <;> simp [part,hz,hu z]

/-- This expression is definitionally `TailLabels.B Y s u v h q flip θ`,
so the analytic scatter module need not be a dependency of the bridge. -/
abbrev rowEnergy (Y : ℕ) (s : ℝ) (u v : Wave) (h : ℤ) (q : ℕ) [NeZero q]
    (flip : Bool) (θ : ℝ) : ℝ := meanSq (tailTable s (offsetTable q flip
      (rootN Y) (rootBox Y) (fun z => u (z+h)*star (v z)) θ))

theorem chart_tailSq (Y : ℕ) (s : ℝ) (F : Chart) (i : Fin 3) (p : Fin 2)
    (u : Wave) (h : ℤ) (θ : ℝ) (hw : F.w i p = part p (fun z => u (z+h)*star (u z))) :
    F.tailSq (rootN Y) (rootBox Y) s i p θ = rowEnergy Y s u (part p u) h (F.q i) (F.flip i) θ := by
  unfold Chart.tailSq Chart.tab; rw [hw, weight_untranslated]

/-- The actual table entry at the signed, scaled angular frequency. No
replacement of `θ` by an unscaled physical angle and no modulus-dependent mask. -/
theorem chart_residue (Y : ℕ) (F : Chart) (i : Fin 3) (p : Fin 2) (u : Wave)
    (h : ℤ) (θ : ℝ) (hw : F.w i p = part p (fun z => u (z+h)*star (u z)))
    (r : ZMod (F.q i)) :
    F.tab (rootN Y) (rootBox Y) i p θ r = ((F.q i:ℕ):ℂ)/(rootN Y:ℂ) *
      ∑ z ∈ rootBox Y with ((z : ℤ) : ZMod (F.q i)) = r, u (z+h) * star (part p u z) *
        E773.e (frequency (F.q i) (F.flip i) θ * (z:ℝ)) := by
  unfold Chart.tab; rw [hw, weight_untranslated]; rfl

/-- If only the physical fields on the good records are known, values on
all other records (including their dependent chart types) are immaterial. -/
theorem sum_chart_tailSq {Y : ℕ} (S : Finset Label) (F : Label → Chart)
    (s : ℝ) (i : Fin 3) (p : Fin 2) (u : Wave) (θ : Label → ℝ)
    (hw : ∀ l ∈ S, (F l).w i p = part p (fun z => u (z+shift i l)*star (u z))) :
    ∑ l ∈ S, (F l).tailSq (rootN Y) (rootBox Y) s i p (θ l) =
      ∑ l ∈ S, rowEnergy Y s u (part p u) (shift i l) ((F l).q i) ((F l).flip i) (θ l) :=
  sum_congr rfl fun l hl => chart_tailSq _ _ _ _ _ _ _ _ (hw l hl)

/-- Exact, unnormalized natural bound. `T` is arbitrary: in particular one
may use `T = window Y` without knowing that every gap in that box is used.
No bounded-height assumption on the positive comparison modulus `B`. -/
theorem bad_count_nat_on {Y B k : ℕ} {S : Finset Label} {g : Label → ℤ} {I : Finset ℤ}
    {pick : ℤ → Label} (hp : SectionOn S g I pick) (q : Label → ℕ) (T : Finset ℤ)
    (hY : 0 < Y) (hB : 0 < B) (hk : 0 < k) (hS : S ⊆ GapMult.labels Y)
    (hq : ∀ l ∈ S, q l ∣ quartic l) :
    (T.filter fun h => k < Nat.gcd (selectedQ I pick q h) B).card * k * Y ≤
      102 * B.divisors.card^4 * rootN Y * (Y+k) := by
  apply (Nat.mul_le_mul_right Y (Nat.mul_le_mul_right k (bad_card_le_labels hp q T B hk))).trans
  exact QuarticLabels16.rare_nat S q hY hB hk (fun l hl => by
    obtain ⟨hm,hn,hd,-⟩ := label_data (hS hl); exact ⟨hm,hn,hd⟩) hq

/-- Raw number of bad gaps over exactly `[-2N,2N]`, with integer floor division. -/
theorem bad_count {Y B k : ℕ} {S : Finset Label} {g : Label → ℤ} {I : Finset ℤ}
    {pick : ℤ → Label} (hp : SectionOn S g I pick) (q : Label → ℕ)
    (hY : 0 < Y) (hB : 0 < B) (hk : 0 < k) (hS : S ⊆ GapMult.labels Y)
    (hq : ∀ l ∈ S, q l ∣ quartic l) :
    ((intBox (2*rootN Y)).filter fun h => k < Nat.gcd (selectedQ I pick q h) B).card ≤
      102 * B.divisors.card^4 * rootN Y * (Y+k) / (k*Y) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hk hY)).2
  simpa only [← Nat.mul_assoc] using bad_count_nat_on hp q (window Y) hY hB hk hS hq

theorem bad_count_real {Y B k : ℕ} {S : Finset Label} {g : Label → ℤ} {I : Finset ℤ}
    {pick : ℤ → Label} (hp : SectionOn S g I pick) (q : Label → ℕ) (T : Finset ℤ)
    (hY : 0 < Y) (hB : 0 < B) (hk : 0 < k) (hS : S ⊆ GapMult.labels Y)
    (hq : ∀ l ∈ S, q l ∣ quartic l) :
    ((T.filter fun h => k < Nat.gcd (selectedQ I pick q h) B).card : ℝ) ≤
      102 * (B.divisors.card : ℝ)^4 * (rootN Y : ℝ) * (1/(k:ℝ)+1/(Y:ℝ)) := by
  calc _ ≤ 102*(B.divisors.card:ℝ)^4*rootN Y*((Y:ℝ)+k)/((k:ℝ)*Y) := by
          apply (le_div_iff₀ (by positivity)).2
          rw [← mul_assoc]
          exact_mod_cast bad_count_nat_on hp q T hY hB hk hS hq
       _ = _ := by field_simp

/-- Uniform polynomial-height form, still an **absolute count**. No `B=0`
exception is being hidden: the assertion is only for positive `B`. -/
theorem eventually_bad_count (A b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ {B k : ℕ}, 0 < B → B ≤ A*Y^b → 0 < k →
    ∀ {S : Finset Label} {g : Label → ℤ} {I : Finset ℤ} {pick : ℤ → Label},
      SectionOn S g I pick → ∀ q : Label → ℕ, S ⊆ GapMult.labels Y →
      (∀ l ∈ S, q l ∣ quartic l) →
      (((window Y).filter fun h => k < Nat.gcd (selectedQ I pick q h) B).card:ℝ) ≤
        2 * (Y:ℝ)^ε * (rootN Y:ℝ) * (1/(k:ℝ)+1/(Y:ℝ)) := by
  filter_upwards [GapMult.eventually_tau_poly A b (ε/2) (half_pos hε),
    Filter.eventually_ge_atTop 1] with Y hτ hY
  intro B k hB hBA hk S g I pick hp q hS hq
  apply (bad_count_real hp q (window Y) hY hB hk hS hq).trans
  have h1 := hτ B hBA
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Y) _ 2,
    show ε/2*((2:ℕ):ℝ)=ε by push_cast; ring] at h2
  have hc : 102*(B.divisors.card:ℝ)^4 ≤ 2*(Y:ℝ)^ε := by nlinarith [sq_nonneg ((B.divisors.card:ℝ)^2)]
  gcongr

/-- Moduli for inactive rows need not be in the image. Applying the positive
polynomial-height count directly also handles admissible products with `1`,
including the empty active set. Here `H` may be `Y^4` OR `2*Y^4`. -/
theorem selected_rareOn {Y J L H : ℕ} {S : Finset Label} {g : Label → ℤ} {I : Finset ℤ}
    {pick : ℤ → Label} (hp : SectionOn S g I pick) (q : Label → ℕ) (T : Finset ℤ)
    (hY : 0 < Y) (hJ : rootN Y ≤ J) (hH : 0 < H) (hτ : ∀ B ≤ H^2, B.divisors.card ≤ L)
    (hS : S ⊆ GapMult.labels Y) (hsize : ∀ l ∈ S, 0 < q l ∧ q l ≤ H)
    (hq : ∀ l ∈ S, q l ∣ quartic l) : TailPrice.RareOn T (selectedQ I pick q) ((102*L^4:ℕ):ℝ) J Y := by
  apply TailPrice.rareOn_of_nat hY
  intro B hb k hk
  obtain ⟨hB,hBH⟩ := hb.pos_and_le_sq (fun h _ => selectedQ_bounds hp hH hsize h)
  exact (bad_count_nat_on hp q T hY hB hk hS hq).trans (by gcongr; exact hτ _ hBH)

/-- Four inputs to `TailLabels.scatter` (or `TailReady5.scatter50`) for the
actual bounded face. A `Chart` only needs to have the physical modulus on `S`.
The fibre loss `M` is independent of the rarity constant `102*L^4`. -/
theorem scatterData {Y L M : ℕ} (S : Finset Label) (F : Label → Chart) (i : Fin 3)
    (hY : 5 ≤ Y) (hS : S ⊆ GapMult.labels Y)
    (hq : ∀ l ∈ S, (F l).q i = faceQ i l) (hwin : ∀ l ∈ S, shift i l ∈ window Y)
    (hτ : ∀ B ≤ Y^8, B.divisors.card ≤ L)
    (hM : ∀ n : ℕ, n ≤ 2*rootN Y → 4*n.divisors.card^2 ≤ M) :
    TailPrice.RareOn S (fun l => (F l).q i) ((102*L^4:ℕ):ℝ) (4*rootN Y) Y ∧
    (S.image (shift i)).card ≤ 4*rootN Y ∧
    (∀ h ∈ S.image (shift i), (S.filter fun l => shift i l = h).card ≤ M) ∧
    ∀ l ∈ S, (F l).q i ≤ Y^4 := by
  refine ⟨QuarticLabels16.rareOn_pyth S _ (fun _ => i) hY (by omega) hτ ?_ hq,
    image_card_le hS (leg i) hwin, fun _ hh => fiber_budget hS (leg i) hwin hM hh,?_⟩
  · intro l hl; obtain ⟨hm,hn,hd,hne,-⟩ := label_data (hS hl); exact ⟨hm,hn,hne,hd⟩
  · intro l hl; exact (hq l hl).le.trans (face_data hY (hS hl) i).2

/-- Nonzero labels, restricted by *the physical shift* rather than by the multiplier `d`. -/
abbrev live (Y : ℕ) (S : Finset Label) (i : Fin 3) := S.filter (fun l => shift i l ∈ window Y)

theorem shift_outside {Y : ℕ} {z h : ℤ} (hz : z ∈ rootBox Y) (hh : h ∉ window Y) :
    z+h ∉ rootBox Y := by
  intro hz'
  apply hh
  obtain ⟨hu,hv⟩ := mem_Icc.mp (mem_erase.mp hz).2
  obtain ⟨hu',hv'⟩ := mem_Icc.mp (mem_erase.mp hz').2
  apply mem_Icc.mpr
  push_cast; omega

theorem tailSq_off {Y : ℕ} (F : Chart) (i : Fin 3) (p : Fin 2) (u : Wave) {h : ℤ} (s θ : ℝ)
    (hu : Supported Y u) (hh : h ∉ window Y) (hw : F.w i p = part p (fun z => u (z+h)*star (u z))) :
    F.tailSq (rootN Y) (rootBox Y) s i p θ = 0 := by
  have ht : F.tab (rootN Y) (rootBox Y) i p θ = 0 := by
    ext r
    rw [chart_residue Y F i p u h θ hw r]
    have hs : ∀ z ∈ (rootBox Y).filter (fun z => ((z:ℤ) : ZMod (F.q i))=r),
        u (z+h)*star (part p u z)*e (frequency (F.q i) (F.flip i) θ*(z:ℝ)) = 0 := by
      intro z hz; simp [hu _ (shift_outside (mem_filter.mp hz).1 hh)]
    rw [sum_eq_zero hs, mul_zero]; rfl
  rw [F.tailSq_eq,ht]
  simp [coeff]

/-- No richness/shift-window hypothesis is necessary on the original S: all
outside tail energies of a supported original unary wave are exactly zero. -/
theorem sum_live {Y : ℕ} (S : Finset Label) (F : Label → Chart) (i : Fin 3) (p : Fin 2)
    (u : Wave) (s : ℝ) (θ : Label → ℝ) (hu : Supported Y u)
    (hw : ∀ l ∈ S, (F l).w i p = part p (fun z => u (z+shift i l)*star (u z))) :
    ∑ l ∈ S, (F l).tailSq (rootN Y) (rootBox Y) s i p (θ l) =
      ∑ l ∈ live Y S i, (F l).tailSq (rootN Y) (rootBox Y) s i p (θ l) := by
  symm; apply sum_subset (filter_subset ..)
  intro l hl hnot
  exact tailSq_off _ _ _ _ _ _ hu (fun h => hnot (mem_filter.mpr ⟨hl,h⟩)) (hw l hl)

/-- Scalar weight of a chosen record, extended by zero (not by the weight at
an arbitrary label) on every unused gap. -/
def selectedWeight {α : Type*} (I : Finset ℤ) (pick : ℤ → α) (w : α → ℝ) (h : ℤ) : ℝ :=
  if h ∈ I then w (pick h) else 0

/-- End-to-end selection for actual chart tails. Each physical face can have
its own gaps, offsets, signs and maximizing records. The *same* choice `pick`
provides the weighted bound, the modulus/height properties and all gcd counts.
All displayed sums/counts are raw, not probability averages. -/
theorem select_tails {Y : ℕ} (S : Finset Label) (F : Label → Chart) (i : Fin 3) (p : Fin 2)
    (u : Wave) (s : ℝ) (θ : Label → ℝ) (hY : 5 ≤ Y) (hS : S ⊆ GapMult.labels Y)
    (hq : ∀ l ∈ S, (F l).q i = faceQ i l) (hu : Supported Y u)
    (hw : ∀ l ∈ S, (F l).w i p = part p (fun z => u (z+shift i l)*star (u z))) :
    let V := live Y S i
    let I := V.image (shift i)
    let w := fun l => (F l).tailSq (rootN Y) (rootBox Y) s i p (θ l)
    let q := fun l => (F l).q i
    ∃ pick : ℤ → Label, SectionOn V (shift i) I pick ∧
      (∀ l ∈ V, w l ≤ w (pick (shift i l))) ∧
      (∑ l ∈ S, w l ≤ ∑ h ∈ window Y, 4*(GapMult.tau h:ℝ)^2 * selectedWeight I pick w h) ∧
      (∀ h, 0 < selectedQ I pick q h ∧ selectedQ I pick q h ≤ Y^4) ∧
      (∀ h ∈ I, selectedQ I pick q h = faceQ i (pick h) ∧ selectedQ I pick q h ∣ quartic (pick h)) ∧
      ∀ B k : ℕ, 0 < B → 0 < k →
        (((window Y).filter fun h => k < Nat.gcd (selectedQ I pick q h) B).card ≤
          102 * B.divisors.card^4 * rootN Y * (Y+k) / (k*Y)) := by
  classical
  intro V I w q
  have hVS : V ⊆ S := filter_subset ..
  have hVI : V ⊆ GapMult.labels Y := hVS.trans hS
  have hIw : I ⊆ window Y := by
    intro h hh; obtain ⟨l,hl,rfl⟩ := mem_image.mp hh; exact (mem_filter.mp hl).2
  have hfac (l) (hl : l ∈ V) := face_data hY (hVI hl) i
  have hqD (l) (hl : l ∈ V) : q l ∣ quartic l := by
    change (F l).q i ∣ _; rw [hq l (hVS hl)]; exact (hfac l hl).1
  obtain ⟨pick,hpick,hmax,hsum⟩ := max_weighted hVI (leg i) w (fun _ _ => by
    dsimp only [w,Chart.tailSq,meanSq]; positivity)
  refine ⟨pick,hpick,hmax,?_,selectedQ_bounds hpick (pow_pos (by omega) 4) ?_,?_,?_⟩
  · calc _ = ∑ l ∈ V, w l := sum_live S F i p u s θ hu hw
         _ ≤ ∑ h ∈ I, 4*(GapMult.tau h:ℝ)^2*w (pick h) := hsum
         _ = ∑ h ∈ I, 4*(GapMult.tau h:ℝ)^2*selectedWeight I pick w h := by
              apply sum_congr rfl; intro h hh; simp only [selectedWeight,if_pos hh]
         _ = _ := sum_subset hIw (fun h _ hh => by simp [selectedWeight,hh])
  · intro l hl; exact ⟨NeZero.pos _, (hq l (hVS hl)).le.trans (hfac l hl).2⟩
  · intro h hh; rw [selectedQ_on hh]
    exact ⟨hq _ (hVS (hpick h hh).1),hqD _ (hpick h hh).1⟩
  · exact fun _ _ hB hk => bad_count hpick q (by omega) hB hk hVI hqD

end E773.LabelTail
