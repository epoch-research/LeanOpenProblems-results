import Submission.E66RowFactory
import Submission.E66CohortUse

/-!
# Finite costs paid by the two slow clocks

One dyad-wide budget for every old and new row above the quarter prefix.  It includes
both widths of the reference round, even when one of those widths is not represented
in a particular snapshot.  No monotonicity of the AP constants is needed: the maximum
is taken *after* the finite stages are chosen.
-/
noncomputable section
namespace E66PayBudget
open E66Cohort E66RowTags E66Time E66Layout Filter Finset

/-- Maximum reachable tag stage on this dyad, including lookahead. -/
def step (F : Factory {}) (k : ℕ) := F.tag (k.log2+4)+4

def wrapperAt (F : Factory {}) (s : ℕ) := (setting {} F.shape s).h * (1+(F.stage s).gap.C*(setting {} F.shape s).H)

def upper (F : Factory {}) (s : ℕ) := (range (s+5)).sup (wrapperAt F)

def dimAt (F : Factory {}) (s : ℕ) := 2^(F.shape (s+4))

def M (F : Factory {}) (k : ℕ) := 2^(step F k)
def U (F : Factory {}) (k : ℕ) := upper F (step F k)
def D (F : Factory {}) (k : ℕ) := dimAt F (step F k)
def B (F : Factory {}) (k : ℕ) := (2 * U F k)^(26 * D F k+1)
def Pcount (F : Factory {}) (k : ℕ) := 4 * D F k

def rawWrap (F : Factory {}) (b : ℕ) := F.guard b * (1+(2^b)/(F.guard b*F.prime b))

theorem upper_stage (F : Factory {}) {u s : ℕ} (hu : u ≤ s+4) : wrapperAt F u ≤ upper F s :=
  le_sup (mem_range.mpr (by omega))

theorem upper_pos (F : Factory {}) (s : ℕ) : 0 < upper F s := by
  apply lt_of_lt_of_le _ (upper_stage (u:=s) F (by omega))
  exact Nat.mul_pos (setting {} F.shape s).h_pos (by omega)

theorem U_pos (F : Factory {}) (k : ℕ) : 0<U F k := upper_pos ..

theorem D_pos (F : Factory {}) (k : ℕ) : 0<D F k := Nat.two_pow_pos _

theorem M_pos (F : Factory {}) (k : ℕ) : 0<M F k := Nat.two_pow_pos _

theorem B_pos (F : Factory {}) (k : ℕ) : 0<B F k := pow_pos (Nat.mul_pos (by decide) (U_pos ..)) _

/-- For an unfitted tiny width the prime may be too *large*, but that cannot increase
the physical repeat count. Thus the wrapper cap in fact holds on every width. -/
theorem wrap_stage (F : Factory {}) (b : ℕ) : rawWrap F b ≤ wrapperAt F (F.birthTag b) := by
  let S := F.cohort b
  let v := F.spec b
  have lo := (le_max_right _ (S.gap.scale b v.h v.H)).trans
    (S.gap.primeAt_spec b S.lo v.h v.H).2.2.1
  change ((2^b:ℕ):ℝ)/(S.gap.C*v.h*v.H:ℕ) ≤ (F.prime b:ℝ) at lo
  have hl := (div_le_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos S.gap.C_pos v.h_pos) v.H_pos : (0:ℝ) < (S.gap.C*v.h*v.H:ℕ))).mp lo
  have h : 2^b ≤ F.prime b*(S.gap.C*v.h*v.H) := by exact_mod_cast hl
  have hr : (2^b)/(v.h*F.prime b) ≤ S.gap.C*v.H := Nat.div_le_of_le_mul (by nlinarith [h])
  exact Nat.mul_le_mul_left v.h (Nat.add_le_add_left hr 1)

/-- All costs of `M,U,B,J=U^12,Pcount` fit the *existing* native bill squared;
no special extra outer cost and no extra model-pricing hypothesis. -/
theorem fee_le_bill (F : Factory {}) (k : ℕ) :
    (M F k+1)*(B F k+1)*((U F k)^12+1)*(Pcount F k+1) ≤ (nativeCharge {} F.shape F.tape F.stage (step F k))^2 := by
  let s := step F k
  let u := U F k
  let d := D F k
  let p := 4*d+1
  let m := 2^(s+4)
  let y := (2*u+2)^(26*d+1)
  have lm : M F k + 1 ≤ m := by change 2^s+1 ≤ 2^(s+4); rw [pow_add]; have := Nat.two_pow_pos s; omega
  have lb : B F k + 1 ≤ y := Nat.pow_lt_pow_left (by omega) (by simp)
  have ld : 1 ≤ d := D_pos F k
  have lu : u^12+1 ≤ y :=
    (Nat.pow_lt_pow_left (show u<2*u+2 by omega) (by decide : 12 ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
  have lp : Pcount F k + 1 ≤ p^2 := Nat.le_self_pow (by decide) _
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul lm lb) lu) lp
  let x := m*p^2
  have xp : 0<x := Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by omega) _)
  calc
    _ ≤ m*y*y*p^2 := h
    _ = x*y^2 := by dsimp only [x]; ring
    _ ≤ x^2*y^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = _ := (Nat.mul_pow x y 2).symm

private theorem log_grows : Tendsto Nat.log2 atTop atTop := by
  rw [tendsto_atTop]; intro n
  filter_upwards [eventually_ge_atTop (2^n)] with k hk
  exact (Nat.le_log2 (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hk))).mpr hk

theorem paid (inner : ℕ → ℕ) (outer : Charge {}) : let F := tuned inner outer; ∀ᶠ k : ℕ in atTop,
    (M F k+1)*(B F k+1)*((U F k)^12+1)*(Pcount F k+1) ≤ k.log2 := by
  let F := tuned inner outer
  filter_upwards [log_grows.eventually (tuned_outer inner outer)] with k hk
  exact (fee_le_bill F k).trans <| (Nat.pow_le_pow_left (Nat.le_add_right ..) 2).trans (hk (step F k) le_rfl)

theorem count_le (F : Factory {}) {k r : ℕ} (hr : r≤k.log2) : F.schedule.count r ≤ Pcount F k := by
  apply (F.schedule.count_le r).trans (Nat.mul_le_mul_left 4 _)
  apply Nat.pow_le_pow_right (by decide : 0 < 2) (F.shape.mono _)
  change F.tag r ≤ F.tag (k.log2+4)+4+4
  exact (F.tag.mono (by omega : r≤k.log2+4)).trans (by omega)

theorem slot_data (F : Factory {}) (pol : Policy) {k s : ℕ} (hr : F.schedule.roundOf s ≤ k.log2) :
    (F.physical pol).tagMod s ≤ M F k ∧ ((F.physical pol).layout s).links.card ≤ D F k ∧
    ∀ b, F.Seen (F.schedule.roundOf s) b → rawWrap F b ≤ U F k := by
  let r := F.schedule.roundOf s
  have h₁ : F.tag r ≤ step F k := (F.tag.mono (by omega : r≤k.log2+4)).trans (Nat.le_add_right ..)
  have h₂ : F.tag (r+1) ≤ step F k := (F.tag.mono (by omega : r+1≤k.log2+4)).trans (Nat.le_add_right ..)
  refine ⟨Nat.pow_le_pow_right (by decide) h₁, (F.schedule.layout_card s).2.trans ?_,?_⟩
  · apply Nat.pow_le_pow_right (by decide : 0 < 2) (F.shape.mono _)
    exact h₂.trans (Nat.le_add_right ..)
  · intro b hb
    exact (wrap_stage F b).trans (upper_stage F ((F.birthTag_le hb).trans (h₁.trans (Nat.le_add_right ..))))

def inRange (k x : ℕ) := 2^(k/4) ≤ x ∧ x < 2^(k+1)

private theorem quarter_grows : Tendsto (fun k : ℕ ↦ (2:ℕ)^(k/4)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (Nat.tendsto_div_const_atTop (by decide))

/-- Even the right epoch's two reference widths are paid, including an exhausted old
round whose promoted and surviving links happen to all have the same actual width. -/
theorem range_data (F : Factory {}) (pol : Policy) : ∀ᶠ k : ℕ in atTop, ∀ x, inRange k x →
    let s := (F.physical pol).era x; let r := F.schedule.roundOf s
    r ≤ k.log2 ∧ k.log2 < r+6 ∧ (F.physical pol).tagMod s ≤ M F k ∧
    12 ≤ ((F.physical pol).layout s).links.card ∧ ((F.physical pol).layout s).links.card ≤ D F k ∧
    ∀ b, F.Seen r b → rawWrap F b ≤ U F k ∧ 2^(b/2) ≤ F.prime b ∧ F.prime b ≤ 2^b := by
  have hfit := F.round_sites.eventually F.eventually_fit
  have hscale := F.time_geometry.eventually_scale F.level_le F.shape_poly F.count_poly F.spacing_poly
  have hcnt := (F.level_grows.comp F.round_sites).eventually_ge_atTop 4
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hfit.and (hscale.and hcnt))
  filter_upwards [quarter_grows.eventually_ge_atTop N,eventually_ge_atTop 1] with k hk hpos x hx
  obtain ⟨hc,⟨hg,hh'⟩⟩ := hN x (hk.trans hx.1)
  let r := F.schedule.roundOf (F.time.era x)
  have hx0 : 0 < x := (Nat.two_pow_pos _).trans_le hx.1
  have hx₂ := (Nat.log2_lt hx0.ne').mpr hx.2
  have hx₁ := (Nat.le_log2 hx0.ne').mpr hx.1
  have hg₁ : 2*2^r ≤ x.log2 := by simpa only [r,F.round_eq] using hg.1
  have hg₂ : x.log2 ≤ 9*2^r := by simpa only [r,F.round_eq] using hg.2.1
  have hrr : r≤k.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hlog : k.log2 < r+6 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [pow_add]; norm_num; have := Nat.two_pow_pos r; omega
  have lh : 2^4 ≤ F.schedule.d r := Nat.pow_le_pow_right (by decide) hh'
  obtain ⟨p,d,u⟩ := slot_data F pol (s:=F.time.era x) hrr
  refine ⟨hrr,hlog,p,(by decide : 12≤2^4).trans (lh.trans (F.schedule.layout_card _).1),d,?_⟩
  intro b hb
  have ⟨hcost,hf⟩ := hc b hb
  refine ⟨u b hb,F.prime_half_at hb hcost,?_⟩
  have z := ((F.cohort b).gap.repeat_bounds (F.spec b).h_pos (F.spec b).H_pos hf).1
  change F.guard b * F.prime b * (F.spec b).H ≤ 2^b at z
  exact (Nat.le_mul_of_pos_left _ ((F.spec b).h_pos)).trans ((Nat.le_mul_of_pos_right _ (F.spec b).H_pos).trans z)

end E66PayBudget
