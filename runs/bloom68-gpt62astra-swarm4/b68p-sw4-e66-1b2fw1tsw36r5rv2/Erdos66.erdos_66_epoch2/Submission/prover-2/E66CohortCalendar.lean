import Submission.E66CohortBounds
import Submission.E66Calendar
import Submission.E66Time

/-! A literal `SitePlan` on the physical sorting/promotion calendar, at actual
integer sites. Its era is f79 time lookup, its round decoder is f82's. The
non-native thinning/shift policy is separate from this arithmetic construction. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open E66Layout E66SlopeIDs Filter

structure Policy where
  active : ℕ → Finset Link := fun _ => ∅
  extra : ℕ → Finset Slot := fun _ => ∅
  chance : ℕ → ℕ → unitInterval := fun _ _ => 1

namespace Factory
variable {q : Requests} (F : Factory q)

def schedule : E66Calendar.Shape := ⟨F.level,F.level_le,F.level_step⟩
def time : E66Time.Calendar :=
  ⟨F.schedule.count,fun n => (n+1)^4,fun n u => (F.schedule.snapshot n u).half,
    F.schedule.count_pos, fun _ => pow_pos (Nat.succ_pos _) _⟩

theorem time_geometry : F.time.Geometry F.width where
  band n u _ := F.schedule.snapshot_half_bounds n u
  within n u _ := F.schedule.snapshot_half_step_bounds n u
  seam n := by
    have he := congrArg Layout.half (F.schedule.seam n)
    change _ ≤ _ ∧ (F.schedule.snapshot (n+1) 0).half ≤ _
    exact ⟨he.le,he.symm.le.trans (Nat.le_add_right ..)⟩

theorem round_eq (t : ℕ) : F.schedule.roundOf t = E66Time.round F.time.N t := by
  apply (F.schedule.roundOf_eq_iff ..).mpr
  simpa only [E66Calendar.Shape.first_eq_sum,E66Time.first,time] using (E66Time.round_bounds F.time.N_pos t)

theorem layout_half_eq (t : ℕ) : (F.schedule.layout t).half = F.time.half t := by
  have ht := F.schedule.layout_flat (E66Time.slot_lt F.time.N_pos t)
  have hf : F.schedule.first (E66Time.round F.time.N t) + E66Time.slot F.time.N t = t := by
    simpa only [E66Calendar.Shape.first_eq_sum,E66Time.first,E66Time.flat,time] using E66Time.flat_round_slot F.time.N_pos t
  rw [hf] at ht
  exact congrArg Layout.half ht

theorem period_eq (t : ℕ) : (F.schedule.layout t).period = F.time.Q t := by
  simp only [Layout.period,E66Time.Calendar.Q,F.layout_half_eq]

/-- With `{}` this gives the explicit unshifted, full-price arithmetic host.
Different shift/extra/bias policies use the very same native choices. -/
def physical (z : Policy := {}) : SitePlan :=
  F.sitePlan F.time.era F.schedule.roundOf F.schedule.layout z.active z.extra z.chance

theorem seen_link {t : ℕ} {e : Link} (he : e ∈ (F.schedule.layout t).links) :
    F.Seen (F.schedule.roundOf t) e.bits := F.schedule.layout_width he

theorem row_link {t : ℕ} {e : Link} (he : e ∈ (F.schedule.layout t).links) : row e < (F.spec e.bits).R := by
  have h := F.schedule.layout_indices he
  apply F.row_lt (F.seen_link he) _ h.2
  exact h.1.trans_le (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))

theorem round_next (t : ℕ) : F.schedule.roundOf (t+1) ≤ F.schedule.roundOf t+1 := by
  rw [F.round_eq,F.round_eq]
  rcases F.time.next_cases t with h|h <;> omega

/-- In particular the old bottom guard reads a *successor* tag. Valid on sorts,
promotions, and seams, independent of whether this particular edge survives. -/
theorem guard_next (z : Policy) {t : ℕ} {e : Link} (he : e ∈ ((F.physical z).layout t).links) :
    (F.physical z).tagMod (t+1) ∣ (F.physical z).guard e.bits := F.tag_dvd_guard (F.seen_link he) (F.round_next t)

theorem tag_fits (z : Policy) {t : ℕ} {e : Link} (he : e ∈ ((F.physical z).layout t).links) (a : ℕ) :
    (F.physical z).tag t a < (F.spec e.bits).Q :=
  (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (F.tag_le_pitch (F.seen_link he) (Nat.le_succ _))

/-- Literal natural slope and its Legendre value, at this site's actual tag. -/
theorem physical_sign (z : Policy) {t : ℕ} {e : Link} (he : e ∈ ((F.physical z).layout t).links) (a : ℕ) :
    let P := F.physical z
    let i := P.tag t a
    P.denom e i = (F.cohort e.bits).B + (F.spec e.bits).Q*row e + i ∧
      legendreSym (F.prime e.bits) (P.denom e i) = E66DynamicSigns.sign (F.tape (row e,i)) :=
  ⟨F.den_exact (F.row_link he) (F.tag_fits z he a), F.sign_exact (F.row_link he) (F.tag_fits z he a)⟩

private theorem seen_pow {n b : ℕ} (hb : F.Seen n b) : 2^b.log2 = b := by
  rcases hb with rfl|rfl <;> simp only [width,Nat.log2_two_pow]

private theorem log_between {n b : ℕ} (hb : F.Seen n b) :
    widthExp F.level n ≤ b.log2 ∧ b.log2 ≤ widthExp F.level n + 1 := by
  have hle := F.level_le n; have hm := F.level_mono n.le_succ; have hs := F.level_step n
  rcases hb with rfl|rfl <;> simp only [width,Nat.log2_two_pow,widthExp] <;> omega

/-- Any two simultaneous distinct edges (even when the two binary widths differ)
query distinct sign rows. Within a width a returning identical edge is allowed. -/
theorem row_injective (t : ℕ) : Set.InjOn row (F.schedule.layout t).links := by
  intro e he f hf eq
  obtain ⟨hp,hx,hy⟩ := rowCode_eq_iff.mp eq
  have he' := F.seen_link he; have hf' := F.seen_link hf
  have le := F.log_between he'; have lf := F.log_between hf'
  have equal : e.bits.log2 = f.bits.log2 := by omega
  have bw := (F.seen_pow he').symm.trans ((congrArg (2^·) equal).trans (F.seen_pow hf'))
  obtain ⟨xe,ye⟩ := (F.schedule.layout_regular t).align e he
  obtain ⟨xf,yf⟩ := (F.schedule.layout_regular t).align f hf
  apply Link.ext _ _ bw
  · exact (Nat.div_mul_cancel xe).symm.trans ((congrArg₂ (·*·) hx bw).trans (Nat.div_mul_cancel xf))
  · exact (Nat.div_mul_cancel ye).symm.trans ((congrArg₂ (·*·) hy bw).trans (Nat.div_mul_cancel yf))

theorem round_sites : Tendsto (fun a => F.schedule.roundOf (F.time.era a)) atTop atTop :=
  F.time_geometry.round_era_tendsto.congr (fun a => (F.round_eq (F.time.era a)).symm)

/-- No numerical/geometric hypotheses on era/layout appear in this application.
One statement gives simultaneous full and clipped repeat bounds, the physical
prime lower bound, both rational prime endpoints, and the fitted guard. -/
theorem sized_sites (z : Policy) : ∀ᶠ a : ℕ in atTop, ∀ e ∈ ((F.physical z).layout ((F.physical z).era a)).links,
    let b := e.bits
    let W := 2^b
    let h := F.guard b
    let p := F.prime b
    let H := (F.spec b).H
    let C := (F.cohort b).gap.C
    H ≤ W/(h*p) ∧ W ⌈/⌉ (h*p) ≤ C*H ∧ h ∣ W ∧ 2^(b/2) ≤ p ∧
      (W:ℝ)/(C*h*H:ℕ) ≤ p ∧ (p:ℝ) ≤ (W:ℝ)/(h*H:ℕ) := by
  filter_upwards [F.round_sites.eventually F.eventually_fit] with a ha e he
  have seen := F.seen_link he
  obtain ⟨hs,hf⟩ := ha e.bits seen
  have hrep := (F.cohort _).repeats hf
  exact ⟨hrep.1,hrep.2,(F.cohort _).guard_dvd hf,F.prime_half_at seen hs,(F.cohort _).window hf⟩

/-- Balance capacity also covers rows requested one round ahead, measured at the
*earlier* base-tag precision. This uses actual row IDs, not lookup-table cardinality. -/
theorem near_rows : ∀ᶠ n : ℕ in atTop, ∀ t e, F.schedule.roundOf t ≤ n+1 →
    e ∈ (F.schedule.layout t).links → row e < (F.tag n - 32)/32 := by
  filter_upwards [F.tag.grows.eventually F.rows_fit] with n hn t e ht he
  have h := F.schedule.layout_indices he
  apply lt_of_lt_of_le _ hn
  apply rowCode_lt
  all_goals have hs : F.tag (F.schedule.roundOf t) ≤ F.tag n+4 :=
    (F.tag.within (show F.schedule.roundOf t ≤ n+4 by omega)).trans (by omega)
  all_goals have hle := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (n:=2) (by decide) (F.shape.mono hs))
  · exact h.1.trans_le ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)).trans hle)
  · exact h.2.trans_le hle

end Factory
end E66Cohort
