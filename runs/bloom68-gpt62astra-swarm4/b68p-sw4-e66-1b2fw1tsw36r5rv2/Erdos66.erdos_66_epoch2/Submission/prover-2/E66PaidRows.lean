import Submission.E66PhysicalPay
import Submission.E66RowLocalPolicy

/-! # Native stage bills pay every fixed-row incidence and deleted test -/
noncomputable section
namespace E66PhysicalPay
open E66Layout E66Layout.SitePlan E66Calendar E66RowLocal E66Incidence E66PhysicalGraph E66Far E66NearCaps
variable {P : SitePlan} {C : Shape} {f : Bill} {k x y : ℕ}

theorem AtSite.wrap_link (h : AtSite P C f k x) (sched : P.layout = C.layout)
    {e : Link} (he : e ∈ (P.layout (P.era x)).links) : wrappers P e.bits ≤ f.u k := by
  rw [sched] at he
  rcases C.layout_width he with eq | eq <;> rw [eq]
  · exact h.base
  · exact h.out

theorem AtSite.pos (h : AtSite P C f k x) : 0 < f.u k :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.add_pos_left (by decide : 0 < 1) _) (P.guard_pos _)) h.base

theorem nativeAt (g : Grid P) (pay : Paid P C f) (sched : P.layout=C.layout)
    (hx : AtSite P C f k x) (hy : AtSite P C f k y) :
    Policy.NativeAt P C (P.addr x) (P.addr y) (f.u k) := by
  refine ⟨⟨⟨fun e he => ⟨g.unit _ _,hx.wrap_link sched he⟩,fun e he => ⟨g.unit _ _,hy.wrap_link sched he⟩⟩,?_⟩,hx.pos,hy.base,hy.out⟩
  apply products_of_grid g.pitch (g.axes _) (fun _ _ => g.nonopp _ _ _)
  intro w k x' y' π hX hY axes hi hk old new
  exact g.moved _ _ w k x' y' π _ _ (Nat.mod_lt _ (pay.tag_pos _)) (Nat.mod_lt _ (pay.tag_pos _)) hX hY axes hi hk old new

/-- Twelve distinct physical tests gain six old widths, including the case where
that base width is one. This statement refers to `testedProduct` of the real plan. -/
theorem AtSite.far_tested (hx : AtSite P C f k x) (sched : P.layout=C.layout)
    (active : firstLinks (P.layout (P.era x)) 32 ⊆ P.active (P.era x)) :
    (2:ℝ)^(6*C.w (C.roundOf (P.era x))) ≤ testedProduct P (P.era x) (firstLinks (P.layout (P.era x)) 12) := by
  let w := C.w (C.roundOf (P.era x))
  apply tested_first_gain (b := max 1 (w/2)) (r := 12) (sched ▸ C.layout_regular _) hx.enough _ (fun _ h => h) _ _
  · intro e he
    exact active (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.trans_le (by decide : 12 ≤ 32)⟩)
  · intro e he
    have mem := (Finset.mem_filter.mp he).1
    have hh := hx.primes _ mem
    rw [sched] at mem
    have lo : w ≤ e.bits := by rcases C.layout_width mem with eq | eq <;> rw [eq]; exact C.w_monotone (Nat.le_succ _)
    rcases le_total 1 (w/2) with high | low
    · rw [max_eq_right high]; exact (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right lo)).trans hh.1
    · rw [max_eq_left low,pow_one]; exact (P.isPrime _).two_le
  · have le : w ≤ 2*max 1 (w/2) := by
      dsimp [w,Shape.w]; cases (C.roundOf (P.era x) - C.level (C.roundOf (P.era x))) with
      | zero => decide
      | succ j => rw [pow_succ]; omega
    omega

theorem AtSite.inverse_raw (hx : AtSite P C f k x) :
    (2*f.u k)^(P.layout (P.era x)).links.card ≤ f.b k :=
  (Nat.pow_le_pow_right (by have := hx.pos; omega) (by omega)).trans hx.raw

/-- All ordinary first-coordinate coefficients, even off the eventual size window. -/
theorem all_units (g : Grid P) {n : ℕ} (S : Finset ℕ) (del : Address → Address → Finset Link) :
    E66BiGate.Units P n S del := by
  intro a _ e _ h
  exact g.unit e (P.tag (P.era a) a) ((ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero h))

end E66PhysicalPay
