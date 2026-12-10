import Submission.E101.Weld.ArithmeticRows
import Submission.E101.Weld.ArithmeticCalibration
import Submission.E101.Weld.ArithmeticFlags

/-! # Relative control on a second pass, without hypothetical local gauges

Use one homogeneous size reading per wire and place in the common rational
reference. Subtract the common log matrix mass in each block. Slots missed
at a place cost one moving characteristic-zero slice. The client can pick
the second breadth and load budgets *after* fixing the first `S`. -/
namespace E101.Weld.Arithmetic
open Finset Matrix Local Function Real
open scoped Classical NumberField
universe u v
noncomputable section
variable {K W P τ I : Type*} [Field K] [NumberField K] {m b : ℕ}

def reading (S : Finset (Prime K)) (x : Vec m K) : LogSpace S := fun w => log (size (abv S w) x)

theorem reading_smul (S : Finset (Prime K)) (d : Kˣ) {x : Vec m K} (hx : x ≠ 0) :
    reading S ((d:K) • x) = reading S x + logs S (d:K) := by
  funext w; dsimp only [reading,logs,Pi.add_apply]; rw [size_smul,log_mul ((abv S w).pos d.ne_zero).ne' (size_pos _ hx).ne',add_comm]

/-- All finite and infinite places on the second pass, with no assumption
of integrality, or even bounded eccentricity, of its matrix. -/
theorem second_block [NeZero m] (S : Finset (Prime K)) (C : Catalogue τ I K m) (broad : C.Broad b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {W : Type u} {P : Type v} (R : Table K W P m) (B : Block C R.q), ∃ bad : Finset W,
      bad ⊆ B.wires ∧ bad.card ≤ Fintype.card (Places S)*b ∧ ∀ p, B.Covers R p →
      (∀ w, R.On p w → w ∉ bad) → ∀ k j,
        ‖logs S (R.raw p k j : K) + reading S (R.q (R.input p j)) - reading S (R.q (R.output p k))‖ ≤ M := by
  obtain ⟨H,hH,flags⟩ := catalogue_flags C broad (abv S)
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun c : literals C => ‖logs S (c : K)‖)
  let D := max 0 L
  have hD : 0 ≤ D := le_max_left ..
  refine ⟨D+2*H,by linarith,?_⟩
  intro W P R B
  let good (w : Places S) (n : W) := 0 < size (abv S w) ((B.matrix : Mat m K).mulVec (B.x n)) ∧
    |reading S ((B.matrix : Mat m K).mulVec (B.x n)) w - log (mass (abv S w) (B.matrix : Mat m K))| ≤ H
  let cut (w : Places S) := B.wires.filter fun n => ¬ good w n
  let bad := univ.biUnion cut
  have count (w : Places S) : (cut w).card ≤ b := by
    apply le_trans _ (flags B.key B.key.property w B.matrix)
    exact card_le_card_of_injOn B.slot (fun n hn => mem_filter.mpr ⟨B.maps (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
      (B.inj.mono (filter_subset ..))
  refine ⟨bad,fun n hn => ?_,?_,?_⟩
  · obtain ⟨w,_,h⟩ := mem_biUnion.mp hn; exact (mem_filter.mp h).1
  · calc _ ≤ ∑ w, (cut w).card := card_biUnion_le
         _ ≤ ∑ _w : Places S, b := sum_le_sum fun w _ => count w
         _ = _ := by simp
  intro p cover avoid k j
  let i := R.input p j
  let o := R.output p k
  let a := R.weight (fun n => (B.scale n)⁻¹) p k j
  let placed (n : W) := (B.matrix : Mat m K).mulVec (B.x n)
  have pass (n) (hn : R.On p n) (w : Places S) : good w n := by
    by_contra h; exact avoid n hn (mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨cover n hn,h⟩⟩)
  have ri (n) (hn : R.On p n) : reading S (R.q n) = reading S (placed n) + logs S (B.scale n : K) := by
    have e := B.placed n (cover _ hn); rw [e]; apply reading_smul
    intro h; apply R.nz n; rw [e,h,smul_zero]
  have ai : R.On p i := Or.inl ⟨_,rfl⟩
  have ao : R.On p o := Or.inr ⟨_,rfl⟩
  have raw : R.raw p k j = a * B.scale o / B.scale i := by
    simp [a,Table.weight,i,o,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rw [raw,ri i ai,ri o ao,intrinsic_rescale]
  have bound : ‖logs S (a : K)‖ ≤ D := (hL (Set.mem_range_self (⟨(a : K),B.literal cover k j⟩ : literals C))).trans (le_max_right ..)
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ D+2*H)).mpr; intro w
  have ac := (abs_le.mp <| (norm_le_pi_norm (logs S (a : K)) w).trans bound)
  have hi := abs_le.mp (pass i ai w).2; have ho := abs_le.mp (pass o ao w).2
  change |logs S (a : K) w + reading S (placed i) w - reading S (placed o) w| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end E101.Weld.Arithmetic
