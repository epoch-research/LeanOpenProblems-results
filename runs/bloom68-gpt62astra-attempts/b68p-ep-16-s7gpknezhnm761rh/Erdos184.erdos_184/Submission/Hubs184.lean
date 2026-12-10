import Submission.HubsMass184
import Submission.HubsChoice184

/-! # Choosing hubs for the regular excursions

Choose a uniform core neighbor of each center, independently across distinct
regular trips. Charge possible key mentions to active-left atoms, then delete
all trips hitting any overfull key. Only the trips in `bad` lose their demand
guarantee; their via choices are still valid. -/
namespace EG184
open Finset HubsBuild Label184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u

/-- Every rough decomposition admits valid via choices, with bounded demand
outside at most `t^500` bad excursions. -/
theorem hubs_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Rough F), Nonempty (Hubs D) := by
  classical
  refine ⟨1, ?_⟩
  intro V _ t ht J B P F D
  let s := regularTrips D.rs
  -- Irrelevant coordinates have a single dummy choice; `via` is a total function.
  let choices (a : Tri V) := if a ∈ s then nb J.E J.core a.2.1 else {a.1}
  have nonempty (a : Tri V) : (choices a).Nonempty := by
    by_cases ha : a ∈ s
    · simpa only [choices, if_pos ha] using nb_nonempty D ha
    · simp [choices, ha]
  let p (a : Tri V) := uniform (choices a) (nonempty a)
  let Q (k : Key V) (a : Tri V) (y : ↥(choices a)) := k ∈ hopKeys J B.H a y.val
  let q (k : Key V) := J.W B.Z B.H k / 10^8
  have prob (k : Key V) (a : Tri V) (ha : a ∈ s) :
      (p a).prob (Q k a) = ∑ _y ∈ hits J B.H k a, (J.d a.2.1 : ℝ)⁻¹ := by
    change (uniform (choices a) (nonempty a)).prob _ = _
    rw [uniform_prob (choices a) (nonempty a) (fun y => k ∈ hopKeys J B.H a y)]
    simp only [choices, if_pos ha, hits, Scene.d]
    exact sum_congr (filter_congr_decidable ..) fun _ _ => rfl
  have gap (k : Key V) (hk : k ∈ J.keys B.H) : 4 * (∑ a ∈ s, (p a).prob (Q k a)) ≤ q k := by
    rw [sum_congr rfl (prob k)]
    have h := fractional_load D hk
    have hw : 0 ≤ J.W B.Z B.H k := Smoothing.mass_nonneg J _
    dsimp only [q, s]
    linarith only [h, hw]
  obtain ⟨f,bad,few,load⟩ := choose_trim p s (J.keys B.H) Q q gap
  refine ⟨{
    via := fun a => (f a).val
    bad := bad
    few := few.trans (B.count.trans (Nat.pow_le_pow_right ht (by decide)))
    valid := ?_
    demand := ?_ }⟩
  · intro a ha
    have h : a ∈ s := ha
    simpa only [choices, if_pos h] using (f a).property
  · intro k hk
    rw [mul_comm]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^8)).mp
    apply le_trans _ (load k hk)
    exact Nat.cast_le.mpr (congrArg card (filter_congr_decidable ..)).ge

end EG184
