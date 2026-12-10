import Mathlib

/-!
# Count information on a finite table of rows

Rows, not label pairs, are the equiprobable atoms. Labels need not form a finite type.
The extensive quantities `entropyMass`, `infoMass` include one copy of the log expression
per row. There are no logarithms of empty fibers in these sums. All logs are natural.
-/

namespace E101.CuspInfo

noncomputable section
open Finset Real
open scoped Classical

variable {ρ α β : Type*}

/-- Rows with a specified reading; for a bit this is a child of the current node. -/
def fiber (s : Finset ρ) (X : ρ → α) (a : α) : Finset ρ := s.filter (X · = a)

@[simp] lemma mem_fiber {s : Finset ρ} {X : ρ → α} {a : α} {r : ρ} :
    r ∈ fiber s X a ↔ r ∈ s ∧ X r = a := mem_filter

lemma fiber_subset (s : Finset ρ) (X : ρ → α) (a : α) : fiber s X a ⊆ s := filter_subset ..

/-- Empirical probability of a label in the uniform row law. Zero on the empty table. -/
def law (s : Finset ρ) (X : ρ → α) (a : α) : ℝ := (fiber s X a).card / (s.card : ℝ)

lemma law_nonneg (s : Finset ρ) (X : ρ → α) (a : α) : 0 ≤ law s X a := by
  unfold law; positivity

lemma law_le_one (s : Finset ρ) (X : ρ → α) (a : α) : law s X a ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [law]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos : (0:ℝ) < s.card)).2
    simpa using (Nat.cast_le (α := ℝ)).2 (card_le_card (fiber_subset s X a))

lemma law_pos {s : Finset ρ} {X : ρ → α} {r : ρ} (hr : r ∈ s) : 0 < law s X (X r) :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨r, mem_fiber.mpr ⟨hr, rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨r, hr⟩))

/-- Average over rows, including repetitions of a label. -/
def rowMean (s : Finset ρ) (f : ρ → ℝ) : ℝ := (∑ r ∈ s, f r) / s.card

lemma sum_law_mul (s : Finset ρ) (X : ρ → α) (A : Finset α) (hA : ∀ r ∈ s, X r ∈ A)
    (f : α → ℝ) : ∑ a ∈ A, law s X a * f a = rowMean s (fun r => f (X r)) := by
  simp only [law, div_mul_eq_mul_div, ← sum_div, rowMean]
  congr 1
  simpa only [fiber, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' hA f

lemma sum_law {s : Finset ρ} (hs : s.Nonempty) (X : ρ → α) (A : Finset α)
    (hA : ∀ r ∈ s, X r ∈ A) : ∑ a ∈ A, law s X a = 1 := by
  simpa [rowMean, (Nat.cast_ne_zero.mpr hs.card_pos.ne' : (s.card : ℝ) ≠ 0)] using
    sum_law_mul s X A hA (fun _ => 1)

lemma sum_fibers {M : Type*} [AddCommMonoid M] (s : Finset ρ) (X : ρ → α) (A : Finset α)
    (hA : ∀ r ∈ s, X r ∈ A) (f : ρ → M) :
    ∑ a ∈ A, ∑ r ∈ fiber s X a, f r = ∑ r ∈ s, f r := sum_fiberwise_of_maps_to hA f

lemma sum_branches {M : Type*} [AddCommMonoid M] (s : Finset ρ) (T : ρ → Bool) (f : ρ → M) :
    (∑ r ∈ fiber s T false, f r) + (∑ r ∈ fiber s T true, f r) = ∑ r ∈ s, f r := by
  simpa only [Fintype.sum_bool, add_comm] using
    sum_fibers s T univ (fun r _ => mem_univ (T r)) f

lemma card_branches (s : Finset ρ) (T : ρ → Bool) :
    (fiber s T false).card + (fiber s T true).card = s.card := by
  simpa using sum_branches s T (fun _ => (1 : ℕ))

/-- The surprisal of an observed label, in log counts. Only evaluated on `r ∈ s`. -/
def surprise (s : Finset ρ) (X : ρ → α) (r : ρ) : ℝ :=
  log s.card - log (fiber s X (X r)).card

lemma surprise_eq_neg_log_law {s : Finset ρ} (X : ρ → α) {r : ρ} (hr : r ∈ s) :
    surprise s X r = - log (law s X (X r)) := by
  have hf : (fiber s X (X r)).Nonempty := ⟨r, mem_fiber.mpr ⟨hr, rfl⟩⟩
  rw [surprise, law, log_div (Nat.cast_ne_zero.mpr hf.card_pos.ne')
    (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨r, hr⟩).ne')]; ring

def joint (X : ρ → α) (Y : ρ → β) (r : ρ) : α × β := (X r, Y r)

def entropyMass (s : Finset ρ) (X : ρ → α) : ℝ := ∑ r ∈ s, surprise s X r

/-- `#s * I_s(X; Y)` with the natural-log convention. -/
def infoMass (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ :=
  entropyMass s X + entropyMass s Y - entropyMass s (joint X Y)

def mutualInfo (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ := infoMass s X Y / s.card

/-- The extensive entropy formula really is the usual mean log likelihood ratio
on observed rows. No full-support assumption on either label alphabet. -/
lemma mutualInfo_eq_log_mean (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    mutualInfo s X Y = rowMean s (fun r => log (law s (joint X Y) (joint X Y r) /
      (law s X (X r) * law s Y (Y r)))) := by
  simp only [mutualInfo, infoMass, entropyMass, rowMean, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl; intro r hr
  rw [surprise_eq_neg_log_law X hr, surprise_eq_neg_log_law Y hr, surprise_eq_neg_log_law _ hr,
    log_div (law_pos hr).ne' (mul_pos (law_pos hr) (law_pos hr)).ne',
    log_mul (law_pos hr).ne' (law_pos hr).ne']; ring

lemma card_mul_mutualInfo (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    s.card * mutualInfo s X Y = infoMass s X Y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [mutualInfo, infoMass, entropyMass]
  · unfold mutualInfo; field_simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']

lemma infoMass_comm (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    infoMass s X Y = infoMass s Y X := by
  rw [infoMass, infoMass, add_comm (entropyMass s X)]
  congr 1
  apply sum_congr rfl; intro r _
  have h : fiber s (joint X Y) (joint X Y r) = fiber s (joint Y X) (joint Y X r) := by
    ext i; simp [joint, and_comm]
  simp only [surprise, h]

lemma mutualInfo_comm (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    mutualInfo s X Y = mutualInfo s Y X := by rw [mutualInfo, mutualInfo, infoMass_comm]

/-- The bit is a function of this slot **on these rows**; no off-node constraint. -/
def Reads (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, X i = X j → T i = T j

lemma reads_of_function {s : Finset ρ} {X : ρ → α} {T : ρ → Bool} (b : α → Bool)
    (h : ∀ i ∈ s, T i = b (X i)) : Reads s X T := by
  intro i hi j hj e; rw [h i hi, h j hj, e]

lemma entropyMass_joint_bit (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) :
    entropyMass s (joint X T) = entropyMass s T +
      entropyMass (fiber s T false) X + entropyMass (fiber s T true) X := by
  have side (b : Bool) : (∑ r ∈ fiber s T b, surprise s (joint X T) r) =
      (∑ r ∈ fiber s T b, surprise s T r) + entropyMass (fiber s T b) X := by
    rw [entropyMass, ← sum_add_distrib]
    apply sum_congr rfl; intro r hr
    have hb := (mem_fiber.mp hr).2
    have e : fiber s (joint X T) (joint X T r) = fiber (fiber s T b) X (X r) := by
      ext i; simp [joint, hb, and_assoc, and_comm]
    simp only [surprise, e, hb]; ring
  unfold entropyMass at ⊢
  rw [← sum_branches s T (surprise s (joint X T)), side, side,
    ← sum_branches s T (surprise s T)]
  unfold entropyMass; ring

/-- Parent receiver/bit information is exactly the receiver entropy drop. -/
lemma infoMass_bit (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) :
    infoMass s X T = entropyMass s X - entropyMass (fiber s T false) X -
      entropyMass (fiber s T true) X := by rw [infoMass, entropyMass_joint_bit]; ring

lemma infoMass_of_reads {s : Finset ρ} {X : ρ → α} {T : ρ → Bool} (h : Reads s X T) :
    infoMass s X T = entropyMass s T := by
  have he : entropyMass s (joint X T) = entropyMass s X := by
    apply sum_congr rfl; intro r hr
    have e : fiber s (joint X T) (joint X T r) = fiber s X (X r) := by
      ext i
      simp only [mem_fiber, joint, Prod.mk.injEq]
      exact ⟨fun ⟨hi, hxy⟩ => ⟨hi, hxy.1⟩, fun ⟨hi, hx⟩ => ⟨hi, hx, h i hi r hr hx⟩⟩
    simp only [surprise, e]
  rw [infoMass, he]; ring

/-- `Y` sends: the charge is information about `X`, not information about `Y`. -/
theorem infoMass_cut_right {s : Finset ρ} (X : ρ → α) {Y : ρ → β} {T : ρ → Bool}
    (h : Reads s Y T) : infoMass s X Y = infoMass s X T +
      infoMass (fiber s T false) X Y + infoMass (fiber s T true) X Y := by
  have hj : Reads s (joint X Y) T := fun i hi j hj e => h i hi j hj (congrArg Prod.snd e)
  have hy := infoMass_of_reads h
  have hxy := infoMass_of_reads hj
  rw [infoMass_bit] at hy hxy
  rw [infoMass_bit]; simp only [infoMass]; linarith

theorem infoMass_cut_left {s : Finset ρ} {X : ρ → α} (Y : ρ → β) {T : ρ → Bool}
    (h : Reads s X T) : infoMass s X Y = infoMass s Y T +
      infoMass (fiber s T false) X Y + infoMass (fiber s T true) X Y := by
  simpa only [infoMass_comm _ Y X] using infoMass_cut_right Y h

lemma entropyMass_eq_zero_of_card_le_one {s : Finset ρ} (h : s.card ≤ 1) (X : ρ → α) :
    entropyMass s X = 0 := by
  apply sum_eq_zero; intro i hi
  have e : fiber s X (X i) = s := filter_eq_self.mpr fun j hj => congrArg X (card_le_one.mp h j hj i hi)
  simp [surprise, e]

lemma infoMass_eq_zero_of_card_le_one {s : Finset ρ} (h : s.card ≤ 1) (X : ρ → α) (Y : ρ → β) :
    infoMass s X Y = 0 := by simp [infoMass, entropyMass_eq_zero_of_card_le_one h]

end
end E101.CuspInfo
