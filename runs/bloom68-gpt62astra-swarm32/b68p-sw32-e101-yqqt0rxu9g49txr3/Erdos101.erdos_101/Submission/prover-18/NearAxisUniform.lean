import Submission.NearAxisEntropy

/-!
# Ambient uniform restrictions and support-local entropy splitting

A node is a finset of a *fixed* finite event type. `uniformOn` has mass zero
off the node. Tagging a determining label by the cut bit costs no entropy on
the parent or its conditional laws, even if the determination fails outside
the node. This allows direct use of `ordered_splitLoss_ge_of_pairs`.
-/

namespace Erdos101.EntropySplit.Law

noncomputable section
open Finset
open scoped Classical BigOperators
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem ext_mass {p q : Law α} (h : ∀ a, p a = q a) : p = q := by
  cases p; cases q; exact (Law.mk.injEq ..).mpr (funext h)

/-- Normalized counting measure on a nonempty subset, as a law on the
original event space, not on a varying event subtype. -/
def uniformOn (s : Finset α) (hs : s.Nonempty) : Law α where
  mass a := if a ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg a := ite_nonneg (by positivity) le_rfl
  total := by
    rw [sum_ite_mem_eq]; simp [nsmul_eq_mul, hs.card_ne_zero]

theorem uniformOn_apply {s : Finset α} (hs : s.Nonempty) (a : α) :
    uniformOn s hs a = if a ∈ s then (s.card : ℝ)⁻¹ else 0 := rfl

theorem uniformOn_pos {s : Finset α} (hs : s.Nonempty) (a : α) :
    0 < uniformOn s hs a ↔ a ∈ s := by
  by_cases h : a ∈ s <;> simp [uniformOn_apply, h, hs.card_pos]

theorem uniformOn_entropy (s : Finset α) (hs : s.Nonempty) :
    (uniformOn s hs).entropy = Real.log (s.card : ℝ) := by
  have he := (uniformOn s hs).expect_congr_of_support
    (f := fun a => Real.log (uniformOn s hs a)) (g := fun _ => Real.log (s.card : ℝ)⁻¹)
    (fun a ha => by rw [uniformOn_apply, if_pos ((uniformOn_pos hs a).mp ha)])
  rw [entropy_eq_neg_expect_log, he, expect_const, Real.log_inv, neg_neg]

theorem uniformOn_map [DecidableEq β] (s : Finset α) (hs : s.Nonempty) (J : α → β) (j : β) :
    (uniformOn s hs).map J j = ((s.filter (fun e => J e = j)).card : ℝ) / s.card := by
  let c := s.filter (fun e => J e = j)
  calc
    _ = ∑ a, if a ∈ c then (s.card : ℝ)⁻¹ else 0 := by
      rw [map_apply]; apply sum_congr rfl; intro a _
      by_cases ha : a ∈ s <;> by_cases hj : J a = j <;> simp [uniformOn_apply, ha, hj, c]
    _ = _ := by rw [sum_ite_mem_eq]; simp [nsmul_eq_mul, div_eq_mul_inv, c]

theorem uniformOn_cond [DecidableEq β] (s : Finset α) (hs : s.Nonempty) (J : α → β) (j : β)
    (hc : (s.filter (fun e => J e = j)).Nonempty) :
    (uniformOn s hs).cond J j = uniformOn _ hc := by
  have hs' : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hc' : ((s.filter (fun e => J e = j)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.card_ne_zero
  have hw : (uniformOn s hs).map J j ≠ 0 := by rw [uniformOn_map]; exact div_ne_zero hc' hs'
  apply ext_mass; intro a
  rw [cond_apply_of_ne_zero _ _ hw, uniformOn_map, uniformOn_apply, uniformOn_apply]
  by_cases ha : a ∈ s <;> by_cases hj : J a = j <;> simp [ha, hj, hs', div_div_eq_mul_div]

/-- Entropy on a finite (possibly non-surjectively used) alphabet. -/
theorem entropy_le_log_card (p : Law α) : p.entropy ≤ Real.log (Fintype.card α : ℝ) := by
  rcases isEmpty_or_nonempty α with hempty | hα
  · have h := p.total; simp at h
  let q := uniformOn (univ : Finset α) univ_nonempty
  have hq (a : α) : q a = (Fintype.card α : ℝ)⁻¹ := by simp [q, uniformOn_apply]
  have h := p.kl_nonneg q (fun a _ => by rw [hq]; positivity)
  rw [kl] at h; simp_rw [hq, Real.log_inv] at h
  rw [expect_const] at h; linarith only [h]

theorem H_le_log_card (p : Law α) (X : α → β) : p.H X ≤ Real.log (Fintype.card β : ℝ) :=
  (p.map X).entropy_le_log_card

/-- A support-cover bound, allowing unused ambient names without paying for them. -/
theorem entropy_le_log_finset (p : Law α) {r : Finset α} (hr : r.Nonempty)
    (h : ∀ a, 0 < p a → a ∈ r) : p.entropy ≤ Real.log (r.card : ℝ) := by
  let q := uniformOn r hr
  have hkl := p.kl_nonneg q (fun a ha => (uniformOn_pos hr a).mpr (h a ha))
  have he := p.expect_congr_of_support (f := fun a => Real.log (q a))
    (g := fun _ => Real.log (r.card : ℝ)⁻¹)
    (fun a ha => by rw [show q a = _ from uniformOn_apply hr a, if_pos (h a ha)])
  rw [kl, he, expect_const, Real.log_inv] at hkl; linarith only [hkl]

theorem uniformOn_H_le_log_finset (s : Finset α) (hs : s.Nonempty) (X : α → β)
    {r : Finset β} (h : ∀ a ∈ s, X a ∈ r) :
    (uniformOn s hs).H X ≤ Real.log (r.card : ℝ) := by
  obtain ⟨a,ha⟩ := hs
  apply entropy_le_log_finset _ ⟨X a, h a ha⟩
  intro b hb
  obtain ⟨e,rfl,he⟩ := ((uniformOn s ⟨a,ha⟩).map_pos_iff X b).mp hb
  exact h e ((uniformOn_pos ⟨a,ha⟩ e).mp he)

/-- Fiber congruence only needs to hold on pairs of positive atoms. -/
theorem H_congr_fibers_on (p : Law α) {X : α → β} {Y : α → γ}
    (h : ∀ a, 0 < p a → ∀ b, 0 < p b → (X a = X b ↔ Y a = Y b)) : p.H X = p.H Y := by
  rw [H_eq_neg_expect_log, H_eq_neg_expect_log]; congr 1
  apply p.expect_congr_of_support; intro a ha
  apply congrArg Real.log
  rw [map_apply, map_apply]; apply sum_congr rfl; intro b _
  rcases (p.nonneg b).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [h b hp a ha]

/-- An individual slot reads a class bit on the support of the law. -/
def DeterminesOn (p : Law α) (X : α → γ) (J : α → β) : Prop :=
  ∀ a, 0 < p a → ∀ b, 0 < p b → X a = X b → J a = J b

theorem H_tag_eq (p : Law α) {X : α → γ} {J : α → β} (h : p.DeterminesOn X J) :
    p.H (fun a => (J a, X a)) = p.H X :=
  p.H_congr_fibers_on (fun a ha b hb => ⟨fun he => congrArg Prod.snd he,
    fun he => Prod.ext (h a ha b hb he) he⟩)

omit [Fintype γ] in
theorem determinesOn_cond (p : Law α) {X : α → γ} {J : α → β} (h : p.DeterminesOn X J) (j : β) :
    (p.cond J j).DeterminesOn X J := by
  rcases (p.map J).nonneg j |>.eq_or_lt with hz | hp
  · rwa [p.cond_of_zero J hz.symm]
  · intro a ha b hb _
    exact (p.mem_support_of_cond_pos J hp ha).1.trans (p.mem_support_of_cond_pos J hp hb).1.symm

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem F_swap_pairs (p : Law α) (X : α → A) (Y : α → B) (U : α → C) (V : α → D) :
    p.F X Y U V = p.F U V X Y := by unfold F; ring

private theorem F_tag (p : Law α) (X : α → A) (Y : α → B) {U : α → C} {V : α → D} {J : α → β}
    (hu : p.DeterminesOn U J) (hv : p.DeterminesOn V J) :
    p.F X Y (fun a => (J a, U a)) (fun a => (J a, V a)) = p.F X Y U V := by
  simp only [F, p.H_tag_eq hu, p.H_tag_eq hv]

/-- `ordered_splitLoss_ge_of_pairs` with support-local determination as well
as support-local comparison. Appending `J` to each determining label enforces
global determination and does not change any entropy entering the loss. -/
theorem ordered_splitLoss_ge_on (p : Law α) {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    {J : α → Bool} (hX : A → ℝ) (hY : B → ℝ) {T : ℝ} (hT : p.F X Y U V ≤ T)
    (hxy : Function.Injective (fun a => (X a, Y a))) (huv : Function.Injective (fun a => (U a, V a)))
    (hU : p.DeterminesOn U J) (hV : p.DeterminesOn V J)
    (hon : ∀ a, 0 < p a → J a = true → hX (X a) < hY (Y a))
    (hoff : ∀ a, 0 < p a → J a = false → hY (Y a) < hX (X a)) :
    orderDrift T * min (p.map J true) (p.map J false) ≤ p.splitLoss J X Y U V := by
  have h := p.ordered_splitLoss_ge_of_pairs (T := T) (J := J) (U := fun a => (J a, U a)) (V := fun a => (J a, V a))
    hX hY ((p.F_tag X Y hU hV).trans_le hT) hxy
    (fun _ _ he => huv (congrArg (fun z : (Bool × C) × (Bool × D) => (z.1.2, z.2.2)) he))
    (fun _ _ he => congrArg Prod.fst he) (fun _ _ he => congrArg Prod.fst he) hon hoff
  have hc (j) := (p.cond J j).F_tag X Y (p.determinesOn_cond hU j) (p.determinesOn_cond hV j)
  simpa only [splitLoss, p.F_tag X Y hU hV, hc] using h

/-- The `Law.F` deficit on a finset, proof-free for use by a recursion.
The empty-set value is defined to be zero, not a law on the empty set. -/
def uniformF (X : α → A) (Y : α → B) (U : α → C) (V : α → D) (s : Finset α) : ℝ :=
  if hs : s.Nonempty then (uniformOn s hs).F X Y U V else 0

theorem uniformF_eq (X : α → A) (Y : α → B) (U : α → C) (V : α → D)
    {s : Finset α} (hs : s.Nonempty) :
    uniformF X Y U V s = (uniformOn s hs).F X Y U V := dif_pos hs

theorem uniformF_swap_pairs (X : α → A) (Y : α → B) (U : α → C) (V : α → D) :
    uniformF X Y U V = uniformF U V X Y := by
  funext s; by_cases hs : s.Nonempty
  · simp only [uniformF, dif_pos hs, F_swap_pairs (uniformOn s hs) X Y U V]
  · simp [uniformF, hs]

end
end Erdos101.EntropySplit.Law

namespace Erdos101.NearAxisGap

open EntropySplit.Law

/-- The unscaled baseline and the low-deficit bonus for a proper split,
in cardinal units; one split must work for every real budget `T`. -/
def SplitBounds {α : Type*} (f : Finset α → ℝ) (s c d : Finset α) : Prop :=
  f c * c.card + f d * d.card ≤ f s * s.card ∧
  ∀ T : ℝ, f s ≤ T → f c * c.card + f d * d.card +
    orderDrift T * min (c.card : ℝ) (d.card : ℝ) ≤ f s * s.card

end Erdos101.NearAxisGap

namespace Erdos101.EntropySplit.Law

noncomputable section
open Finset
open scoped Classical BigOperators
variable {α A B C D : Type*} [Fintype α] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- Convert an ordered split of an ambient uniform restriction into the
cardinality-weighted baseline and charged recurrence. -/
theorem uniform_splitBounds {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    {s : Finset α} (hs : s.Nonempty) (J : α → Bool) (hX : A → ℝ) (hY : B → ℝ)
    (ht : (s.filter (fun e => J e = true)).Nonempty) (hf : (s.filter (fun e => J e = false)).Nonempty)
    (hxy : Function.Injective (fun a => (X a, Y a))) (huv : Function.Injective (fun a => (U a, V a)))
    (hU : ∀ a ∈ s, ∀ b ∈ s, U a = U b → J a = J b)
    (hV : ∀ a ∈ s, ∀ b ∈ s, V a = V b → J a = J b)
    (hon : ∀ a ∈ s, J a = true → hX (X a) < hY (Y a))
    (hoff : ∀ a ∈ s, J a = false → hY (Y a) < hX (X a)) :
    NearAxisGap.SplitBounds (uniformF X Y U V) s
      (s.filter (fun e => J e = true)) (s.filter (fun e => J e = false)) := by
  let p := uniformOn s hs
  let c (j : Bool) := s.filter (fun e => J e = j)
  let f := uniformF X Y U V
  have hne (j : Bool) : (c j).Nonempty := by cases j <;> assumption
  have fs : p.F X Y U V = f s := (uniformF_eq X Y U V hs).symm
  have fc (j : Bool) : (p.cond J j).F X Y U V = f (c j) := by
    rw [show p.cond J j = _ from uniformOn_cond s hs J j (hne j)]
    exact (uniformF_eq X Y U V (hne j)).symm
  have w (j : Bool) : p.map J j * (s.card : ℝ) = (c j).card := by
    rw [show p.map J j = _ from uniformOn_map s hs J j]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs.card_ne_zero)
  have loss : p.splitLoss J X Y U V * s.card =
      f s * s.card - (f (c true) * (c true).card + f (c false) * (c false).card) := by
    rw [splitLoss, expect, Fintype.sum_bool, fs, fc, fc, ← w true, ← w false]; ring
  have charge (T : ℝ) (hT : f s ≤ T) : f (c true) * (c true).card + f (c false) * (c false).card +
      orderDrift T * min ((c true).card : ℝ) ((c false).card : ℝ) ≤ f s * s.card := by
    have h := p.ordered_splitLoss_ge_on hX hY (fs.trans_le hT) hxy huv
      (fun a ha b hb => hU a ((uniformOn_pos hs a).mp ha) b ((uniformOn_pos hs b).mp hb))
      (fun a ha b hb => hV a ((uniformOn_pos hs a).mp ha) b ((uniformOn_pos hs b).mp hb))
      (fun a ha => hon a ((uniformOn_pos hs a).mp ha)) (fun a ha => hoff a ((uniformOn_pos hs a).mp ha))
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) s.card)
    rw [loss, mul_assoc, min_mul_of_nonneg _ _ (Nat.cast_nonneg _), w, w] at h'
    linarith only [h']
  refine ⟨?_, charge⟩
  exact (le_add_of_nonneg_right (mul_nonneg (orderDrift_pos (f s)).le
    (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)))).trans (charge (f s) le_rfl)

end
end Erdos101.EntropySplit.Law
