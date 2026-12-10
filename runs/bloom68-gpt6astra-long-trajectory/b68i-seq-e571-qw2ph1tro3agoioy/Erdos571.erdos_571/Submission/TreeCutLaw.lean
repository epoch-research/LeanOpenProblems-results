import Submission.StationaryTree

/-!
# Stationary tree cuts by recursive leaf summation

A growth order records each actual tree edge once. `cutEdges` counts precisely
those edges incident with the moving predicate `D`. Delete their transition
factors, but retain the stationary law at an exterior root. The resulting
`envelope` is constant on exterior fibres. Its full sum is `n ^ m`, and each
exterior fibre has exactly `n ^ L` assignments. This proves the cut bound
without applying a nontrivial-tree atom estimate to singleton components.
-/

noncomputable section
open scoped Classical

set_option maxHeartbeats 800000

namespace Erdos571.TreeCut

open Finset SimpleGraph StationaryTree

universe u
variable {W : Type u} {V : Type*}

/-- Number of incident edges, in the actual leaf-growth enumeration. -/
def cutEdges {W : Type u} {T : SimpleGraph W} {r : W} (g : Growth T r) (D : W → Prop) : ℕ :=
  match g with
  | .singleton _ _ => 0
  | @Growth.leaf _ _ v p _ _ old =>
      cutEdges old (fun w => D w.val) + if D v ∨ D p then 1 else 0

/-- Delete incident transitions, not the stationary mass at the exterior root. -/
def envelope [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Type u} {T : SimpleGraph W} {r : W} (g : Growth T r) (D : W → Prop) (φ : W → V) : ℝ :=
  match g with
  | .singleton r _ => pi G (φ r)
  | @Growth.leaf _ _ v p _ _ old =>
      envelope G old (fun w => D w.val) (fun w => φ w.val) *
        if D v ∨ D p then 1 else transition G (φ p) (φ v)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma envelope_nonneg {T : SimpleGraph W} {r : W} (g : Growth T r)
    (D : W → Prop) (φ : W → V) : 0 ≤ envelope G g D φ := by
  induction g with
  | singleton r hr => exact pi_nonneg G _
  | @leaf W T v p h r old ih =>
    exact mul_nonneg (ih _ _) (by split_ifs; positivity; exact transition_nonneg G _ _)

/-- Only exterior coordinates affect the envelope. The root must be exterior. -/
lemma envelope_ext {T : SimpleGraph W} {r : W} (g : Growth T r)
    (D : W → Prop) (hr : ¬D r) (φ ψ : W → V)
    (h : ∀ w, ¬D w → φ w = ψ w) : envelope G g D φ = envelope G g D ψ := by
  induction g with
  | singleton r _ => exact congrArg (pi G) (h r hr)
  | @leaf W T v p hl r old ih =>
    dsimp only [envelope]
    rw [ih (fun w => D w.val) hr (fun w => φ w.val) (fun w => ψ w.val)
      (fun w hw => h w.val hw)]
    by_cases hc : D v ∨ D p
    · simp [hc]
    · rw [if_neg hc, if_neg hc, h v (fun hv => hc (Or.inl hv)),
        h p (fun hp => hc (Or.inr hp))]

/-- A pointwise cut estimate. No conditional bridge-atom assertion is used. -/
lemma weight_le_envelope (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) {T : SimpleGraph W} {r : W}
    (g : Growth T r) : ∀ [Fintype W] (D : W → Prop) (φ : W → V),
    weight G T φ ≤ envelope G g D φ / d ^ cutEdges g D := by
  induction g with
  | singleton r hr =>
    intro _ D φ
    let : Subsingleton _ := ⟨fun a b => (hr a).trans (hr b).symm⟩
    simp [cutEdges, envelope, weight_singleton G _ φ r]
  | @leaf W T v p hl r old ih =>
    intro _ D φ
    rw [weight_leaf G hG hl]
    have hi := ih (fun w => D w.val) (fun w => φ w.val)
    by_cases hc : D v ∨ D p
    · simp only [cutEdges, envelope, if_pos hc, mul_one, pow_succ]
      calc
        _ ≤ (envelope G old (fun w => D w.val) (fun w => φ w.val) /
            d ^ cutEdges old (fun w => D w.val)) * d⁻¹ :=
          mul_le_mul hi (transition_le_inv G hd hmin _ _)
            (transition_nonneg G _ _) (div_nonneg (envelope_nonneg G _ _ _) (pow_nonneg hd.le _))
        _ = _ := by ring
    · simp only [cutEdges, envelope, if_neg hc, add_zero]
      calc
        _ ≤ (envelope G old (fun w => D w.val) (fun w => φ w.val) /
            d ^ cutEdges old (fun w => D w.val)) * transition G (φ p) (φ v) :=
          mul_le_mul_of_nonneg_right hi (transition_nonneg G _ _)
        _ = _ := by ring

/-- Every deleted transition contributes one counting-measure factor `n`.
The base case is the *stationary* singleton law, whose sum is one. -/
lemma sum_envelope [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {T : SimpleGraph W} {r : W} (g : Growth T r) :
    ∀ [Fintype W] (D : W → Prop),
      ∑ φ : W → V, envelope G g D φ = (Fintype.card V : ℝ) ^ cutEdges g D := by
  induction g with
  | singleton r hr =>
    intro _ D
    let : Unique _ := ⟨⟨r⟩, hr⟩
    simp only [envelope, cutEdges, pow_zero]
    exact ((Equiv.funUnique _ V).sum_comp (pi G)).trans (sum_pi G hG)
  | @leaf W T v p hl r old ih =>
    intro _ D
    rw [sum_assignments v]
    have hi := ih (fun w => D w.val)
    by_cases hc : D v ∨ D p
    · simp only [envelope, hc, if_true, mul_one, extend_restrict, cutEdges, if_pos hc]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [pow_succ, mul_comm]
      congr 1
      convert hi using 2
      ext φ
      simp
    · simp only [envelope, hc, if_false, cutEdges, if_neg hc, add_zero,
        extend_restrict, extend_at, extend_other v _ _ ⟨p, hl.ne.symm⟩]
      simp_rw [← Finset.mul_sum, sum_transition G hG, mul_one]
      convert hi using 2
      ext φ
      simp

/-- Moving coordinates, as a finite subtype. -/
abbrev Moving (D : W → Prop) := {w : W // D w}
/-- Exterior coordinates, including isolated components after deletion. -/
abbrev Exterior (D : W → Prop) := {w : W // ¬D w}

/-- The obvious fibre splitting has exactly `n ^ L` moving assignments. -/
lemma sum_of_exterior [Fintype W] (D : W → Prop) (f : (Exterior D → V) → ℝ) :
    (∑ φ : W → V, f (fun w => φ w.val)) =
      (Fintype.card V : ℝ) ^ Fintype.card (Moving D) * ∑ ψ, f ψ := by
  rw [← (Equiv.piEquivPiSubtypeProd D (fun _ => V)).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  have he (x : (Moving D → V) × (Exterior D → V)) :
      (fun w : Exterior D => (Equiv.piEquivPiSubtypeProd D (fun _ => V)).symm x w.val) = x.2 := by
    funext w
    simp [Equiv.piEquivPiSubtypeProd, w.property]
  simp_rw [he]
  simp [Fintype.card_fun]

/-- Extend exterior data arbitrarily on moving vertices. The envelope will
not depend on this arbitrary choice. -/
def fill [Nonempty V] (D : W → Prop) (ψ : Exterior D → V) (w : W) : V :=
  if hw : D w then Classical.choice ‹Nonempty V› else ψ ⟨w, hw⟩

@[simp] lemma fill_exterior [Nonempty V] (D : W → Prop) (ψ : Exterior D → V)
    (w : Exterior D) : fill D ψ w.val = ψ w := by simp [fill, w.property]

/-- Exact exterior envelope sum, in a form that avoids truncated exponents. -/
lemma sum_exterior_envelope [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    [Fintype W] {T : SimpleGraph W} {r : W} (g : Growth T r)
    (D : W → Prop) (hr : ¬D r) :
    (Fintype.card V : ℝ) ^ Fintype.card (Moving D) *
      (∑ ψ : Exterior D → V, envelope G g D (fill D ψ)) =
        (Fintype.card V : ℝ) ^ cutEdges g D := by
  rw [← sum_of_exterior]
  have he (φ : W → V) : envelope G g D (fill D (fun w => φ w.val)) = envelope G g D φ :=
    envelope_ext G g D hr _ _ (fun w hw => by simp [fill, hw])
  simp_rw [he]
  exact sum_envelope G hG g D

/-- Every moving vertex pays for a distinct incident edge when the root is exterior. -/
lemma moving_le_cutEdges {T : SimpleGraph W} {r : W} (g : Growth T r) :
    ∀ [Fintype W] (D : W → Prop), ¬D r → Fintype.card (Moving D) ≤ cutEdges g D := by
  induction g with
  | singleton r hr =>
    intro _ D hd
    have : IsEmpty (Moving D) := ⟨fun w => hd ((hr w.val) ▸ w.property)⟩
    simp [cutEdges]
  | @leaf W T v p hl r old ih =>
    intro _ D hd
    have hi : Fintype.card {w : Without v // D w.val} ≤ cutEdges old (fun w => D w.val) := by
      simpa only [Moving] using ih (fun w => D w.val) hd
    have hc : Fintype.card (Moving D) =
        (if D v then 1 else 0) + Fintype.card {w : Without v // D w.val} := by
      have h := Fintype.sum_eq_add_sum_subtype_ne (fun w : W => if D w then (1 : ℕ) else 0) v
      simpa only [← Finset.card_filter, ← Fintype.card_subtype] using h
    rw [hc, cutEdges]
    by_cases hv : D v
    · simpa [hv, Nat.add_comm] using Nat.add_le_add_right hi 1
    · by_cases hp : D p
      · simpa [hv, hp] using hi.trans (Nat.le_succ _)
      · simpa [hv, hp] using hi

section FibreCounting

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

/-- A finite weighted fibre estimate, with the completion bound explicitly on
selected assignments. It does not assume a bound for conditional probabilities. -/
theorem eventMass_le_fibre (p : Ω → Ξ) (w : Ω → ℝ) (b : Ξ → ℝ)
    (hb : ∀ y, 0 ≤ b y) (E : Ω → Prop) (B : ℕ)
    (hw : ∀ x, E x → w x ≤ b (p x))
    (hB : ∀ y, (Finset.univ.filter (fun x => E x ∧ p x = y)).card ≤ B) :
    eventMass w E ≤ B * ∑ y, b y := by
  rw [eventMass, ← Finset.sum_filter, ← Finset.sum_fiberwise (g := p)]
  calc
    _ ≤ ∑ y : Ξ, B * b y := by
      apply Finset.sum_le_sum
      intro y _
      have he : (Finset.univ.filter E).filter (fun x => p x = y) =
          Finset.univ.filter (fun x => E x ∧ p x = y) := by ext x; simp
      rw [he]
      calc
        _ ≤ ∑ _x ∈ (Finset.univ.filter (fun x => E x ∧ p x = y)), b y := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨_, hE, hp⟩ := Finset.mem_filter.mp hx
          simpa only [hp] using hw x hE
        _ = ((Finset.univ.filter (fun x => E x ∧ p x = y)).card : ℝ) * b y := by simp
        _ ≤ B * b y := mul_le_mul_of_nonneg_right (by exact_mod_cast hB y) (hb y)
    _ = _ := (Finset.mul_sum _ _ _).symm

end FibreCounting

/-- Generic selected-completion tree-cut bound. Here `m` is the number of
incident edges and `L` is the number of moving vertices. Singleton exterior
components are permitted; only the exterior as a whole must be nonempty. -/
theorem prob_le_cut [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype W] {T : SimpleGraph W} {r : W} (g : Growth T r)
    (D : W → Prop) (hr : ¬D r) (E : (W → V) → Prop) (B : ℕ)
    (hB : ∀ ψ : Exterior D → V,
      (Finset.univ.filter (fun φ : W → V => E φ ∧ (fun w => φ w.val) = ψ)).card ≤ B) :
    prob G T E ≤ B * (Fintype.card V : ℝ) ^
      (cutEdges g D - Fintype.card (Moving D)) / d ^ cutEdges g D := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := sum_exterior_envelope G hG g D hr
  have hm := moving_le_cutEdges g D hr
  have hs : (∑ ψ : Exterior D → V, envelope G g D (fill D ψ)) =
      (Fintype.card V : ℝ) ^ (cutEdges g D - Fintype.card (Moving D)) := by
    apply (mul_left_cancel₀ (ne_of_gt (pow_pos hn (Fintype.card (Moving D)))))
    rw [he, ← pow_add, Nat.add_sub_of_le hm]
  calc
    prob G T E ≤ B * ∑ ψ : Exterior D → V, envelope G g D (fill D ψ) / d ^ cutEdges g D := by
      refine eventMass_le_fibre (fun φ : W → V => fun w : Exterior D => φ w.val)
        (weight G T) (fun ψ => envelope G g D (fill D ψ) / d ^ cutEdges g D)
        (fun _ => div_nonneg (envelope_nonneg G g D _) (pow_nonneg hd.le _)) E B ?_ ?_
      · intro φ _
        have heq := envelope_ext G g D hr φ (fill D (fun w => φ w.val))
          (fun w hw => by simp [fill, hw])
        rw [← heq]
        exact weight_le_envelope G hG hd hmin g D φ
      · intro ψ
        convert hB ψ using 2
        ext φ
        simp
    _ = _ := by rw [← Finset.sum_div, hs, mul_div_assoc]

end Erdos571.TreeCut
