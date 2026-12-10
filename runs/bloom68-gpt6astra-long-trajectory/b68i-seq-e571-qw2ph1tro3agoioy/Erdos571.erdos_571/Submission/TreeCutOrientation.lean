import Submission.TreeCutForest

/-!
# Individually prescribed bipartite orientations

The oriented law is twice the ordinary stationary weight on color-respecting
assignments, and zero elsewhere. It is normalized, has exact oriented
connected-subtree marginals, and has the same `choose(v,2)/d` collision bound,
not twice that bound. The latter is proved by rooted leaf summation with the
color-conditioned stationary initial distribution.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph StationaryTree
universe u
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A specified Boolean bipartition, not an unspecified choice of orientation. -/
def ProperColor {X : Type*} (H : SimpleGraph X) (side : X → Bool) : Prop :=
  ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y

lemma bool_edge_match (a b c d : Bool) (hab : a ≠ b) (hcd : c ≠ d) :
    (a = c ↔ b = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Each host color has exactly half the stationary mass, even in an
irregular or disconnected bipartite host. -/
lemma pi_color_half [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    (side : V → Bool) (hside : ProperColor G side) (a : Bool) :
    (∑ v : V, if side v = a then pi G v else 0) = 1/2 := by
  have hpoint (x y : V) :
      (if side x = a then pi G x * transition G x y else 0) =
        if side y ≠ a then pi G x * transition G x y else 0 := by
    by_cases ha : G.Adj x y
    · have hh : side x = a ↔ side y ≠ a := by
        have hn := hside ha
        cases hx : side x <;> cases hy : side y <;> cases a <;> simp_all
      simp only [hh]
    · simp [transition_of_not_adj G ha]
  have hrow (x : V) :
      (∑ y : V, if side x = a then pi G x * transition G x y else 0) =
        if side x = a then pi G x else 0 := by
    by_cases hx : side x = a <;> simp [hx, ← Finset.mul_sum, sum_transition G hG]
  have hcol (y : V) :
      (∑ x : V, if side y ≠ a then pi G x * transition G x y else 0) =
        if side y ≠ a then pi G y else 0 := by
    by_cases hy : side y = a <;> simp [hy, stationary G hG]
  have hflow : (∑ x : V, if side x = a then pi G x else 0) =
      ∑ y : V, if side y ≠ a then pi G y else 0 := by
    simp_rw [← hrow, hpoint]
    rw [Finset.sum_comm]
    simp_rw [hcol]
  have ht : (∑ v : V, if side v = a then pi G v else 0) +
      (∑ v : V, if side v ≠ a then pi G v else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ v : V, pi G v := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : side v = a <;> simp [h]
      _ = 1 := sum_pi G hG
  linarith

lemma sum_two_pi_color [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    (side : V → Bool) (hside : ProperColor G side) (a : Bool) :
    eventMass (fun v => 2 * pi G v) (fun v => side v = a) = 1 := by
  unfold eventMass
  calc
    _ = 2 * ∑ v : V, if side v = a then pi G v else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : side v = a <;> simp [h]
    _ = 1 := by rw [pi_color_half G hG side hside]; norm_num

section Anchored
variable {W : Type u}

/-- Twice the tree weight on an event at the growth root. -/
def anchorWeight [Fintype W] (T : SimpleGraph W) (r : W) (P : V → Prop) (φ : W → V) : ℝ :=
  if P (φ r) then 2 * weight G T φ else 0

lemma anchorWeight_nonneg [Fintype W] (T : SimpleGraph W) (r : W) (P : V → Prop) (φ : W → V) :
    0 ≤ anchorWeight G T r P φ := by
  unfold anchorWeight
  split_ifs <;> positivity [weight_nonneg G T φ]

lemma anchorWeight_extend (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (hl : Leaf T v p) (r : Without v)
    (P : V → Prop) (a : V) (ψ : Without v → V) :
    anchorWeight G T r.val P (extend v a ψ) =
      anchorWeight G (prune T v) r P ψ * transition G (ψ ⟨p, hl.ne.symm⟩) a := by
  simp only [anchorWeight, extend_other, weight_extend G hG hl]
  split_ifs <;> ring

lemma sum_anchorWeight [Nonempty V] (hG : ∀ v, 0 < G.degree v) (P : V → Prop)
    (hP : eventMass (fun v => 2 * pi G v) P = 1)
    {T : SimpleGraph W} {r : W} (g : Growth T r) :
    ∀ [Fintype W], ∑ φ : W → V, anchorWeight G T r P φ = 1 := by
  induction g with
  | singleton r hr =>
    intro _
    let : Unique _ := ⟨⟨r⟩, hr⟩
    simp only [anchorWeight, weight_singleton G _ _ r]
    exact ((Equiv.funUnique _ V).sum_comp (fun a => if P a then 2*pi G a else 0)).trans hP
  | @leaf W T v p hl r old ih =>
    intro _
    rw [sum_assignments v]
    simp_rw [anchorWeight_extend G hG hl r P, ← Finset.mul_sum, sum_transition G hG, mul_one]
    convert ih using 2
    ext φ
    simp

lemma anchor_restrict_leaf (hG : ∀ v, 0 < G.degree v) [Fintype W]
    {T : SimpleGraph W} {v p : W} (hl : Leaf T v p) (r : Without v)
    (P : V → Prop) (E : (Without v → V) → Prop) :
    eventMass (anchorWeight G T r.val P) (fun φ => E (fun w => φ w.val)) =
      eventMass (anchorWeight G (prune T v) r P) E := by
  unfold eventMass
  rw [sum_assignments v]
  simp only [extend_restrict, anchorWeight_extend G hG hl r P]
  apply Finset.sum_congr rfl
  intro ψ _
  by_cases he : E ψ <;> simp [he, ← Finset.mul_sum, sum_transition G hG]

lemma anchor_collision_leaf [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (P : V → Prop) (hP : eventMass (fun v => 2 * pi G v) P = 1)
    [Fintype W] {T : SimpleGraph W} {v p : W} (hl : Leaf T v p)
    (r : Without v) (g : Growth (prune T v) r) (b : W) (hb : b ≠ v) :
    eventMass (anchorWeight G T r.val P) (fun φ => φ v = φ b) ≤ d⁻¹ := by
  have heq : eventMass (anchorWeight G T r.val P) (fun φ => φ v = φ b) =
      ∑ ψ : Without v → V, anchorWeight G (prune T v) r P ψ *
        transition G (ψ ⟨p, hl.ne.symm⟩) (ψ ⟨b, hb⟩) := by
    unfold eventMass
    rw [sum_assignments v]
    apply Finset.sum_congr rfl
    intro ψ _
    simp only [extend_at, extend_other v _ ψ ⟨b, hb⟩, anchorWeight_extend G hG hl r P]
    simp
  rw [heq]
  calc
    _ ≤ ∑ ψ : Without v → V, anchorWeight G (prune T v) r P ψ * d⁻¹ :=
      Finset.sum_le_sum fun ψ _ => mul_le_mul_of_nonneg_left
        (transition_le_inv G hd hmin _ _) (anchorWeight_nonneg G _ _ _ _)
    _ = d⁻¹ := by
      rw [← Finset.sum_mul]
      have hs : (∑ ψ : Without v → V, anchorWeight G (prune T v) r P ψ) = 1 := by
        convert sum_anchorWeight G hG P hP g using 2
        ext φ
        simp
      rw [hs, one_mul]

/-- Root-conditioned collision control: the constant does not double. -/
lemma anchor_collision_pair [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (P : V → Prop) (hP : eventMass (fun v => 2 * pi G v) P = 1)
    {T : SimpleGraph W} {r : W} (g : Growth T r) :
    ∀ [Fintype W] (a b : W), a ≠ b →
      eventMass (anchorWeight G T r P) (fun φ => φ a = φ b) ≤ d⁻¹ := by
  induction g with
  | singleton r hr => intro _ a b hab; exact (hab ((hr a).trans (hr b).symm)).elim
  | @leaf W T v p hl r old ih =>
    intro _ a b hab
    by_cases ha : a = v
    · subst a
      exact anchor_collision_leaf G hG hd hmin P hP hl r old b hab.symm
    · by_cases hb : b = v
      · subst b
        rw [eventMass_congr (anchorWeight G T r.val P)
          (fun φ => eq_comm (a := φ a) (b := φ v))]
        exact anchor_collision_leaf G hG hd hmin P hP hl r old a ha
      · have he := anchor_restrict_leaf G hG hl r P (fun ψ => ψ ⟨a, ha⟩ = ψ ⟨b, hb⟩)
        apply he.le.trans
        convert ih ⟨a, ha⟩ ⟨b, hb⟩ (fun he => hab (congrArg Subtype.val he)) using 1 <;>
          first | rfl | (unfold eventMass; congr 1; ext φ; simp)

end Anchored

section Colors
variable {W : Type u} {A : Type*}

/-- On a supported assignment, agreement of the two proper colorings
propagates along every source path. -/
lemma color_match_reachable {T : SimpleGraph W} (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) {φ : W → V} (hh : IsHom G T φ)
    {a b : W} (hr : T.Reachable a b) : side (φ a) = σ a ↔ side (φ b) = σ b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    exact (bool_edge_match _ _ _ _ (hside (hh hab)) (hσ hab)).trans ih

lemma all_colors_iff_at {T : SimpleGraph W} (hT : T.Connected)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    {φ : W → V} (hh : IsHom G T φ) (r : W) :
    (∀ w, side (φ w) = σ w) ↔ side (φ r) = σ r := by
  refine ⟨fun h => h r, ?_⟩
  intro h w
  exact (color_match_reachable G side σ hside hσ hh (hT r w)).mp h

/-- Oriented atoms retain all correlations and are not renormalized on injectivity. -/
def orientedWeight [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (φ : W → V) : ℝ := if ∀ w, side (φ w) = σ w then 2 * weight G T φ else 0

/-- The law for this one recorded orientation. Swapping `σ` gives the other. -/
def orientedProb [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (E : (W → V) → Prop) : ℝ := eventMass (orientedWeight G T side σ) E

lemma orientedWeight_nonneg [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (φ : W → V) : 0 ≤ orientedWeight G T side σ φ := by
  unfold orientedWeight
  split_ifs <;> positivity [weight_nonneg G T φ]

lemma orientedWeight_eq_anchor [Fintype W] {T : SimpleGraph W} (hT : T.Connected)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (r : W) (φ : W → V) :
    orientedWeight G T side σ φ = anchorWeight G T r (fun v => side v = σ r) φ := by
  by_cases hh : IsHom G T φ
  · unfold orientedWeight anchorWeight
    simp only [all_colors_iff_at G hT side σ hside hσ hh r]
    by_cases hr : side (φ r) = σ r <;> simp [hr]
  · simp [orientedWeight, anchorWeight, weight_of_not_hom G hh]

lemma sum_orientedWeight [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) :
    ∑ φ : W → V, orientedWeight G T side σ φ = 1 := by
  let r : W := Classical.choice hT.connected.nonempty
  obtain ⟨g⟩ := exists_growth hT r
  simp_rw [orientedWeight_eq_anchor G hT.connected side σ hside hσ r]
  exact sum_anchorWeight G hG _ (sum_two_pi_color G hG side hside (σ r)) g

lemma orientedProb_congr [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    {E F : (W → V) → Prop} (h : ∀ φ, E φ ↔ F φ) :
    orientedProb G T side σ E = orientedProb G T side σ F := eventMass_congr _ h

lemma orientedProb_mono [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    {E F : (W → V) → Prop} (h : ∀ φ, E φ → F φ) :
    orientedProb G T side σ E ≤ orientedProb G T side σ F :=
  eventMass_mono (orientedWeight_nonneg G T side σ) h

lemma orientedProb_nonneg [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (E : (W → V) → Prop) : 0 ≤ orientedProb G T side σ E :=
  eventMass_nonneg (orientedWeight_nonneg G T side σ) E

lemma orientedProb_eq_two [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (E : (W → V) → Prop) :
    orientedProb G T side σ E = 2 * prob G T (fun φ => (∀ w, side (φ w) = σ w) ∧ E φ) := by
  simp only [orientedProb, prob, eventMass, orientedWeight]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro φ _
  by_cases hc : ∀ w, side (φ w) = σ w <;> by_cases he : E φ <;> simp [hc, he]

lemma orientedProb_le_two [Fintype W] (T : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (E : (W → V) → Prop) : orientedProb G T side σ E ≤ 2 * prob G T E := by
  rw [orientedProb_eq_two]
  exact mul_le_mul_of_nonneg_left (prob_mono G T (fun _ h => h.2)) (by norm_num)

lemma oriented_collision_pair [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) (a b : W) (hab : a ≠ b) :
    orientedProb G T side σ (fun φ => φ a = φ b) ≤ d⁻¹ := by
  let r : W := Classical.choice hT.connected.nonempty
  obtain ⟨g⟩ := exists_growth hT r
  unfold orientedProb
  have he : orientedWeight G T side σ = anchorWeight G T r (fun v => side v = σ r) :=
    funext (orientedWeight_eq_anchor G hT.connected side σ hside hσ r)
  rw [he]
  exact anchor_collision_pair G hG hd hmin _ (sum_two_pi_color G hG side hside (σ r)) g a b hab

/-- Sharp full-source collision allowance in either individually prescribed orientation. -/
theorem oriented_collision_le_choose [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) :
    orientedProb G T side σ (fun φ => ¬Function.Injective φ) ≤
      (Nat.choose (Fintype.card W) 2 : ℝ) / d := by
  have hp (p : CollisionPair W) :
      orientedProb G T side σ (fun φ => (p.val.map φ).IsDiag) ≤ d⁻¹ := by
    rcases p with ⟨p, hpair⟩
    induction p using Sym2.inductionOn with
    | _ a b =>
      simpa only [Sym2.map_mk, Sym2.mk_isDiag_iff] using
        oriented_collision_pair G hG hd hmin hT side σ hside hσ a b (by simpa using hpair)
  calc
    _ = orientedProb G T side σ (fun φ => ∃ p : CollisionPair W, (p.val.map φ).IsDiag) :=
      eventMass_congr _ noninjective_iff_pair
    _ ≤ ∑ p : CollisionPair W, orientedProb G T side σ (fun φ => (p.val.map φ).IsDiag) :=
      eventMass_union_le (orientedWeight_nonneg G T side σ) _
    _ ≤ ∑ _p : CollisionPair W, d⁻¹ := Finset.sum_le_sum fun p _ => hp p
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        show Fintype.card (CollisionPair W) = (Fintype.card W).choose 2 from Sym2.card_subtype_not_diag]
      rfl

/-- Probability equality only needs agreement on supported homomorphisms. -/
lemma prob_congr_on_hom [Fintype W] (T : SimpleGraph W)
    {E F : (W → V) → Prop} (h : ∀ φ, IsHom G T φ → (E φ ↔ F φ)) :
    prob G T E = prob G T F := by
  unfold prob eventMass
  apply Finset.sum_congr rfl
  intro φ _
  by_cases hh : IsHom G T φ
  · have he := h φ hh
    by_cases hE : E φ
    · simp [hE, he.mp hE]
    · have hF : ¬F φ := fun hF => hE (he.mpr hF)
      simp [hE, hF]
  · simp [weight_of_not_hom G hh]

/-- Exact marginal in the orientation *restricted from the actual source*.
There is no ordinary/folded source substitution. -/
theorem orientedProb_subtree (hG : ∀ v, 0 < G.degree v)
    [Fintype W] [Fintype A] {T : SimpleGraph W} {S : SimpleGraph A}
    (hT : T.IsTree) (hS : S.Connected) (e : Copy S T)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (E : (A → V) → Prop) :
    orientedProb G T side σ (fun φ => E (φ ∘ e)) =
      orientedProb G S side (σ ∘ e) E := by
  rw [orientedProb_eq_two, orientedProb_eq_two]
  congr 1
  calc
    _ = prob G T (fun φ => (∀ a, side ((φ ∘ e) a) = (σ ∘ e) a) ∧ E (φ ∘ e)) := by
      apply prob_congr_on_hom G T
      intro φ hh
      have hcolors : (∀ w, side (φ w) = σ w) ↔ ∀ a, side (φ (e a)) = σ (e a) := by
        refine ⟨fun h a => h (e a), ?_⟩
        intro h
        let a : A := Classical.choice hS.nonempty
        exact (all_colors_iff_at G hT.connected side σ hside hσ hh (e a)).mpr (h a)
      exact and_congr hcolors Iff.rfl
    _ = _ := prob_subtree G hG hS hT e
      (fun ψ => (∀ a, side (ψ a) = (σ ∘ e) a) ∧ E ψ)

/-- The oriented injective subtree tail is bounded by its exact ordinary
subtree source in the inherited orientation. -/
theorem oriented_injective_subtree_event_le (hG : ∀ v, 0 < G.degree v)
    [Fintype W] [Fintype A] {T : SimpleGraph W} {S : SimpleGraph A}
    (hT : T.IsTree) (hS : S.Connected) (e : Copy S T)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (E : (A → V) → Prop) :
    orientedProb G T side σ (fun φ => Function.Injective φ ∧ E (φ ∘ e)) ≤
      orientedProb G S side (σ ∘ e) (fun ψ => Function.Injective ψ ∧ E ψ) := by
  calc
    _ ≤ orientedProb G T side σ (fun φ => Function.Injective (φ ∘ e) ∧ E (φ ∘ e)) :=
      eventMass_mono (orientedWeight_nonneg G T side σ)
        (fun φ h => ⟨h.1.comp e.injective, h.2⟩)
    _ = _ := orientedProb_subtree G hG hT hS e side σ hside hσ
      (fun ψ => Function.Injective ψ ∧ E ψ)

section Families
variable {J : Type*} [Fintype J] {B : J → Type*} [∀ j, Fintype (B j)]
    [Fintype W] {T : SimpleGraph W}

theorem oriented_subtree_union_le (hG : ∀ v, 0 < G.degree v)
    (S : ∀ j, SimpleGraph (B j)) (hT : T.IsTree) (hS : ∀ j, (S j).Connected)
    (e : ∀ j, Copy (S j) T) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) (E : ∀ j, (B j → V) → Prop) :
    orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∃ j, E j (φ ∘ e j)) ≤
      ∑ j, orientedProb G (S j) side (σ ∘ e j) (fun ψ => Function.Injective ψ ∧ E j ψ) := by
  calc
    _ = orientedProb G T side σ (fun φ => ∃ j, Function.Injective φ ∧ E j (φ ∘ e j)) :=
      eventMass_congr _ (by
        intro φ
        constructor
        · rintro ⟨hi, j, hj⟩; exact ⟨j, hi, hj⟩
        · rintro ⟨j, hi, hj⟩; exact ⟨hi, j, hj⟩)
    _ ≤ ∑ j, orientedProb G T side σ (fun φ => Function.Injective φ ∧ E j (φ ∘ e j)) :=
      eventMass_union_le (orientedWeight_nonneg G T side σ) _
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      oriented_injective_subtree_event_le G hG hT (hS j) (e j) side σ hside hσ (E j)

/-- Simultaneous clean-source lower bound, with one sharp collision loss. -/
theorem oriented_clean_prob_ge [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (S : ∀ j, SimpleGraph (B j)) (hT : T.IsTree) (hS : ∀ j, (S j).Connected)
    (e : ∀ j, Copy (S j) T) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor T σ) (E : ∀ j, (B j → V) → Prop) :
    1 - (Nat.choose (Fintype.card W) 2 : ℝ) / d -
      ∑ j, orientedProb G (S j) side (σ ∘ e j) (fun ψ => Function.Injective ψ ∧ E j ψ) ≤
        orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∀ j, ¬E j (φ ∘ e j)) := by
  have hc := oriented_collision_le_choose G hG hd hmin hT side σ hside hσ
  have hb := oriented_subtree_union_le G hG S hT hS e side σ hside hσ E
  have ht := eventMass_add_compl (orientedWeight G T side σ) Function.Injective
  rw [sum_orientedWeight G hG hT side σ hside hσ] at ht
  have hp : orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∃ j, E j (φ ∘ e j)) +
      orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∀ j, ¬E j (φ ∘ e j)) =
        orientedProb G T side σ Function.Injective := by
    unfold orientedProb eventMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro φ _
    by_cases hi : Function.Injective φ <;> by_cases he : ∃ j, E j (φ ∘ e j)
    · have hn : ¬(∀ j, ¬E j (φ ∘ e j)) := by
        intro hn
        obtain ⟨j, hj⟩ := he
        exact hn j hj
      simp [hi, he, hn]
    · simp [hi, he, not_exists.mp he]
    · simp [hi]
    · simp [hi]
  change orientedProb G T side σ Function.Injective +
    orientedProb G T side σ (fun φ => ¬Function.Injective φ) = 1 at ht
  linarith

end Families

end Colors
end Erdos571.TreeCut
