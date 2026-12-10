import Mathlib

/-! # Extracting infinitely many persistent good primary pins

Pin, site, and window indices are independent. Each star really has both partners
in the selected window; no partition of the true labels by roles is necessary.
-/

noncomputable section
set_option linter.style.openClassical false
namespace Erdos104.CofullPins
open Finset Filter
open scoped Classical BigOperators

variable {V E D : Type*}

/-- Actual site indices in a row at a primary, and the other two true labels. -/
structure Windows (V E D : Type*) where
  window : D → Finset V
  sites : V → D → Finset E
  b : V → E → V
  c : V → E → V
  L : ℕ
  b_mem : ∀ v r e, e ∈ sites v r → b v e ∈ window r
  c_mem : ∀ v r e, e ∈ sites v r → c v e ∈ window r
  b_cap : ∀ v r x, ((sites v r).filter fun e ↦ b v e = x).card ≤ L
  c_cap : ∀ v r x, ((sites v r).filter fun e ↦ c v e = x).card ≤ L

namespace Windows
variable (W : Windows V E D) (P : V → Prop)

def kept (r : D) : Finset V := (W.window r).filter P

def stars (v : V) (r : D) : Finset E := (W.sites v r).filter fun e ↦ P (W.b v e) ∧ P (W.c v e)

@[simp] theorem mem_kept {r : D} {v : V} : v ∈ W.kept P r ↔ v ∈ W.window r ∧ P v := mem_filter
@[simp] theorem mem_stars {v : V} {r : D} {e : E} :
    e ∈ W.stars P v r ↔ e ∈ W.sites v r ∧ P (W.b v e) ∧ P (W.c v e) := mem_filter

theorem b_mem_kept {v : V} {r : D} {e : E} (h : e ∈ W.stars P v r) : W.b v e ∈ W.kept P r :=
  (W.mem_kept P).2 ⟨W.b_mem _ _ _ ((W.mem_stars P).1 h).1, ((W.mem_stars P).1 h).2.1⟩

theorem c_mem_kept {v : V} {r : D} {e : E} (h : e ∈ W.stars P v r) : W.c v e ∈ W.kept P r :=
  (W.mem_kept P).2 ⟨W.c_mem _ _ _ ((W.mem_stars P).1 h).1, ((W.mem_stars P).1 h).2.2⟩

private theorem count_test (R : Finset E) (S : Finset V) (g : E → V) (L : ℕ)
    (m : ∀ x ∈ S, (R.filter fun e ↦ g e = x).card ≤ L) :
    (R.filter fun e ↦ g e ∈ S).card ≤ S.card * L := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter]
  exact (sum_le_sum m).trans_eq (by simp)

/-- The loss bound at a single actual pin. -/
theorem loss_le (v : V) (r : D) : (W.sites v r).card ≤
    (W.stars P v r).card + 2 * W.L * ((W.window r).filter fun x ↦ ¬ P x).card := by
  classical
  let S := (W.window r).filter fun x ↦ ¬ P x
  let T := W.sites v r
  have hsub : (T.filter fun e ↦ ¬ (P (W.b v e) ∧ P (W.c v e))) ⊆
      (T.filter fun e ↦ W.b v e ∈ S) ∪ (T.filter fun e ↦ W.c v e ∈ S) := by
    intro e h
    obtain ⟨he,hp⟩ := mem_filter.1 h
    by_cases h : P (W.b v e)
    · exact mem_union_right _ (mem_filter.2 ⟨he, mem_filter.2 ⟨W.c_mem v r e he, fun hc ↦ hp ⟨h,hc⟩⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨he, mem_filter.2 ⟨W.b_mem v r e he, h⟩⟩)
  have hb := count_test T S (W.b v) W.L (fun x _ ↦ W.b_cap v r x)
  have hc := count_test T S (W.c v) W.L (fun x _ ↦ W.c_cap v r x)
  have hbad := (card_le_card hsub).trans (card_union_le _ _)
  have ht := card_filter_add_card_filter_not (s := T) (fun e ↦ P (W.b v e) ∧ P (W.c v e))
  change T.card ≤ (T.filter fun e ↦ P (W.b v e) ∧ P (W.c v e)).card + 2*W.L*S.card
  rw [show 2 * W.L * S.card = S.card * W.L + S.card * W.L by ring]
  omega

theorem b_cap_stars (v : V) (r : D) (x : V) : ((W.stars P v r).filter fun e ↦ W.b v e = x).card ≤ W.L :=
  (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (W.b_cap v r x)

theorem c_cap_stars (v : V) (r : D) (x : V) : ((W.stars P v r).filter fun e ↦ W.c v e = x).card ≤ W.L :=
  (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (W.c_cap v r x)

theorem card_stars_le (v : V) (r : D) : (W.stars P v r).card ≤ (W.kept P r).card * W.L := by
  simpa only [filter_true_of_mem (fun e he ↦ W.b_mem_kept P (v := v) (r := r) (e := e) he)] using
    count_test (W.stars P v r) (W.kept P r) (W.b v) W.L (fun x _ ↦ W.b_cap_stars P v r x)

/-- Quantitative positive-density preservation. -/
theorem persistent {l : Filter D} {scale : D → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ᶠ r in l, 0 ≤ scale r)
    (hc : (fun r ↦ (((W.window r).filter fun x ↦ ¬P x).card : ℝ)) =o[l] scale)
    {v : V} (hv : ∀ᶠ r in l, κ * scale r ≤ ((W.sites v r).card : ℝ)) :
    ∀ᶠ r in l, (κ/2) * scale r ≤ ((W.stars P v r).card : ℝ) := by
  let t : ℝ := κ / (4*((W.L:ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  filter_upwards [hv, hs, hc.def ht] with r hr hs hb
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hs] at hb
  have hsmall : (2*(W.L:ℝ)) * (((W.window r).filter fun x ↦ ¬P x).card : ℝ) ≤ κ/2 * scale r := by
    calc
      _ ≤ (2*((W.L:ℝ)+1))*(t * scale r) := by gcongr; linarith
      _ = _ := by dsimp [t]; field_simp; ring
  have hlose' : ((W.sites v r).card : ℝ) ≤ (W.stars P v r).card +
        2*(W.L:ℝ)*(((W.window r).filter fun x ↦ ¬P x).card : ℝ) := by exact_mod_cast W.loss_le P v r
  linarith


/-- A cofull restriction of active labels has infinitely many *distinct fixed* pins,
all with a common integer lower density in the growing windows. `pin` is selected
once; it does not depend on `r`. In particular, the endpoint window can be used as
BOTH of the B and C label pools. -/
theorem extract {l : Filter D} [l.NeBot] {scale : D → ℝ} (hs : Tendsto scale l atTop)
    {C κ : ℝ} (hκ : 0 < κ) (A : Set V) (hA : A.Nonempty)
    (hwin : ∀ r, (W.window r : Set V) ⊆ A)
    (hu : ∀ᶠ r in l, ((W.window r).card : ℝ) ≤ C * scale r)
    (hv : ∀ v ∈ A, ∀ᶠ r in l, κ * scale r ≤ ((W.sites v r).card : ℝ))
    (hc : (fun r ↦ (((W.window r).filter fun x ↦ ¬P x).card : ℝ)) =o[l] scale) :
    ∃ pin : ℕ ↪ V, (∀ i, pin i ∈ A ∧ P (pin i)) ∧
      Tendsto (fun r ↦ (W.kept P r).card) l atTop ∧
      ∃ K : ℕ, 0 < K ∧ ∀ i, ∀ᶠ r in l, (W.kept P r).card ≤ K * (W.stars P (pin i) r).card := by
  classical
  have hp (v : V) (h : v ∈ A) := W.persistent P hκ (hs.eventually_ge_atTop 0) hc (hv v h)
  have hk : 0 < κ/2 := half_pos hκ
  obtain ⟨v0,hv0⟩ := hA
  have hgend : Tendsto (fun r ↦ (W.kept P r).card) l atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hp v0 hv0, hs.eventually_ge_atTop (((j * W.L + 1 : ℕ) : ℝ) / (κ/2))]
      with r hrow hscale
    have hbig : j * W.L + 1 ≤ (W.stars P v0 r).card := by
      exact_mod_cast le_trans ((div_le_iff₀ hk).1 hscale) ((mul_comm _ _).le.trans hrow)
    by_contra! hn
    have hmul := Nat.mul_le_mul_right W.L hn.le
    have hcap := W.card_stars_le P v0 r
    omega
  let T : Set V := {v | v ∈ A ∧ P v}
  have hT : T.Infinite := by
    intro hfin
    obtain ⟨r,hr⟩ := (hgend.eventually_ge_atTop (hfin.toFinset.card + 1)).exists
    have hsub : W.kept P r ⊆ hfin.toFinset := by
      intro z hz
      rw [Set.Finite.mem_toFinset]
      have h := (W.mem_kept P).1 hz
      exact ⟨hwin r h.1, h.2⟩
    have := card_le_card hsub
    omega
  let e := Set.Infinite.natEmbedding T hT
  let pin : ℕ ↪ V := e.trans (Function.Embedding.subtype _)
  have hpin (i : ℕ) : pin i ∈ A ∧ P (pin i) := (e i).property
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (C/(κ/2)))
  have hKpos : 0 < K := by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hK
  have hKmul : C ≤ (K:ℝ) * (κ/2) := (div_le_iff₀ hk).1 ((le_max_right _ _).trans hK.le)
  refine ⟨pin,hpin,hgend,K,hKpos,fun i ↦ ?_⟩
  filter_upwards [hu, hp _ (hpin i).1, hs.eventually_ge_atTop 0] with r hr hp' hs'
  have he : ((W.kept P r).card : ℝ) ≤ (W.window r).card := by
    exact_mod_cast (card_filter_le (W.window r) P)
  calc
    (W.kept P r).card ≤ K * (W.stars P (pin i) r).card := by
      exact_mod_cast he.trans (hr.trans ((mul_le_mul_of_nonneg_right hKmul hs').trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg K)))))

end Windows
end Erdos104.CofullPins
