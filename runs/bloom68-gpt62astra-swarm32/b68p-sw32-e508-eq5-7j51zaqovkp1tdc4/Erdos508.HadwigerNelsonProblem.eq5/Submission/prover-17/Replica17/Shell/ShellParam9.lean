import Submission.Replica17.Shell.Shell20

/-!
# The stable shell in real sixth-turn coordinates

`T C p` is a set of real *parameters*. In contrast, `C.T` in the size
hypothesis is the shell's set of points of the plane incident to at least
three closed classes.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace SquareCases9

def turn (t : ℝ) : Circle := Circle.exp (t * Real.pi / 3)

@[fun_prop] theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

/-- Openness, not just continuity of `turn`, lets us pull back density. -/
theorem isOpenMap_turn : IsOpenMap turn := by
  have h : IsOpenMap (fun t : ℝ => t * (Real.pi / 3)) :=
    (Homeomorph.mulRight₀ (Real.pi / 3) (by positivity)).isOpenMap
  change IsOpenMap (fun t : ℝ => Circle.exp (t * Real.pi / 3))
  simpa only [Function.comp_def, mul_div_assoc] using
    isLocalHomeomorph_circleExp.isOpenMap.comp h

theorem turn_add_one (t : ℝ) : turn (t + 1) = Shell20.ζ * turn t := by
  unfold turn Shell20.ζ
  rw [show (t + 1) * Real.pi / 3 = Real.pi / 3 + t * Real.pi / 3 by ring, Circle.exp_add]

theorem turn_periodic : Function.Periodic turn 6 := by
  intro t
  unfold turn
  rw [show (t + 6) * Real.pi / 3 = t * Real.pi / 3 + 2 * Real.pi by ring, Circle.exp_add_two_pi]

section Rim
variable {ι : Type*} [Fintype ι] (C : Shell20.Cover ι) (p : ℂ)

def T : Set ℝ := turn ⁻¹' C.stable p

def Lr (t : ℝ) : Finset ι := C.L p (turn t)

theorem T_open : IsOpen (T C p) := (C.stable_open p).preimage continuous_turn

theorem T_dense : Dense (T C p) := (C.stable_dense p).preimage isOpenMap_turn

theorem T_periodic : Function.Periodic (· ∈ T C p) 6 := by
  intro t
  change (turn (t + 6) ∈ C.stable p) = (turn t ∈ C.stable p)
  rw [turn_periodic t]

theorem Lr_periodic : Function.Periodic (Lr C p) 6 := by
  intro t
  unfold Lr
  rw [turn_periodic t]

theorem Lr_eventually_eq : ∀ t ∈ T C p, ∀ᶠ r in 𝓝 t, Lr C p r = Lr C p t := by
  intro t ht
  have he : ∀ᶠ w : Circle in 𝓝 (turn t), C.L p w = C.L p (turn t) := ht
  exact (continuous_turn.tendsto t).eventually he

theorem Lr_mem_iff {t : ℝ} {i : ι} : i ∈ Lr C p t ↔ p + (turn t : ℂ) ∈ C.K i := C.mem_I

/-- Support on a whole shell neighborhood, in the form accepted by `C.tip`. -/
theorem Lr_support_circle {t : ℝ} (ht : t ∈ T C p) {i : ι} (hi : i ∈ Lr C p t) :
    ∀ᶠ w : Circle in 𝓝 (turn t), p + (w : ℂ) ∈ C.K i := C.stable_at ht hi

theorem Lr_support {t : ℝ} (ht : t ∈ T C p) {i : ι} (hi : i ∈ Lr C p t) :
    ∀ᶠ r : ℝ in 𝓝 t, p + (turn r : ℂ) ∈ C.K i :=
  (continuous_turn.tendsto t).eventually (Lr_support_circle C p ht hi)

theorem Lr_nonempty (t : ℝ) : (Lr C p t).Nonempty := C.I_nemp _

theorem Lr_card_le_two (hT : IsTotallyDisconnected C.T) :
    ∀ t ∈ T C p, (Lr C p t).card ≤ 2 := fun _ ht => C.card_L ht hT

theorem Lr_adj_disjoint : ∀ t ∈ T C p, t + 1 ∈ T C p → Disjoint (Lr C p t) (Lr C p (t + 1)) := by
  intro t ht _
  change Disjoint (C.L p (turn t)) (C.L p (turn (t + 1)))
  rw [turn_add_one]
  exact C.adj_disjoint ht

variable [DecidableEq ι]

/-- No stability or total-disconnectedness hypothesis is needed for singleton exclusion. -/
theorem Lr_ne_central_singleton (t : ℝ) {i : ι} (hi : i ∈ C.I p) : Lr C p t ≠ {i} :=
  C.central_not_singleton hi

theorem Lr_singleton_outsider {e : ι} (hout : ∀ i, i ∉ C.I p → i = e) (t : ℝ) :
    ∀ i, Lr C p t = {i} → i = e :=
  fun i hs => hout i (fun hi => Lr_ne_central_singleton C p t hi hs)

/-- Each list excludes its own hues at the mixed tip. The second exclusion
uses the same shell lemma with the directions interchanged. -/
theorem Lr_mixed_tip : ∀ t ∈ T C p, ∀ s ∈ T C p, turn s ≠ turn t → turn s ≠ -turn t →
    ∀ i ∈ Lr C p t ∪ Lr C p s, p + (turn t : ℂ) + (turn s : ℂ) ∉ C.K i := by
  intro t ht s hs hne hanti i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact C.tip i (Lr_support_circle C p ht hi) hne hanti
  · rw [add_right_comm p (turn t : ℂ) (turn s : ℂ)]
    exact C.tip i (Lr_support_circle C p hs hi) hne.symm (fun h => hanti (by rw [h, neg_neg]))

theorem Lr_adj_tip : ∀ t ∈ T C p, t + 1 ∈ T C p → ∀ i ∈ Lr C p t ∪ Lr C p (t + 1),
    p + (turn t : ℂ) + (turn (t + 1) : ℂ) ∉ C.K i := by
  intro t ht ht1
  have hn : turn (t + 1) ≠ turn t ∧ turn (t + 1) ≠ -turn t := by
    rw [turn_add_one]; exact Shell20.turn_ne _
  exact Lr_mixed_tip C p t ht (t + 1) ht1 hn.1 hn.2

end Rim

/-- The shell's nonedge predicate already quantifies over the actual stable pairs. -/
theorem Lr_pair_nonedge (C : Shell20.Cover (Fin 5)) (p : ℂ) {G : SimpleGraph (Fin 5)}
    (hTT : C.TTnonedges p G) : ∀ t ∈ T C p, ∀ i j, i ≠ j → Lr C p t = {i, j} → ¬G.Adj i j :=
  fun t ht => hTT (turn t) ht

end SquareCases9
end
