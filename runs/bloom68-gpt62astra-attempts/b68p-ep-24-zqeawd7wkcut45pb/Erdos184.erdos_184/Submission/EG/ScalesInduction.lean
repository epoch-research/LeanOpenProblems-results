import Submission.EG.ScalesPotential

/-! # Abstract priced recurrence

Nodes can be arbitrary objects of type `G` (e.g. labelled graphs), not just
orders. Children form a list: equal orders, or equal children, count with
multiplicity. There is no assumption on the shape of the recursion tree.

* `cost_linear` is the numerical cost version.
* `lift_linear` instead takes an upward-closed certificate such as `Cover`,
  and a local rule for lifting certificates. No minimum cost or simultaneous
  choice of optimal partitions is required.

Only the overhead is required to be nonnegative; the cost theorem in
particular works for any nonnegative cost. Zero-order children are harmless.
-/

namespace EG.Scales
open Filter
noncomputable section

variable {G : Type*}

/-- Sum of orders with multiplicity, in the currency of the recurrence. -/
def mass (order : G → ℕ) (L : List G) : ℝ := (L.map fun H => (order H : ℝ)).sum

theorem mass_eq_cast (order : G → ℕ) (L : List G) : mass order L = ((L.map order).sum : ℝ) := by
  induction L with
  | nil => simp [mass]
  | cons a l ih => simpa [mass] using congrArg ((order a : ℝ) + ·) ih

/-- Purely numerical part of a one-node reduction at order `s`. The price is
charged once, independently of which partitions are used on the children. -/
structure Ledger (order : G → ℕ) (C B : ℝ) (s : ℕ) (L : List G) (p : ℝ) : Prop where
  nonneg : 0 ≤ p
  child : ∀ H ∈ L, (order H : ℝ) ≤ cap s
  price : p + C * mass order L ≤ C * s * factor B s

/-- Increasing the unit order price preserves the ledger. This separates the
constants in the local construction from the bound needed for base orders. -/
theorem Ledger.weaken {order : G → ℕ} {C D B s L p} (h : Ledger order C B s L p)
    (hC : 0 < C) (hD : C ≤ D) : Ledger order D B s L p := by
  refine ⟨h.nonneg, h.child, ?_⟩
  have hratio : 1 ≤ D/C := (one_le_div hC).mpr hD
  have hw : D/C*C = D := div_mul_cancel₀ _ hC.ne'
  calc p + D * mass order L ≤ (D/C)*p + D * mass order L := by
         linarith only [le_mul_of_one_le_left h.nonneg hratio]
       _ = D/C * (p + C * mass order L) := by rw [mul_add, ← mul_assoc, hw]
       _ ≤ D/C * (C * s * factor B s) := by gcongr; exact h.price
       _ = _ := by rw [← mul_assoc, ← mul_assoc, hw]

/-- Local cost recurrence: no optimal tree, global linear bound, or
normalization of `cost` is part of this hypothesis. -/
def CostStep (order : G → ℕ) (cost : G → ℝ) (C B : ℝ) (g : G) : Prop :=
  ∃ (L : List G) (p : ℝ), Ledger order C B (order g) L p ∧ cost g ≤ p + (L.map cost).sum

/-- Local whole-partition lift version of the recurrence. -/
def LiftStep (order : G → ℕ) (Fits : G → ℝ → Prop) (C B : ℝ) (g : G) : Prop :=
  ∃ (L : List G) (p : ℝ), Ledger order C B (order g) L p ∧
    ∀ f : G → ℝ, (∀ H ∈ L, Fits H (f H)) → Fits g (p + (L.map f).sum)

/-- With a base price already chosen, the inductive bound is the explicit
potential times `C*s` (not `C*s` times a factor per level). -/
theorem lift_potential {order : G → ℕ} {Fits : G → ℝ → Prop} {N : ℕ} {C B : ℝ}
    (mono : ∀ g {a b : ℝ}, Fits g a → a ≤ b → Fits g b) (hC : 0 < C) (hB : 0 ≤ B)
    (large : ∀ s ≥ N, 1 < (s : ℝ) ∧ T B + 1 ≤ y s)
    (base : ∀ g, order g < N → Fits g (C * order g))
    (step : ∀ g, N ≤ order g → LiftStep order Fits C B g) :
    ∀ g, Fits g (density B (order g) * (C * order g)) := by
  suffices ind : ∀ (s : ℕ) (g : G), order g = s → Fits g (density B s * (C*s)) from
    fun g => ind _ g rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro g hg
    by_cases hn : s < N
    · exact mono g (base g (hg ▸ hn)) (by rw [hg]; exact le_mul_of_one_le_left (by positivity) (one_le_density hB _))
    have hN := Nat.le_of_not_gt hn
    obtain ⟨hs, hy⟩ := large s hN
    obtain ⟨L, p, ledger, lift⟩ := step g (hg ▸ hN)
    have hl : Ledger order C B s L p := hg ▸ ledger
    have hfac := lt_of_lt_of_le zero_lt_one (one_le_factor hB (s : ℝ))
    let d := density B s / factor B s
    have hd : 1 ≤ d := (one_le_div hfac).mpr (factor_le_density hB hs hy)
    have hcap := cap_lt hs (by linarith [T_ge_one hB] : 0 < y s)
    have fits : ∀ H ∈ L, Fits H (d * (C*order H)) := by
      intro H hH
      have hHcap := hl.child H hH
      have hlt : order H < s := by exact_mod_cast hHcap.trans_lt hcap
      apply mono H (ih (order H) hlt H rfl)
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hfac).mpr (density_step hB hs hy hHcap)) (by positivity)
    apply mono g (lift _ fits)
    rw [List.sum_map_mul_left, List.sum_map_mul_left]
    change p + d*(C*mass order L) ≤ _
    calc p + d*(C*mass order L) ≤ d*(p+C*mass order L) := by
           linarith only [le_mul_of_one_le_left hl.nonneg hd]
         _ ≤ d*(C*s*factor B s) := mul_le_mul_of_nonneg_left hl.price (zero_le_one.trans hd)
         _ = _ := by dsimp only [d]; field_simp

/-- Global linear bound from an eventual local rule and bounded base orders.
The local boundedness assumption concerns *each bounded range separately*:
`A` may depend arbitrarily on the cutoff `N`. -/
theorem lift_linear {order : G → ℕ} {Fits : G → ℝ → Prop} {C B : ℝ}
    (mono : ∀ g {a b : ℝ}, Fits g a → a ≤ b → Fits g b) (hC : 0 < C) (hB : 0 ≤ B)
    (bounded : ∀ N : ℕ, ∃ A : ℝ, ∀ g, order g < N → Fits g (A * order g))
    (step : ∀ᶠ s : ℕ in atTop, ∀ g, order g = s → LiftStep order Fits C B g) :
    ∃ K > (0 : ℝ), ∀ g, Fits g (K * order g) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (step.and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_gt_atTop (1 : ℝ)).and (tendsto_y.eventually_ge_atTop (T B + 1)))))
  obtain ⟨A, base⟩ := bounded N
  let D := max C A
  have hD : 0 < D := hC.trans_le (le_max_left ..)
  have hp := lift_potential (N := N) (C := D) mono hD hB (fun s hs => (hN s hs).2)
    (fun g hg => mono g (base g hg) (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)))
    (fun g hg => by
      obtain ⟨L, p, hl, lift⟩ := (hN (order g) hg).1 g rfl
      exact ⟨L, p, hl.weaken hC (le_max_left ..), lift⟩)
  refine ⟨2*D, by positivity, fun g => mono g (hp g) ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (density_le_two hB _) (by positivity)

theorem CostStep.lift {order : G → ℕ} {cost : G → ℝ} {C B g} (h : CostStep order cost C B g) :
    LiftStep order (fun H t => cost H ≤ t) C B g := by
  obtain ⟨L, p, hl, hcost⟩ := h
  exact ⟨L, p, hl, fun _ hle => hcost.trans (add_le_add_right (List.sum_le_sum hle) _)⟩

/-- Abstract recurrence theorem for the cost of an `n`-vertex graph. -/
theorem cost_linear {order : G → ℕ} {cost : G → ℝ} {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (bounded : ∀ N : ℕ, ∃ A : ℝ, ∀ g, order g < N → cost g ≤ A * order g)
    (step : ∀ᶠ s : ℕ in atTop, ∀ g, order g = s → CostStep order cost C B g) :
    ∃ K > (0 : ℝ), ∀ g, cost g ≤ K * order g := by
  apply lift_linear (Fits := fun g t => cost g ≤ t) (fun _ {_ _} h h' => h.trans h') hC hB bounded
  filter_upwards [step] with _ h g hg using (h g hg).lift

/-- Variant needing boundedness only *below one cutoff*: between that cutoff
and the one chosen for the potential, strict descent bootstraps boundedness
one finite order at a time. There is no finite-type hypothesis on the nodes. -/
theorem cost_linear_from_base {order : G → ℕ} {cost : G → ℝ} {C B A : ℝ} {N : ℕ}
    (hC : 0 < C) (hB : 0 ≤ B) (base : ∀ g, order g < N → cost g ≤ A * order g)
    (hN : 3 ≤ N)
    (step : ∀ g, N ≤ order g → CostStep order cost C B g) :
    ∃ K > (0 : ℝ), ∀ g, cost g ≤ K * order g := by
  apply cost_linear hC hB _ ((eventually_ge_atTop N).mono fun s hs g hg => step g (hg ▸ hs))
  intro m
  induction m with
  | zero => exact ⟨0, fun g hg => False.elim (Nat.not_lt_zero _ hg)⟩
  | succ m ih =>
    by_cases hm : m < N
    · exact ⟨A, fun g hg => base g (by omega)⟩
    obtain ⟨a, ha⟩ := ih
    let D := max C a
    have hD : 0 < D := hC.trans_le (le_max_left ..)
    have haD : a ≤ D := le_max_right ..
    have hDK : D ≤ D*factor B m := le_mul_of_one_le_right hD.le (one_le_factor hB _)
    refine ⟨D*factor B m, fun g hg => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hg) with hlt | heq
    · exact (ha g hlt).trans (mul_le_mul_of_nonneg_right (haD.trans hDK) (Nat.cast_nonneg _))
    obtain ⟨L, p, ledger, bound⟩ := step g (by omega)
    have hl := ledger.weaken hC (le_max_left C a)
    have child (H : G) (hH : H ∈ L) : cost H ≤ D * order H := by
      apply le_trans (ha H ?_) (mul_le_mul_of_nonneg_right haD (Nat.cast_nonneg _))
      have hs : 3 ≤ order g := by omega
      have hlt := (hl.child H hH).trans_lt (cap_lt_of_three_le (by exact_mod_cast hs))
      rw [heq] at hlt
      exact_mod_cast hlt
    calc cost g ≤ p + (L.map cost).sum := bound
         _ ≤ p + (L.map fun H => D * (order H : ℝ)).sum :=
           add_le_add_right (List.sum_le_sum child) _
         _ = p + D * mass order L := by rw [List.sum_map_mul_left, mass]
         _ ≤ _ := by simpa only [heq, mul_right_comm D] using hl.price

end
end EG.Scales
