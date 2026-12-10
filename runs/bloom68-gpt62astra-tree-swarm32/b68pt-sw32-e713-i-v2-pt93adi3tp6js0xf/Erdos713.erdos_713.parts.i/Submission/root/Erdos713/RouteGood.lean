import Submission.Erdos713.RouteKernel

/-! # Restriction to strictly positive, locally good path weights -/
namespace E713.RoleSelect
open Finset E713.PPath
open scoped BigOperators Classical
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]
variable {k : ℕ}

/-- Normalize by the order of the host, keeping precisely the good traces. -/
noncomputable def normGood (k : ℕ) (marks : V → V → Finset W) (near : W → Finset V)
    (raw : V → V → Trace k V → ℝ) (a b : V) (r : Trace k V) : ℝ :=
  if Good marks near a b r then (Fintype.card V : ℝ) * raw a b r else 0

variable (marks : V → V → Finset W) (near : W → Finset V) (raw : V → V → Trace k V → ℝ)

theorem normGood_pos_iff (a b : V) (r : Trace k V) :
    0 < normGood k marks near raw a b r ↔ Good marks near a b r ∧ 0 < raw a b r := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  by_cases hg : Good marks near a b r <;> simp [normGood,hg,mul_pos_iff_of_pos_left hn]

theorem normGood_nonneg (a b : V) (r : Trace k V) (h : 0 ≤ raw a b r) : 0 ≤ normGood k marks near raw a b r := by
  by_cases hg : Good marks near a b r <;> simp [normGood,hg,mul_nonneg (Nat.cast_nonneg _) h]

theorem normGood_le (a b : V) (r : Trace k V) (h : 0 ≤ raw a b r) :
    normGood k marks near raw a b r ≤ (Fintype.card V : ℝ) * raw a b r := by
  by_cases hg : Good marks near a b r <;> simp [normGood,hg,mul_nonneg (Nat.cast_nonneg _) h]

theorem normGood_sum (a b : V) :
    (∑ r, normGood k marks near raw a b r) = (Fintype.card V : ℝ) * evMass (raw a b) (Good marks near a b) := by
  unfold evMass
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  by_cases hg : Good marks near a b r <;> simp [normGood,hg]

theorem normGood_density : (𝔼 x, 𝔼 y, ∑ r, normGood k marks near raw y x r) =
    𝔼 a, 𝔼 b, (Fintype.card V : ℝ) * evMass (raw a b) (Good marks near a b) := by
  simp_rw [normGood_sum]
  exact Finset.expect_comm _ _ _

theorem normGood_evMass_le (a b : V) (P : Trace k V → Prop) (h : ∀ r, 0 ≤ raw a b r) :
    evMass (normGood k marks near raw a b) P ≤ (Fintype.card V : ℝ) * evMass (raw a b) P := by
  unfold evMass
  rw [mul_sum]
  exact sum_le_sum fun r _ ↦ by
    by_cases hp : P r
    · simpa only [if_pos hp] using normGood_le marks near raw a b r (h r)
    · simp [hp]
/-- Apply the joint role and trace selector directly to the unnormalized path weight.
The selected traces have positive *raw* weight and the full local goodness conditions. -/
theorem route_good (F : Pattern) (k : ℕ) (marks : V → V → Finset W) (near : W → Finset V)
    (raw : V → V → Trace k V → ℝ) (lossM : F.Role → F.Role → V → V → ℝ)
    (u v J : ℕ) (p C γ δ c m βE βM : ℝ)
    (hp : 0 ≤ p) (hC : 0 < C) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hμ : ∀ x y r, 0 ≤ raw x y r) (ht : ∀ x y, (∑ r, raw x y r) ≤ C / Fintype.card V)
    (hd : p ≤ 𝔼 a, 𝔼 b, (Fintype.card V : ℝ) * evMass (raw a b) (Good marks near a b))
    (hu : ∀ x y r, 0 < raw x y r → (coreSet r).card ≤ u)
    (hv : ∀ x y r, 0 < raw x y r → (markSet marks r).card ≤ v)
    (hJ : ∀ w, (near w).card ≤ J)
    (hcore : ∀ x y z, evMass (raw x y) (fun r ↦ z ∈ coreSet r) ≤ c / Fintype.card V)
    (hmark : ∀ x y w, x ∉ near w → y ∉ near w → evMass (raw x y) (fun r ↦ w ∈ markSet marks r) ≤ m / Fintype.card V)
    (hβE : (((v : ℝ) * J / Fintype.card V) * C) ≤ βE)
    (hβM : 0 ≤ βM) (hM0 : ∀ r s x z, 0 ≤ lossM r s x z)
    (hM : ∀ r s, r ≠ s → ∀ x, (𝔼 z, lossM r s x z) ≤ βM)
    (gap : γ + (Fintype.card F.Role : ℝ)^2 / (Fintype.card V : ℝ) +
        ((F.edgeCount : ℝ)*(Fintype.card F.Role : ℝ)*βE + (Fintype.card F.Role : ℝ)^2*βM)/δ <
      (p/C)^((F.leftSize*F.rightSize)*F.edgeCount))
    (room : ((Fintype.card F.Role : ℝ) + F.edgeCount*u)*c + F.edgeCount*v*m +
      (Fintype.card F.Role : ℝ)*δ < γ*C) :
    ∃ (a : F.Role ↪ V) (routes : F.IEdge → Trace k V),
      Selected a marks near (fun e ↦ raw (a (.inr (F.right e))) (a (.inl (F.left e)))) routes ∧
      (∀ e, Good marks near (a (.inr (F.right e))) (a (.inl (F.left e))) (routes e)) ∧
      ∀ r s, r ≠ s → lossM r s (a r) (a s) ≤ δ := by
  classical
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have scale {s t : ℝ} (h : s ≤ t / Fintype.card V) : (Fintype.card V : ℝ)*s ≤ t :=
    by simpa only [mul_comm] using (le_div_iff₀ hn).1 h
  let μ := normGood k marks near raw
  have ht' (x y : V) : (∑ r, μ x y r) ≤ C := by
    calc
      _ ≤ ∑ r, (Fintype.card V : ℝ)*raw x y r := sum_le_sum (fun r _ ↦ normGood_le marks near raw x y r (hμ ..))
      _ ≤ _ := by simpa only [mul_sum] using scale (ht x y)
  have hl (x y : V) (r : Trace k V) (h : 0 < μ x y r) := (normGood_pos_iff marks near raw x y r).1 h
  have hd' : p ≤ 𝔼 x, 𝔼 y, ∑ r, μ y x r := hd.trans_eq (normGood_density marks near raw).symm
  have hE (x y : V) (Q : Trace k V → Prop) {b : ℝ} (hb : evMass (raw x y) Q ≤ b / Fintype.card V) :
      evMass (μ x y) Q ≤ b := (normGood_evMass_le marks near raw x y Q (hμ x y)).trans (scale hb)
  obtain ⟨a,rs,hs,hL⟩ := route_kernel F k marks near μ lossM u v J p C γ δ c m βE βM
    hp hC hγ hδ hc hm (fun x y r ↦ normGood_nonneg marks near raw x y r (hμ ..)) ht' hd'
    (fun x y r h ↦ (hl x y r h).1) (fun x y r h ↦ hu x y r (hl x y r h).2)
    (fun x y r h ↦ hv x y r (hl x y r h).2) hJ (fun x y z ↦ hE x y _ (hcore x y z))
    (fun x y w hx hy ↦ hE x y _ (hmark x y w hx hy)) hβE hβM hM0 hM gap room
  have hp' (e : F.IEdge) := hl _ _ _ (hs.pos e)
  exact ⟨a,rs,⟨fun e ↦ (hp' e).2,hs.roles_free,hs.core_sep,hs.mark_sep,hs.light⟩,fun e ↦ (hp' e).1,hL⟩
end E713.RoleSelect
