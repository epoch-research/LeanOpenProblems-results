import Submission.Host

/-! # Finite weighted incidence cores

`true` means an end, `false` an auxiliary (these are *role* bits, not host
sides). A menu is a subprobability weight for a single choice. The row and
column budgets can exceed the actual marginals: this lets every menu have
small atoms, including the transitions *out of* an auxiliary.
-/
namespace E571.TwoPath
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ε : ℝ}

structure Menu (V : Type*) [Fintype V] (ε : ℝ) where
  wt : V → ℝ
  nonneg : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x ≤ 1
  atom : ∀ x, wt x ≤ ε

structure Board (G : SimpleGraph V) (ε : ℝ) where
  start : Bool → Menu V ε
  next : Bool → V → Menu V ε
  edge : ∀ {b x y}, 0 < (next b x).wt y → G.Adj x y

/-- Every permitted starting role, and every child of a retained parent, has
at least `ρ` mass in the appropriate cell. -/
structure Core (P : Board G ε) (ρ : ℝ) where
  cell : Bool → Finset V
  start : ∀ b, ρ ≤ ∑ x ∈ cell b, (P.start b).wt x
  next : ∀ b x, x ∈ cell b → ρ ≤ ∑ y ∈ cell (!b), (P.next b x).wt y

structure Table (G : SimpleGraph V) (ε : ℝ) where
  w : V → V → ℝ
  p : V → ℝ
  q : V → ℝ
  w0 : ∀ x y, 0 ≤ w x y
  row : ∀ x, ∑ y, w x y ≤ p x
  col : ∀ y, ∑ x, w x y ≤ q y
  psum : ∑ x, p x ≤ 1
  qsum : ∑ x, q x ≤ 1
  psmall : ∀ x, p x ≤ ε
  qsmall : ∀ y, q y ≤ ε
  wrow : ∀ x y, w x y ≤ ε * p x
  wcol : ∀ x y, w x y ≤ ε * q y
  adj : ∀ {x y}, 0 < w x y → G.Adj x y

namespace Table
variable (T : Table G ε)

lemma p0 (x : V) : 0 ≤ T.p x := (sum_nonneg fun y _ => T.w0 x y).trans (T.row x)
lemma q0 (y : V) : 0 ≤ T.q y := (sum_nonneg fun x _ => T.w0 x y).trans (T.col y)

private def conditional (u : V → ℝ) (a : ℝ) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (h₀ : ∀ x, 0 ≤ u x) (hs : ∑ x, u x ≤ a) (hu : ∀ x, u x ≤ ε*a) : Menu V ε where
  wt x := u x / a
  nonneg x := div_nonneg (h₀ x) ha
  total := by rw [← sum_div]; rcases ha.eq_or_lt with h|h
              · simp [← h]
              · exact (div_le_iff₀ h).mpr (by simpa using hs)
  atom x := by rcases ha.eq_or_lt with h|h
               · simpa [← h] using he
               · exact (div_le_iff₀ h).mpr (hu x)

/-- Fixed menus, independent of any later restriction of the ends. -/
def board (he : 0 ≤ ε) : Board G ε where
  start
    | true => ⟨T.p,T.p0,T.psum,T.psmall⟩
    | false => ⟨T.q,T.q0,T.qsum,T.qsmall⟩
  next
    | true, x => conditional (T.w x) (T.p x) (T.p0 x) he (T.w0 x) (T.row x) (T.wrow x)
    | false, y => conditional (fun x => T.w x y) (T.q y) (T.q0 y) he (T.w0 · y) (T.col y) (T.wcol · y)
  edge := by
    intro b x y h; cases b
    · exact (T.adj (pos_of_mul_pos_left (by simpa only [conditional, div_eq_mul_inv] using h)
        (inv_nonneg.mpr (T.q0 x)))).symm
    · exact T.adj (pos_of_mul_pos_left (by simpa only [conditional, div_eq_mul_inv] using h)
        (inv_nonneg.mpr (T.p0 x)))

def mass (X Z : Finset V) : ℝ := ∑ x ∈ X, ∑ z ∈ Z, T.w x z

/-- Maximize rectangular mass minus the price of the surviving marginal
budgets. Comparing with a single deletion proves *both* conditional bounds.
This argument is uniform over the starting rectangle. -/
lemma core (he : 0 ≤ ε) (X Z : Finset V) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hp : ∀ x ∈ X, 0 < T.p x) (hq : ∀ z ∈ Z, 0 < T.q z) (hm : 3*ρ ≤ T.mass X Z) :
    ∃ C : Core (T.board he) ρ, C.cell true ⊆ X ∧ C.cell false ⊆ Z := by
  classical
  let val (c : Finset V × Finset V) := T.mass c.1 c.2 - ρ*((∑ x ∈ c.1, T.p x) + ∑ z ∈ c.2, T.q z)
  obtain ⟨⟨A,B⟩, hAB, hmax⟩ := exists_max_image (X.powerset ×ˢ Z.powerset) val
    (X.powerset_nonempty.product Z.powerset_nonempty)
  simp only [mem_product,mem_powerset] at hAB hmax
  obtain ⟨hA,hB⟩ := hAB
  have sub (u : V → ℝ) (h₀ : ∀ x, 0 ≤ u x) (s : Finset V) : ∑ x ∈ s, u x ≤ ∑ x, u x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => h₀ x
  have positive : ρ ≤ T.mass A B := by
    have h := hmax (X,Z) ⟨Subset.rfl,Subset.rfl⟩
    dsimp only [val] at h
    have hp' := (sub _ T.p0 X).trans T.psum
    have hq' := (sub _ T.q0 Z).trans T.qsum
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hp' hq') hρ
    have h₂ : 0 ≤ ρ*((∑ x ∈ A, T.p x) + ∑ z ∈ B, T.q z) := by
      apply mul_nonneg hρ; apply add_nonneg <;> apply sum_nonneg
      exacts [fun x _ => T.p0 x, fun z _ => T.q0 z]
    linarith
  let cell : Bool → Finset V := fun b => if b then A else B
  refine ⟨⟨cell, ?_, ?_⟩, hA,hB⟩
  · intro b; cases b
    · change ρ ≤ ∑ z ∈ B, T.q z
      apply positive.trans; unfold mass; rw [sum_comm]
      exact sum_le_sum fun z _ => (sub _ (T.w0 · z) A).trans (T.col z)
    · change ρ ≤ ∑ x ∈ A, T.p x
      exact positive.trans (sum_le_sum fun x _ => (sub _ (T.w0 x) B).trans (T.row x))
  · intro b x hx; cases b
    · change x ∈ B at hx
      change ρ ≤ ∑ y ∈ A, T.w y x / T.q x
      rw [← sum_div, le_div_iff₀ (hq _ (hB hx))]
      have h := hmax (A,B.erase x) ⟨hA,(erase_subset ..).trans hB⟩
      have hd : T.mass A (B.erase x) + ∑ y ∈ A, T.w y x = T.mass A B := by
        unfold mass; rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => sum_erase_add _ _ hx
      dsimp only [val] at h
      nlinarith only [h,hd,congrArg (ρ * ·) (sum_erase_add B T.q hx)]
    · change x ∈ A at hx
      change ρ ≤ ∑ y ∈ B, T.w x y / T.p x
      rw [← sum_div, le_div_iff₀ (hp _ (hA hx))]
      have h := hmax (A.erase x,B) ⟨(erase_subset ..).trans hA,hB⟩
      have hd : T.mass (A.erase x) B + ∑ y ∈ B, T.w x y = T.mass A B := sum_erase_add _ _ hx
      dsimp only [val] at h
      nlinarith only [h,hd,congrArg (ρ * ·) (sum_erase_add A T.p hx)]

end Table
end
end E571.TwoPath
