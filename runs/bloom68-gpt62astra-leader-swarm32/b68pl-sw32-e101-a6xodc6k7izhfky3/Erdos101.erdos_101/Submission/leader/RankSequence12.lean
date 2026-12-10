import Submission.ScaleWindows12

/-! Sample nonnested min-degree disks into the integer-parameter family
used by the finite-rank constructions. All later subsequences still exhaust
the original labeled rows, including rows removed in every arithmetic trim. -/
namespace Erdos101.Exhaust12
open Finset Filter
variable {E L : Type*} [DecidableEq L] {A : E→Finset L}

structure Sample (W : DenseWindows A) where
  radius : ℕ→ℝ
  level : ℕ→ℕ
  bound : ℕ
  level_lower : ∀n,n+2≤level n
  grows : Tendsto radius atTop atTop
  order : ∀n,(W.sites (radius n)).card ≤ bound*level n
  minDegree : ∀n,∀l∈W.sites (radius n),3*level n≤degree A (W.marks (radius n)) l

namespace DenseWindows

/-- No infinitude assumption on L is used to manufacture the degree
threshold. Both growth in the radius and growth relative to the actual
number of sites are enforced, with *one* integer factor for all n. -/
theorem sample (W : DenseWindows A) : Nonempty (Sample W) := by
  have get (n:ℕ) : ∃R:ℝ, (n:ℝ)≤R ∧ 3*((n:ℝ)+2)≤W.eta*R ∧
      (∀ l∈W.sites R, W.beta*((W.sites R).card:ℝ)≤degree A (W.marks R) l) ∧
      (∀ l∈W.sites R,W.eta*R≤degree A (W.marks R) l) := by
    apply Filter.Eventually.exists (f:=atTop)
    filter_upwards [eventually_ge_atTop (n:ℝ),eventually_ge_atTop (3*((n:ℝ)+2)/W.eta),W.min_degree,W.grows] with R h0 h1 h2 h3
    exact ⟨h0, ((div_le_iff₀ W.eta_pos).mp h1).trans_eq (mul_comm _ _),h2,h3⟩
  choose r hr using get
  let k (n:ℕ) := max (n+2) ⌊W.beta*((W.sites (r n)).card:ℝ)/3⌋₊
  let M := ⌈6/W.beta⌉₊
  refine ⟨⟨r,k,M,fun _=>le_max_left _ _,?_,?_,?_⟩⟩
  · exact tendsto_atTop_mono (fun n=>(hr n).1) tendsto_natCast_atTop_atTop
  · intro n
    let t : ℝ := (W.sites (r n)).card
    have hs : W.beta*t/3<(k n:ℝ)+1 := by
      have z : (⌊W.beta*t/3⌋₊:ℝ)≤k n := by exact_mod_cast Nat.le_max_right (n+2) ⌊W.beta*t/3⌋₊
      exact (Nat.lt_floor_add_one _).trans_le (add_le_add_left z 1)
    have h1 : (1:ℝ)≤k n := by exact_mod_cast (show 1≤k n from (by omega : 1≤n+2).trans (le_max_left _ _))
    have h2 : W.beta*t ≤ 6*(k n:ℝ) := by linarith
    have zz : t ≤ (6/W.beta)*(k n:ℝ) := by
      apply (mul_le_mul_iff_right₀ W.pos).mp
      calc W.beta*t ≤ _ := h2
           _ = W.beta*(6/W.beta*(k n:ℝ)) := by field_simp [W.pos.ne']
    have zm := zz.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (6/W.beta)) (Nat.cast_nonneg _))
    dsimp only [t] at zm
    exact_mod_cast zm
  · intro n l hl
    rw [show 3*k n=max (3*(n+2)) (3*⌊W.beta*((W.sites (r n)).card:ℝ)/3⌋₊) by
      exact (Nat.mul_max_mul_left ..).symm]
    apply max_le
    · have h := ((hr n).2.1).trans ((hr n).2.2.2 _ hl); exact_mod_cast h
    · have h := Nat.floor_le (show 0≤W.beta*((W.sites (r n)).card:ℝ)/3 by have:=W.pos.le; positivity)
      have q : (3:ℝ)*(⌊W.beta*((W.sites (r n)).card:ℝ)/3⌋₊:ℝ) ≤ (degree A (W.marks (r n)) l:ℝ) := by linarith only [h,(hr n).2.2.1 _ hl]
      exact_mod_cast q

end DenseWindows
namespace Sample
variable {W : DenseWindows A} (S : Sample W)

theorem stable {I : Type*} {f : Filter I} (u : I→ℕ) (hu : Tendsto u f atTop) (l : L) :
    ∀ᶠ i in f,l∈W.sites (S.radius (u i)) := (S.grows.comp hu).eventually (W.exhaust l)

end Sample
end Erdos101.Exhaust12
