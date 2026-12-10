import Submission.TriCRTBounded
import Submission.TriCRTBias

/-! Bounded-word integration of §4. Starts with the actual flat frame count, the
geometric size bounds, and only the squared-tail input of §3. Ends with peaks in
the ordinary `Bias.derivSum` convention on a quantitative submass of the initial law. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

structure BoundedWord (W : ℕ) where
  val : ℤ → ℂ
  bound : ∀ x, ‖val x‖ ≤ 1
  off : ∀ x ∉ Bias.box W, val x=0

namespace PrimitiveFrame
variable (F : PrimitiveFrame)

def data {W : ℕ} (N : ℕ) (K : ℝ) (a : ℤ) (f g h : BoundedWord W) : GridRow where
  row := F.row
  S := Bias.box W
  N := N
  B := F.row.B₀ (K*N)
  hB := NeZero.ne _
  f := delta f.val (d₁ F.m F.n*a)
  g := delta g.val (d₂ F.m F.n*a)
  h := delta h.val (d₃ F.m F.n*a)

def flatCount {W : ℕ} (N : ℕ) (D : ℝ) (a : ℤ) (f g h : BoundedWord W) : ℂ :=
  (D:ℂ)/N^2 * ∑' v : ℤ × ℤ, delta f.val (d₁ F.m F.n*a) (P₁ F.m F.n v) *
    delta g.val (d₂ F.m F.n*a) (P₂ F.m F.n v) * delta h.val (d₃ F.m F.n*a) (P₃ F.m F.n v)

/-- Direct input builder for `transfer_mean` using the actual kernel, width and words. -/
theorem flat_inputs {W : ℕ} (N : ℕ) [NeZero N] (D K : ℝ) (a : ℤ) (f g h : BoundedWord W)
    (hW : (W:ℝ) ≤ K*N) (hK : 1 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ d ∈ ({F.row.a,F.row.b,F.row.c}:Finset ℕ), D ≤ K*d ∧ (d:ℝ) ≤ K*D) :
    let X := F.data N K a f g h
    (∃ w : ℂ, ‖w‖ ≤ 1 ∧ F.flatCount N D a f g h = w * ∑ t, X.C t) ∧ X.budget (27*K^4) := by
  let R := F.row; let B := R.B₀ (K*N)
  have hk : 0 ≤ K := by linarith
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hw (x : ℤ) (hx : x ∈ Bias.box W) : (x.natAbs:ℝ) ≤ K*N := by
    have hh : (x.natAbs:ℤ) ≤ W := by rw [Int.natCast_natAbs]; exact abs_le.mpr (Bias.mem_box.mp hx)
    exact le_trans (by exact_mod_cast hh : (x.natAbs:ℝ) ≤ W) hW
  have hh (s : ℕ) (hs : s ∈ ({R.s₁,R.s₂,R.s₃}:Finset ℕ)) :
      D*N/(R.Q*(B:ℝ)) ≤ 1 ∧ (B:ℝ)*s/N ≤ 9*K^3 := by
    obtain ⟨hs',hr⟩ := R.scale_geometry N D K hk hD hN hd s hs
    exact R.grid_factors N s D K hK (hd R.a (by simp [R])).1 hr hs'
  constructor
  · refine ⟨(D:ℂ)*N/(R.Q*(B:ℂ)),?_,F.derivative_frame_grid _ _ _ N a _ _ _ (by positivity) hw f.off g.off h.off⟩
    simpa only [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hD] using (hh R.s₁ (by simp)).1
  · have hcard : ((Bias.box W).card:ℝ)/N ≤ 3*K := by
      apply (div_le_iff₀ hn).mpr; rw [Bias.card_box]; push_cast
      have h1 : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
      nlinarith [one_le_mul_of_one_le_of_one_le hK h1]
    have H (s : ℕ) [NeZero s] (hs : s ∈ ({R.s₁,R.s₂,R.s₃}:Finset ℕ)) (hm : R.smin ≤ s)
        (e : ℤˣ) (f : BoundedWord W) (l : ℤ) :
        (∑ t : ZMod B, l2 (table (Bias.box W) N s e (delta f.val l) (grid t))^2) ≤ 27*K^4 := by
      have hv : ∑ x ∈ Bias.box W, ‖delta f.val l x‖^2 ≤ ((Bias.box W).card : ℝ) := by
        calc
          _ ≤ ∑ _ ∈ Bias.box W, (1:ℝ) := sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _)
            (by rw [delta,norm_mul,Complex.norm_conj]; exact mul_le_one₀ (f.bound _) (norm_nonneg _) (f.bound _))
          _ = _ := by simp
      have hfit := (R.fits_grid (Bias.box W) (K*N) (by positivity) hw).2 s hm
      rw [grid_parseval _ _ _ _ _ _ hfit]
      calc
        _ = (B:ℝ)*s/N*((∑ x ∈ Bias.box W, ‖delta f.val l x‖^2)/N) := by ring
        _ ≤ (9*K^3)*(3*K) := mul_le_mul (hh s hs).2 ((div_le_div_of_nonneg_right hv hn.le).trans hcard) (by positivity) (by positivity)
        _ = _ := by ring
    exact ⟨H R.s₁ (by simp) R.smin_le.1 _ f _, H R.s₂ (by simp) R.smin_le.2.1 _ g _,
      H R.s₃ (by simp) R.smin_le.2.2 _ h _⟩

end PrimitiveFrame

/-- All fixed bounded slots. The tail bound must hold on the *original* law for every
common selector, including a selector informed by the row. No lower bound on any peak
or good-grid mass, and no already-projected triangle, are assumed. -/
theorem bounded_frame_peaks {I : Type*} (rows : Finset I) (F : I → PrimitiveFrame) (lag : I → ℤ)
    (p : I → ℝ) {W : ℕ} (N : ℕ) [NeZero N] (f g h : BoundedWord W) (D K r ρ τ E₁ E₂ E₃ : ℝ)
    (hW : (W:ℝ) ≤ K*N) (hK : 1 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ i ∈ rows, ∀ d ∈ ({(F i).row.a,(F i).row.b,(F i).row.c}:Finset ℕ), D ≤ K*d ∧ (d:ℝ) ≤ K*D)
    (hr : 2 ≤ r) (hLr : 27*K^4 ≤ r^10) (hρ : 0 ≤ ρ) (hρr : 1/r ≤ ρ/2)
    (hp : ∀ i ∈ rows, 0 ≤ p i) (hsub : ∑ i ∈ rows,p i ≤ 1)
    (hcount : ρ ≤ ∑ i ∈ rows,p i*‖(F i).flatCount N D (lag i) f g h‖)
    (tails : let X := fun i => (F i).data N K (lag i) f g h
      ∀ t : (i : I) → ZMod (X i).B,
        (∑ i ∈ rows,p i*((X i).T₁ τ (t i))^2) ≤ E₁ ∧ (∑ i ∈ rows,p i*((X i).T₂ τ (t i))^2) ≤ E₂ ∧
        (∑ i ∈ rows,p i*((X i).T₃ τ (t i))^2) ≤ E₃) :
    ∃ t : (i : I) → ZMod ((F i).row.B₀ (K*N)), ∃ U ⊆ rows,
      ρ^2/(4*(27*K^4)^3) - (E₁+E₂+E₃)*r^106 ≤ (∑ i ∈ U,p i) ∧
      ∀ i ∈ U, let u := F i
        ρ/2 ≤ ‖u.flatCount N D (lag i) f g h‖ ∧ ∃ j : ZMod u.row.Q,
          let ω := -2*Real.pi*u.row.freq (grid (t i)) j
          (N:ℝ)*τ ≤ ‖Bias.derivSum W f.val (d₁ u.m u.n*lag i) (d₁ u.m u.n*ω)‖ ∧
          (N:ℝ)*τ ≤ ‖Bias.derivSum W g.val (d₂ u.m u.n*lag i) (d₂ u.m u.n*ω)‖ ∧
          (N:ℝ)*τ ≤ ‖Bias.derivSum W h.val (d₃ u.m u.n*lag i) (-d₃ u.m u.n*ω)‖ := by
  let X := fun i => (F i).data N K (lag i) f g h
  let T := fun i => (F i).flatCount N D (lag i) f g h
  have H (i) (hi : i ∈ rows) := (F i).flat_inputs N D K (lag i) f g h hW hK hD hN (hd i hi)
  have hk : 0 < K := by linarith
  obtain ⟨t,U,hU,hm,ht⟩ := transfer_mean rows X p T (L:=27*K^4) (by positivity) hr hLr hρ hρr hp hsub
    (fun i hi => (H i hi).1) (fun i hi => (H i hi).2) hcount tails
  refine ⟨t,U,hU,hm,fun i hi => ?_⟩
  obtain ⟨hs,j,h₁,h₂,h₃⟩ := ht i hi
  have peak (g : ℤ → ℂ) (l : ℤ) (v d : ℝ) (hp : τ ≤ ‖hat (Bias.box W) N (delta g l) (d*v)‖) :
      (N:ℝ)*τ ≤ ‖Bias.derivSum W g l (d*(-2*Real.pi*v))‖ := by
    rw [hat_delta_eq_derivSum, norm_div, Complex.norm_natCast] at hp
    rw [mul_comm, show d*(-2*Real.pi*v) = -2*Real.pi*(d*v) by ring]
    exact (le_div_iff₀ (by exact_mod_cast NeZero.pos N)).mp hp
  simp only [X,PrimitiveFrame.data, (F i).weights.1,(F i).weights.2.1,(F i).weights.2.2,Int.cast_neg] at h₁ h₂ h₃
  exact ⟨hs,j,peak _ _ _ _ h₁,peak _ _ _ _ h₂,peak _ _ _ _ h₃⟩

end
end Erdos773.TriCRT
