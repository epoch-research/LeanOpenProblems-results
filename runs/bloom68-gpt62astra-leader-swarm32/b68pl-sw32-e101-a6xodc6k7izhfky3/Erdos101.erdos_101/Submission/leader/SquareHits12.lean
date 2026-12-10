import Submission.Plot12

/-! Shrinking into a collared real-radius input window costs only a fixed
constant in root intensity, not an extra global ergodic selection. The
stationary frequent test may choose these arbitrary finite squares. -/
namespace Erdos101.Plot12
open Finset Filter
open scoped Classical
abbrev Rank := ℤ×ℤ

def square (n:ℕ) : Finset Rank := Icc 0 (n:ℤ) ×ˢ Icc 0 (n:ℤ)

theorem square_size (n:ℕ) : (square n).card=(n+1)^2 := by simp [square,Int.card_Icc,pow_two]

theorem square_nonempty (n:ℕ) : (square n).Nonempty := ⟨(0,0),by simp [square]⟩

noncomputable def pos (x:Rank) : ℂ := ⟨x.1,x.2⟩

private theorem sq_clip (n:ℕ) (z:Rank) (hz:z∈square n) (o:Rank) (hh:|((o.1):ℝ)|+|(o.2:ℝ)|≤(n:ℝ)) :
    ‖pos (z+o)‖≤4*((n:ℝ)+1) := by
  obtain ⟨⟨zl,zr⟩,⟨wl,wr⟩⟩ := (show (0≤z.1 ∧ z.1≤(n:ℤ)) ∧ 0≤z.2 ∧ z.2≤(n:ℤ) by simpa [square] using hz)
  have h₁: |(z.1:ℝ)|≤n := by rw [abs_of_nonneg (by exact_mod_cast zl)]; exact_mod_cast zr
  have h₂: |(z.2:ℝ)|≤n := by rw [abs_of_nonneg (by exact_mod_cast wl)]; exact_mod_cast wr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [pos,Prod.fst_add,Prod.snd_add,Int.cast_add]
  have h₃ := abs_add_le (z.1:ℝ) (o.1:ℝ)
  have h₄ := abs_add_le (z.2:ℝ) (o.2:ℝ)
  linarith [Nat.cast_nonneg (α:=ℝ) n]

/-- Actual integer translates in the sampled component fill all stencil
hosts in the collared original disks. `rawDisk` only asks that every kept
component event in the *smaller* concentric disk is present. -/
noncomputable def square_rich {E I:Type*} [Fintype I] (loc:E→Rank) (off:I→Rank)
    (O:ℝ→Finset E) (Q:Set E) (test:Rank→Prop) (H:ℕ→Finset Rank) (β:ℝ) (hβ:0<β)
    (freq:∃ᶠ n in atTop,β*((square n).card:ℝ)<(H n).card)
    (sub:∀n,H n⊆square n) (check:∀n,∀z∈H n,test z)
    (cover:∀n,∀z∈H n,∀i,∃e∈Q, loc e=z+off i)
    (rawDisk:∀e∈Q,∀R:ℝ,0≤R → ‖pos (loc e)‖≤R → e∈O R) : Rich loc off O test := by
  let radius (n:ℕ) := 4*((n:ℝ)+1)
  have grows : Tendsto radius atTop atTop := tendsto_atTop_mono (fun n=>(by dsimp [radius]; linarith [Nat.cast_nonneg (α:=ℝ) n] : (n:ℝ)≤radius n)) tendsto_natCast_atTop_atTop
  have bounded : ∀ᶠ n:ℕ in atTop,∀i:I, |((off i).1:ℝ)| + |((off i).2:ℝ)|≤(n:ℝ) := eventually_all.mpr fun i=>tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  refine ⟨β/16,by positivity,grows.frequently ((freq.and_eventually bounded).mono ?_)⟩
  intro n h; refine ⟨H n,?_,?_⟩
  · obtain ⟨mass,_⟩ := h; rw [square_size] at mass; push_cast at mass
    exact (show β/16*(radius n)^2=β*((n:ℝ)+1)^2 by dsimp [radius]; ring).le.trans mass.le
  · intro z hz; refine ⟨check _ _ hz,?_⟩; intro i
    obtain ⟨e,he,eq⟩ := cover n z hz i
    exact ⟨e,rawDisk _ he _ (by dsimp [radius]; positivity) (eq ▸ sq_clip n _ (sub _ hz) _ (h.2 i)),eq⟩

end Erdos101.Plot12
