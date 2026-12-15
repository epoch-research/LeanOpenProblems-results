import Submission.I.Base

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

theorem grow {δ : ℝ} (hd : 0 < δ) (Y : Pulse a τ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ M : ℕ, ∀ᶠ i in Y.U, ∀ S ⊆ Y.E i,
      δ * Y.size i ^ 2 ≤ S.card → Large γ S ∧ M ≤ D.N S := by
  obtain ⟨B,hB,hcount⟩ := Y.count
  have hb := zero_lt_one.trans_le hB
  have ht : Tendsto (fun i => δ * Y.size i ^ 2) Y.U atTop := by
    simpa only [pow_two] using (Y.big.atTop_mul_atTop₀ Y.big).const_mul_atTop hd
  refine ⟨δ / B^2, by positivity, fun M => ?_⟩
  filter_upwards [hcount,ht.eventually (eventually_ge_atTop ((M : ℝ)^2))] with i hi hm
  intro S hs hS
  have h := (Y.p i).marks.sub hs
  constructor
  · have hn : (D.N S : ℝ) ≤ B * Y.size i :=
      (Nat.cast_le.mpr (H.CutAux.vertex_bound h.line)).trans hi
    unfold Large
    calc
      _ ≤ δ / B^2 * (B * Y.size i)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) (by positivity)
      _ = δ * Y.size i ^ 2 := by field_simp
      _ ≤ _ := hS
  · obtain ⟨h₁,h₂⟩ := D.ratio_bounds h.slim
    exact Nat.cast_le.mp (le_of_sq_le_sq ((hm.trans hS).trans (h₁.trans h₂)) (Nat.cast_nonneg _))

theorem core_small (z : Lens Y C F) : ∃ (M : ℕ → ℕ) (H : ℝ), 0 < H ∧
    ∀ᶠ i in z.U, (coreE z i).card ≤ M (k i) ∧ coreE z i ⊆ boundedEdges z H i := by
  obtain ⟨L,_,hz⟩ := z.lines (a.K+1)
  refine ⟨fun n => ⌈(L * n)^2⌉₊, giant a * (a.K+1),
    mul_pos (zero_lt_one.trans_le (giant_le a)) (by linarith [a.hk]), ?_⟩
  filter_upwards [hz,z.good] with i hi hw
  have hv : ∀ e ∈ coreE z i, ∀ j, v e j ∈ (z.atI i).zone (a.K+1) :=
    fun _ he j => B.centers z i ((Finset.mem_filter.mp he).2 j)
  constructor
  · have hn : (D.N (coreE z i) : ℝ) ≤ L * k i :=
      (Nat.cast_le.mpr (H.CutAux.vertex_bound hv)).trans hi
    have hs : coreE z i ⊆ (z.atI i).E := Finset.filter_subset _ _
    obtain ⟨h₁,h₂⟩ := D.ratio_bounds ((z.atI i).page.marks.slim.sub hs)
    exact Nat.cast_le.mp ((h₁.trans h₂).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2).trans (Nat.le_ceil _)))
  · intro e he
    have hm := (Finset.mem_filter.mp he).1
    have hb (j : R) := (View.mem_zone.mp (hv e he j)).2
    exact Finset.mem_filter.mpr ⟨hm,View.cross_bnd hw
      ((z.atI i).page.marks.pair hm (by decide : (0 : R) ≠ 1)) (hb 0) (hb 1)⟩

end Erdos104.I
