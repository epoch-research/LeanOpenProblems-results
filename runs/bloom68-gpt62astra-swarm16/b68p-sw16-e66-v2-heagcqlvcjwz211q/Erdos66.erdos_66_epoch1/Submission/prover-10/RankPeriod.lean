import Submission.PeriodRows
import Submission.RowNorm
import Submission.SlotCertificate
import Submission.ScheduleAdapter

/-! # Full-period means at the scheduled ranks

Only jointly active slots have to be paid for. They all belong to the right
stage's window, so the left stage can even be arbitrary in the main estimate.
The bounds specialize to the uniform unmarked and exponentially tilted marked
full-period means on the physical near stage list.
-/

namespace Erdos66.Stream.RankPeriod
open Finset Filter PeriodRows SlotCertificate RankBudget
open scoped Topology Classical
noncomputable section

abbrev P (C : Configuration) (ij : ℕ × ℕ) : ℕ := place C.B (width C ij.1 ij.2)
abbrev fullMean (C : Configuration) (p : ℕ→ℕ) (n : ℕ) (ij : ℕ×ℕ) : ℝ :=
  (∑ a∈range (P C ij), normMask C p ij.1 ij.2 n a)/(P C ij:ℝ)
abbrev markedMean (C : Configuration) (p : ℕ→ℕ) (bad : ℕ→ℕ×ℕ→Prop) (n : ℕ) (ij : ℕ×ℕ) : ℝ :=
  (∑ a∈range (P C ij), markedMask C p bad ij.1 ij.2 n a)/(P C ij:ℝ)

/-- A pointwise normalized input for every active slot; equivalent to the
physical row hypotheses in the scalar slot certificate. -/
theorem quality_scalar {k b : ℕ} (d : ScalarSlot k b) :
    RowNorm.Quality b d.p d.S (ambiguous d.S d.col) (delta k) (gamma k) :=
  RowNorm.quality_of_counts d.bpos (fun x hx => mem_range.mpr (d.bounded x hx))
    d.density d.base_eq.symm d.close d.marked

/-- The raw and marked full-period estimates in mean units, for a pair of
physical stages. Multiplication by `exp W` is included in the marked bound. -/
theorem mean_budget (C : Configuration) (p : ℕ→ℕ) (bad : ℕ→ℕ×ℕ→Prop)
    (i j n : ℕ) {δ γ : ℕ→ℝ} {W ε : ℝ} (hB : ∀r, 0<C.B r)
    (hQ : ∀r, (r∈Ico (C.lo i) (C.hi i) ∨ r∈Ico (C.lo j) (C.hi j)) →
      RowNorm.Quality (C.B r) (p r) (C.S r) (bad r) (δ r) (γ r))
    (he : 0≤ε) (he' : ε≤1/2) (hd0 : ∀r∈shared C i j, 0≤δ r)
    (hd1 : ∀r∈shared C i j, δ r≤1) (hg0 : ∀r∈shared C i j, 0≤γ r)
    (hn : ∀r∈shared C i j, ((shared C i j).card:ℝ)*δ r ≤ ε)
    (hm : ∀r∈shared C i j, ((shared C i j).card:ℝ)*Real.exp W*γ r ≤ ε) :
    |fullMean C p n (i,j)-1| ≤ 2*ε ∧ Real.exp W * markedMean C p bad n (i,j) ≤ 2*ε := by
  let J := shared C i j
  let U := width C i j
  let l (r:ℕ) : ℝ := if r∈J then 1-δ r else 1
  let u (r:ℕ) : ℝ := if r∈J then 1+δ r else 1
  have hl (r : ℕ) (_ : r<U) : 0≤l r := by dsimp only [l]; split_ifs <;> first | linarith [hd1 r ‹r∈J›] | norm_num
  have hu (r : ℕ) (_ : r<U) : 0≤u r := by dsimp only [u]; split_ifs <;> first | linarith [hd0 r ‹r∈J›] | norm_num
  have hj : J ⊆ range U := fun r hr => mem_range.mpr ((mem_Ico.mp (mem_inter.mp hr).1).2.trans_le (le_max_left ..))
  have hr (r : ℕ) (_ : r<U) (t : ℤ) : PeriodRows.row (C.B r) (slot C p i j r) t ∈
      Set.Icc (l r * C.B r) (u r * C.B r) :=
    RowNorm.row_bounds (M:=bad) (i:=i) (j:=j) t (hB r) (hQ r)
  have hmark (r : ℕ) (hr : r∈J) (t : ℤ) : PeriodRows.row (C.B r) (markedSlot bad (slot C p i j) r) t ≤ γ r*(u r * C.B r) := by
    have hu1 : (1:ℝ)≤u r := by simp [u,hr,hd0 r hr]
    exact (RowNorm.row_marked_bounds (M:=bad) t (show r∈RowNorm.common C i j from hr) (hQ r (.inl (mem_inter.mp hr).1))).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hu1) (hg0 r hr))
  have h₁ := full_rows C hB p i j n hl hu hr 0
  have h₂ := marked_rows C hB p bad i j n hu hg0 (fun r h t => (hr r h t).2) hmark 0
  have hbd := RowNorm.product_budget (range U) J hj δ γ he he' hd0 hg0 hn hm
  let q := P C (i,j)
  have hq : 0<(q:ℝ) := Nat.cast_pos.mpr (place_pos hB _)
  simp only [zero_add, Nat.Ico_zero_eq_range] at h₁ h₂
  change (1-ε ≤ ∏ r∈range U, l r) ∧ (∏ r∈range U, u r) ≤ 1+2*ε ∧
    Real.exp W*(∏ r∈range U,u r)*(∑r∈J,γ r) ≤ 2*ε at hbd
  have hl' := (mul_le_mul_of_nonneg_right hbd.1 hq.le).trans h₁.1
  have hu' := h₁.2.trans (mul_le_mul_of_nonneg_right hbd.2.1 hq.le)
  have ml : 1-ε≤fullMean C p n (i,j) := (le_div_iff₀ hq).mpr hl'
  have mu : fullMean C p n (i,j)≤1+2*ε := (div_le_iff₀ hq).mpr hu'
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have hb' : markedMean C p bad n (i,j) ≤ (∑ r∈J, γ r)*(∏ r∈range U,u r) := (div_le_iff₀ hq).mpr h₂
  exact (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le).trans (by linarith only [hbd.2.2])

theorem eps_le_half {r : ℕ} (hr : 0<r) : eps r ≤ 1/2 := by
  unfold eps
  have h : (2:ℝ)≤r+1 := by exact_mod_cast (by omega : 2≤r+1)
  exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num : (2:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) h _))

variable {Gd : ℕ→ℕ→Prop} {F : ℕ→ℝ} (s : Sliding.Chain Gd F)
variable (S : ℕ→Finset ℕ) (col : ℕ→ℕ→ℕ) (p : ℕ→ℕ) (bad : ℕ→ℕ×ℕ→Prop)

/-- A scheduled error tolerance for both full-period mask means. -/
def tolerance (J : ℕ) : ℝ := 2*eps (s.r J)

theorem tolerance_nonneg (J : ℕ) : 0≤tolerance s J := mul_nonneg zero_le_two (eps_pos _).le

theorem tolerance_tendsto : Tendsto (tolerance s) atTop (𝓝 0) := by
  have h := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp s.rank_tendsto
  have ha : Tendsto (fun J => (s.r J:ℝ)+1) atTop atTop := h.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have hb := (tendsto_pow_atTop (α:=ℝ) (n:=8) (by decide)).comp ha
  change Tendsto (fun J => 2*(1/(s.r J+1:ℝ)^8)) atTop (𝓝 0)
  simpa [one_div] using hb.inv_tendsto_atTop.const_mul 2

/-- The uniform estimate is stronger than a near-row bound: the left epoch
is arbitrary, and we only use adjacency of the right epoch to the target. -/
theorem eventually_pair
    (hQ : ∀r, RowNorm.Quality (s.B r) (p (r+1)) (S r) (bad (r+1)) (delta (s.r r)) (gamma (s.r r))) :
    ∀ᶠ J in atTop, ∀ (i j : ℕ), j≤J → J≤j+1 → ∀ n W, W≤(nearWeight (s.r J):ℝ) →
      |fullMean (s.config S col) p n (i+1,j+1)-1| ≤ tolerance s J ∧
      Real.exp W*markedMean (s.config S col) p bad n (i+1,j+1) ≤ tolerance s J := by
  obtain ⟨M,hM⟩ := s.prefix_bounds.exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (M+1)] with J hJM i j hj hJj n W hW
  let C := s.config S col
  let V := shared C (i+1) (j+1)
  let D (r:ℕ) := delta (s.r (r-1))
  let E (r:ℕ) := gamma (s.r (r-1))
  have hpre := hM j (by omega)
  have hR := (s.rank_mono hJj).trans (s.rank_step j)
  have hma (r : ℕ) (hr : r∈V) : s.r J ≤ s.r (r-1)+4 := by
    have hband := (mem_Ico.mp (mem_inter.mp hr).2).1
    change s.lo j + 1 ≤ r at hband
    have hh := s.rank_mono (show s.lo j ≤ r-1 by omega)
    have := hpre.2.2.1
    omega
  have hc : V.card ≤ s.r J ^2 := calc
    V.card ≤ (Ico (C.lo (j+1)) (C.hi (j+1))).card := card_le_card inter_subset_right
    _ = s.hi j - s.lo j := by simp [C,Sliding.Chain.config,Nat.card_Ico]
    _ ≤ j-s.lo j := Nat.sub_le_sub_right (Nat.sub_le ..) _
    _ ≤ s.r j^2 := hpre.2.2.2
    _ ≤ s.r J^2 := Nat.pow_le_pow_left (s.rank_mono hj) 2
  have hc' : (V.card:ℝ) ≤ (s.r J+1:ℝ)^4 := calc
    _ ≤ (s.r J:ℝ)^2 := by exact_mod_cast hc
    _ ≤ (s.r J+1:ℝ)^2 := by gcongr; linarith
    _ ≤ (s.r J+1:ℝ)^4 := pow_le_pow_right₀ (by have : (0:ℝ) ≤ s.r J := Nat.cast_nonneg _; linarith) (by decide)
  refine mean_budget C p bad (i+1) (j+1) n (δ:=D) (γ:=E) (fun r=> Nat.zero_lt_one.trans (s.aug_pos r))
    (fun r hr => ?_) (eps_pos _).le (eps_le_half (s.posr J))
    (fun _ _=>delta_nonneg _) (fun _ _=>delta_le_one _) (fun _ _=>gamma_nonneg _) ?_ ?_
  · cases r with
    | zero => rcases hr with hr|hr <;> have := (mem_Ico.mp hr).1 <;> simp [C,Sliding.Chain.config] at this
    | succ r => exact hQ r
  · intro r hr; exact normal_budget (hma r hr) (Nat.cast_nonneg _) hc'
  · intro r hr; exact mark_budget (hma r hr) (Nat.cast_nonneg _) hc' hW

/-- The precise shifted-and-filtered natural-target list (definitionally
`ScheduledHalf.T` in the analytic half-row wrapper). -/
abbrev T (n : ℕ) : Finset (ℕ×ℕ) :=
  ((s.nearList n).filter (fun ij => s.hi ij.2 ≤ ij.1)).image (fun ij => (ij.1+1,ij.2+1))

theorem eventually_near
    (hQ : ∀r, RowNorm.Quality (s.B r) (p (r+1)) (S r) (bad (r+1)) (delta (s.r r)) (gamma (s.r r))) :
    ∀ᶠ J in atTop, ∀ n∈(s.config S col).cell (J+1), ∀ ij∈T s n, ∀ W≤(nearWeight (s.r J):ℝ),
      |fullMean (s.config S col) p n ij-1| ≤ tolerance s J ∧
      Real.exp W*markedMean (s.config S col) p bad n ij ≤ tolerance s J := by
  filter_upwards [eventually_pair s S col p bad hQ] with J h n hn ij hij W hW
  rcases mem_image.mp hij with ⟨ij, hp, rfl⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp ((s.config_cell_succ S col J) ▸ hn)
  have he := s.epoch_eq_of_bounds hl hu
  rcases mem_image.mp (mem_filter.mp hp).1 with ⟨⟨a,b⟩,hab,hp⟩
  have ha := mem_range.mp (mem_product.mp hab).1
  subst ij
  rw [he]
  dsimp only at ha ⊢
  exact h _ _ (by omega) (by omega) n W hW

/-- The frozen physical stage list. This definition is independent of the
analytic half-row filter and is definitionally equal to `ScheduledHalf.TStage`. -/
abbrev TStage (J : ℕ) : Finset (ℕ×ℕ) :=
  (((((range 2) ×ˢ (range 2049)).image (fun z => (J-z.1-z.2,J-z.1))).filter
    (fun ij => s.hi ij.2 ≤ ij.1))).image (fun ij => (ij.1+1,ij.2+1))

/-- The target `n` can be arbitrary: the row estimates are simultaneous in
the modular right-hand sides of every slot. -/
theorem eventually_stage
    (hQ : ∀r, RowNorm.Quality (s.B r) (p (r+1)) (S r) (bad (r+1)) (delta (s.r r)) (gamma (s.r r))) :
    ∀ᶠ J in atTop, ∀ n, ∀ ij∈TStage s J, ∀ W≤(nearWeight (s.r J):ℝ),
      |fullMean (s.config S col) p n ij-1| ≤ tolerance s J ∧
      Real.exp W*markedMean (s.config S col) p bad n ij ≤ tolerance s J := by
  filter_upwards [eventually_pair s S col p bad hQ] with J h n ij hij W hW
  rcases mem_image.mp hij with ⟨ij,hp,rfl⟩
  rcases mem_image.mp (mem_filter.mp hp).1 with ⟨⟨a,b⟩, hab, rfl⟩
  have ha := mem_range.mp (mem_product.mp hab).1
  dsimp only at ha ⊢
  exact h _ _ (by omega) (by omega) n W hW

end
end Erdos66.Stream.RankPeriod
