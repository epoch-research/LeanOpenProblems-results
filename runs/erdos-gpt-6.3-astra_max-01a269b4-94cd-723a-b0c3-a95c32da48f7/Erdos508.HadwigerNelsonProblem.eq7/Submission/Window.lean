import Submission.Invariant

/-! # Averages on a small interval for arbitrary bounded functions

We need the continuity of an average with respect to translating the interval,
but do not require the functions under the average to be measurable.
-/

namespace Erdos508.Average
open Set Filter Topology
noncomputable section

lemma Bnd.abs {α : Type*} {f : α → ℝ} (h : Bnd f) : Bnd (fun x => |f x|) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x => by rw [abs_abs]; exact hC _⟩

def Nice (M : Mean ℝ) := ∀ f, Bnd f → Continuous (fun a => M (fun x => f (x+a)))

def Trans (T : Mean ℝ) := ∀ (a : ℝ) f, Bnd f → T (fun x => f (a+x)) = T f

lemma has_trans : ∃ T, Trans T := add_invariant ℝ

lemma Trans.right {T : Mean ℝ} (hT : Trans T) (a : ℝ) (f : ℝ → ℝ) (hf : Bnd f) :
    T (fun x => f (x + a)) = T f := by
  simpa only [add_comm a] using hT a _ hf

lemma frac_bnd : Bnd (Int.fract : ℝ → ℝ) :=
  ⟨1,fun x => by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le⟩

lemma frac_shift {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x : ℝ) :
    Int.fract (x + a) = Int.fract x + a - (if 1 ≤ Int.fract x + a then 1 else 0) := by
  have ht := Int.fract_lt_one x
  have hl := Int.fract_nonneg x
  have e : Int.fract (x+a) = Int.fract (Int.fract x + a) := by
    change Int.fract (x+a) = Int.fract (x - ↑⌊x⌋ + a)
    rw [show x - ↑⌊x⌋ + a = x+a-↑⌊x⌋ by ring,Int.fract_sub_intCast]
  rw [e]
  split_ifs with v
  · have u := (Int.fract_eq_self (a := Int.fract x + a - 1)).mpr
      ⟨by linarith,by linarith⟩
    simpa using u
  · rw [sub_zero]
    exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩

lemma wrap_bnd (a : ℝ) : Bnd (fun x => if 1 ≤ Int.fract x + a then (1:ℝ) else 0) := by
  refine ⟨1,fun _ => ?_⟩
  dsimp
  split_ifs <;> norm_num

lemma Trans.wrap {T : Mean ℝ} (h : Trans T) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    T (fun x => if 1 ≤ Int.fract x + a then (1:ℝ) else 0) = a := by
  have e := h.right a _ frac_bnd
  simp_rw [frac_shift ha hb] at e
  rw [T.sub (frac_bnd.add (Bnd.const a)) (wrap_bnd a),
    T.add frac_bnd (Bnd.const a),T.const] at e
  linarith

def window (T : Mean ℝ) (b d : ℝ) := T.along (fun x => b + d * Int.fract x)

lemma Trans.incr {T : Mean ℝ} (h : Trans T) {b d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (u v : ℝ) (hu : u ≤ v) (hv : v-u ≤ d) :
    let M := window T b d
    |M (fun x => f (x+v)) - M (fun x => f (x+u))| ≤ 2*C/d*(v-u) := by
  let a := (v-u)/d
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) hd.le
  have hb : a ≤ 1 := (div_le_one hd).mpr hv
  let F (s : ℝ) (x : ℝ) := f (b+d*Int.fract x+s)
  have bd (s) : Bnd (F s) := ⟨C,fun x => hf _⟩
  let W := fun x => if 1 ≤ Int.fract x + a then (1:ℝ) else 0
  let G := fun x => F v x - F u (x+a)
  have bg : Bnd G := (bd v).sub ((bd u).comp (·+a))
  have lt (x) : |G x| ≤ 2*C*W x := by
    unfold W G F
    split_ifs with w
    · have p := abs_sub (f (b+d*Int.fract x+v)) (f (b+d*Int.fract (x+a)+u))
      linarith [hf (b+d*Int.fract x+v), hf (b+d*Int.fract (x+a)+u)]
    · rw [frac_shift ha hb,if_neg w,sub_zero]
      rw [show b+d*(Int.fract x+a)+u = b+d*Int.fract x+v by unfold a; field_simp; ring]
      simp
  have b' := Bnd.scale (2*C) (wrap_bnd a)
  have l := T.mono bg b' (fun x => le_trans (le_abs_self _) (lt x))
  have r := T.mono (Bnd.scale (-1) bg) b' (fun x => by
    simp only [neg_one_mul]; exact le_trans (neg_le_abs _) (lt x))
  rw [T.scale _ bg] at r
  have e : T (fun x => 2*C*(if 1 ≤ Int.fract x + a then (1:ℝ) else 0)) =
      2*C/d*(v-u) := by rw [T.scale _ (wrap_bnd _),h.wrap ha hb]; unfold a; ring
  rw [e] at r l
  have ub : |T G| ≤ 2*C/d*(v-u) := abs_le.mpr ⟨by linarith,l⟩
  unfold G at ub
  rw [T.sub (bd v) ((bd u).comp (·+a)),h.right a _ (bd u)] at ub
  exact ub

lemma Trans.nice_window {T : Mean ℝ} (hT : Trans T) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    Nice (window T b d) := by
  rintro f ⟨C,hf⟩
  apply continuous_iff_continuousAt.mpr
  intro a
  have h : Tendsto (fun v : ℝ => 2*C/d*|v-a|) (𝓝 a) (𝓝 0) := by
    simpa using ((show Continuous (fun v : ℝ => 2*C/d*|v-a|) by fun_prop).tendsto a)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε), Metric.ball_mem_nhds a hd] with v hv hv'
  rw [Metric.mem_ball,Real.dist_eq] at hv'
  change 2*C/d*|v-a| < ε at hv
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hv
  rcases le_total a v with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at hv' ⊢
    exact hT.incr hd hf a v e hv'.le
  · rw [abs_sub_comm v, abs_of_nonneg (sub_nonneg.mpr e)] at hv' ⊢
    rw [abs_sub_comm]
    exact hT.incr hd hf v a e hv'.le

lemma window_mem {b d : ℝ} (hd : 0 < d) (x : ℝ) :
    b+d*Int.fract x ∈ Ico b (b+d) :=
  ⟨le_add_of_nonneg_right (mul_nonneg hd.le (Int.fract_nonneg _)),
  add_lt_add_right (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hd) _⟩

lemma window_mono (T : Mean ℝ) {b d : ℝ} (hd : 0 < d) {f g : ℝ → ℝ}
    (hf : Bnd f) (hg : Bnd g) (h : ∀ x ∈ Ico b (b+d), f x ≤ g x) :
    window T b d f ≤ window T b d g :=
  T.mono (hf.comp (fun x => b+d*Int.fract x)) (hg.comp _) (fun x => h _ (window_mem hd x))

end
end Erdos508.Average
