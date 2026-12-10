import FormalConjecturesUtil

/-! Realizing finite edge reversals by small rotations on individual radii. -/
open Real Filter Finset EuclideanGeometry Topology
namespace Erdos97.Polar
noncomputable section

private def r (ε w : ℝ) := 1 + ε^2*w/4
private def sg (s : Bool) : ℝ := if s then -1 else 1
private theorem sg_same (s : Bool) : sg s * sg s = 1 := by cases s <;> norm_num [sg]
private theorem sg_diff {s t : Bool} (h : s ≠ t) : sg s * sg t = -1 := by cases s <;> cases t <;> norm_num [sg] at *
private def pol (r t : ℝ) : ℝ² := !₂[r * cos t, r * sin t]
private def dot (P : ℝ²) : ℝ² →ₗ[ℝ] ℝ := P 0 • EuclideanSpace.projₗ 0 + P 1 • EuclideanSpace.projₗ 1
private theorem dot_pol (a b s t : ℝ) : dot (pol a s) (pol b t) = (a*b) * cos (t-s) := by
  simp [dot, pol, PiLp.projₗ, cos_sub]; ring
private theorem sqdist (a b s t : ℝ) : dist (pol a s) (pol b t)^2 = a^2+b^2-2*a*b * cos (t-s) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [pol, Fin.sum_univ_two, Real.dist_eq, cos_sub]
  nlinarith only [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t,
    show a^2 * (sin s ^ 2 + cos s ^ 2) = a^2 by rw [sin_sq_add_cos_sq]; ring,
    show b^2 * (sin t ^ 2 + cos t ^ 2) = b^2 by rw [sin_sq_add_cos_sq]; ring]

/-- Uniform small angle corrections for finitely many prescribed near-antipodal edges. -/
theorem realize
    (nearby : ∀ a b d K : ℝ, 0<d → a+b=d^2 → 0<K → ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ δ : ℝ, |δ| < K*ε ∧ r ε a ^ 2 + r ε b ^ 2 + 2 * r ε a * r ε b * cos (ε*d+δ) = 4)
    (support : ∀ a b d : ℝ, b-a < 2*d^2 → ∃ K>0, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ θ : ℝ, |θ| ≤ K*ε → r ε b * cos (ε*d+θ) < r ε a)
    {I E : Type*} [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E]
    (a b : E → I) (side : I → Bool) (x w : I → ℝ)
    (hsep : ∀ i j, i ≠ j → side i = side j → w j - w i < 2*(x j - x i)^2)
    (hdiff : ∀ e, side (a e) ≠ side (b e))
    (hedge : ∀ e, w (a e) + w (b e) = (x (b e)-x (a e))^2)
    (hpos : ∀ e, x (a e) ≠ x (b e)) :
    ∃ point : I → Finset E → ℝ²,
      ConvexIndep (Set.range (fun z : I × Finset E => point z.1 z.2)) ∧
      (∀ {i j : I} {B C : Finset E}, point i B = point j C → i=j) ∧
      (∀ e B, e ∉ B → dist (point (a e) B) (point (b e) (insert e B))=2) := by
  classical
  have heps : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have hrad (i : I) : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < r ε (w i) := by
    have l : Continuous (fun ε : ℝ => r ε (w i)) := by unfold r; fun_prop
    exact (l.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by simp [r])
  have hpair (ij : I × I) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ θ : ℝ, |θ| ≤ K*ε → ij.1 ≠ ij.2 →
        sg (side ij.1)*sg (side ij.2)*r ε (w ij.2) * cos (ε*(x ij.2-x ij.1)+θ) < r ε (w ij.1) := by
    obtain ⟨i,j⟩ := ij
    dsimp only
    by_cases he : i=j
    · exact ⟨1,one_pos,.of_forall fun _ _ _ hn => (hn he).elim⟩
    by_cases hs : side i = side j
    · obtain ⟨K,hK,h⟩ := support (w i) (w j) (x j - x i) (hsep i j he hs)
      refine ⟨K,hK,?_⟩
      filter_upwards [h] with ε hε θ hθ _ using (by simpa [hs,sg_same] using hε θ hθ)
    · refine ⟨1,one_pos,?_⟩
      have l : Tendsto (fun ε : ℝ => ε*(|x j-x i|+1)) (𝓝[>] (0:ℝ)) (𝓝 (0*(|x j-x i|+1))) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hl := l.eventually_lt_const (show 0*(|x j-x i|+1)< π/2 by nlinarith [pi_pos])
      filter_upwards [heps,hrad i,hrad j,hl] with ε hε hi hj hsm θ hθ _
      have ha : |ε * (x j - x i) + θ| < π/2 := by
        calc _ ≤ |ε*(x j-x i)|+|θ| := abs_add_le ..
             _ ≤ ε*(|x j-x i|+1) := by rw [abs_mul, abs_of_pos hε]; linarith
             _ < _ := hsm
      have hc := Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)
      rw [sg_diff hs]; nlinarith [mul_pos hj hc]
  choose K hKpair hprop using hpair
  let K₀ := univ.inf' univ_nonempty K
  have hK₀ : 0 < K₀ := lt_inf'_iff univ_nonempty |>.mpr (fun i _ => hKpair i)
  let C := K₀ / (2*((Fintype.card E : ℝ)+1))
  have hC : 0<C := by dsimp [C]; positivity
  have signed (e : E) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ : ℝ, |δ| < C*ε ∧
      r ε (w (a e))^2 + r ε (w (b e))^2 + 2*r ε (w (a e))*r ε (w (b e)) * cos (ε*(x (b e)-x (a e))+δ) = 4 := by
    let d := x (b e)-x (a e)
    have hd : d ≠ 0 := sub_ne_zero.mpr (hpos e).symm
    have hh := nearby (w (a e)) (w (b e)) |d| C (abs_pos.mpr hd) (by simpa [sq_abs,d] using hedge e) hC
    filter_upwards [hh] with ε hh
    obtain ⟨δ,hδ,hh⟩ := hh
    by_cases h : 0<d
    · exact ⟨δ,hδ,by simpa only [abs_of_pos h] using hh⟩
    · refine ⟨-δ,by simpa using hδ,?_⟩
      rw [abs_of_nonpos (le_of_not_gt h)] at hh
      change _ + _ + _ * cos (ε*d + -δ) = 4
      convert hh using 3 <;> first | rfl | (rw [← cos_neg (ε*d + -δ)]; ring_nf)
  have H := (heps.and ((eventually_all.mpr hrad).and ((eventually_all.mpr hprop).and (eventually_all.mpr signed)))).exists
  obtain ⟨ε,hε,hr,hh,hd⟩ := H
  choose δ hδ hdist using hd
  let shift (B : Finset E) := ∑ e ∈ B, δ e
  have hle (B : Finset E) : |shift B| ≤ (Fintype.card E : ℝ)*(C*ε) := by
    calc _ ≤ ∑ e ∈ B, |δ e| := abs_sum_le_sum_abs ..
         _ ≤ ∑ _ ∈ B, C*ε := sum_le_sum fun e _ => (hδ e).le
         _ = (B.card:ℝ)*(C*ε) := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast B.card_le_univ) (by positivity)
  have bound (B D : Finset E) : |shift D-shift B| ≤ K₀*ε := by
    have := abs_sub_le (shift D) 0 (shift B)
    rw [sub_zero, zero_sub, abs_neg] at this
    have hc : C * (2*((Fintype.card E:ℝ)+1)) = K₀ := by dsimp [C]; field_simp
    nlinarith only [this,hle D,hle B,congrArg (· * ε) hc, mul_pos hC hε]
  let angle i (B : Finset E) := ε*x i+shift B
  let R i := sg (side i)*r ε (w i)
  let P i B := pol (R i) (angle i B)
  have dotself (i : I) (B : Finset E) : dot (P i B) (P i B) = (r ε (w i))^2 := by
    simp [P,dot_pol,R, sq]; calc _ = (sg (side i) * sg (side i)) * (r ε (w i)*r ε (w i)) := by ring
                                 _ = _ := by rw [sg_same]; ring
  have sep0 {i j : I} (B D : Finset E) (hne : i≠j) : dot (P i B) (P j D)<dot (P i B) (P i B) := by
    have hbb := le_trans (bound B D) (mul_le_mul_of_nonneg_right (inf'_le K (mem_univ (i,j))) hε.le)
    have huv := hh (i,j) (shift D-shift B) hbb hne
    rw [dotself]; dsimp only [P]; rw [dot_pol]
    have ha : angle j D - angle i B = ε*(x j-x i) + (shift D-shift B) := by dsimp [angle]; ring
    rw [ha]; dsimp only [R]; nlinarith only [mul_lt_mul_of_pos_left huv (hr i)]
  refine ⟨P,?_,?_,?_⟩
  · intro q hq hconv
    obtain ⟨⟨i,B⟩,rfl⟩ := hq
    apply lt_irrefl (dot (P i B) (P i B))
    refine convexHull_min ?_ (convex_halfSpace_lt (dot (P i B)).isLinear _) hconv
    rintro v ⟨⟨⟨j,D⟩,rfl⟩,hne⟩
    change P j D ≠ P i B at hne
    by_cases he : i=j
    · subst j
      have posd : 0<dist (P i B) (P i D) := dist_pos.mpr hne.symm
      have l : dist (P i B) (P i D)^2 = _ := sqdist (R i) (R i) (angle i B) (angle i D)
      change dot (P i B) (P i D) < dot (P i B) (P i B)
      dsimp only [P]; simp only [dot_pol, sub_self, cos_zero, mul_one]
      nlinarith only [l, sq_pos_of_pos posd]
    · exact sep0 B D he
  · intro i j B D he; by_contra hij; exact (lt_irrefl _) (he ▸ sep0 B D hij)
  · intro e B he
    have ha : angle (b e) (insert e B) - angle (a e) B = ε*(x (b e)-x (a e))+δ e := by
      dsimp [angle,shift]; rw [sum_insert he]; ring
    have H := sqdist (R (a e)) (R (b e)) (angle (a e) B) (angle (b e) (insert e B))
    rw [ha] at H
    change dist (P (a e) B) (P (b e) (insert e B))^2 = _ at H
    change dist (P (a e) B) (P (b e) (insert e B)) = 2
    have H0 := hdist e; have hsg := sg_diff (hdiff e)
    have H' : R (a e)^2 = r ε (w (a e))^2 := by dsimp [R]; rw [mul_pow, sq, sg_same, one_mul]
    have H'' : R (b e)^2 = r ε (w (b e))^2 := by dsimp [R]; rw [mul_pow, sq, sg_same, one_mul]
    have Hm : R (a e)*R (b e) = -(r ε (w (a e))*r ε (w (b e))) := by
      dsimp only [R]; linear_combination (r ε (w (a e))*r ε (w (b e)))*hsg
    rw [H',H''] at H
    have Hs : dist (P (a e) B) (P (b e) (insert e B))^2 = 4 := by
      nlinarith only [H,H0,congrArg (· * (2 * cos (ε*(x (b e)-x (a e))+δ e))) Hm]
    nlinarith only [Hs, dist_nonneg (x:=P (a e) B) (y:=P (b e) (insert e B))]
end
end Erdos97.Polar
