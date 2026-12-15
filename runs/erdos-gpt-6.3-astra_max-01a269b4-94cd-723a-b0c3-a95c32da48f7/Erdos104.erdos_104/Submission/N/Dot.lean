import Submission.N.Fields

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {l : Line z} {x r : ℝ} {Q : Film z κ} {g : Chart ι} {b d : ι → Pay}
theorem central_value (hh : EquippedLab h C) {u : Vec ι} (ha : Accounts h Q l x r u)
    (hl : l.Active) (hr : 0 < r) {ε y : ℝ} (he : ∀ X : ℝ, |X-x| ≤ r → |Q.out l X - y| ≤ ε) :
    |h.val l ⬝ᵥ u - y| ≤ ε := by
  have hd := Erdos104.H.flat hh.equip z l hl
  have ht : 0 < l.θ x r := by rw [hd.2 x r hr]; exact mul_pos hd.1 (sq_pos_of_pos hr)
  have hf := l.fund x r hr
  rw [mul_one] at hf
  have hb (t : Line z) :
      (y-ε) * Z.cone l x r (fun _ => 1) t ≤ Z.cone l x r (fun s => Q.out l (l.inter s)) t ∧
      Z.cone l x r (fun s => Q.out l (l.inter s)) t ≤ (y+ε) * Z.cone l x r (fun _ => 1) t := by
    by_cases hn : l.role = t.role
    · simp [Z.cone, hn]
    simp only [Z.cone, if_neg hn, mul_one]
    by_cases hx : |l.inter t - x| ≤ r
    · obtain ⟨h₁,h₂⟩ := abs_le.mp (he _ hx)
      have hp : 0 ≤ tent x r (l.inter t) := le_max_left _ _
      rw [mul_comm (y-ε), mul_comm (y+ε)]
      exact ⟨mul_le_mul_of_nonneg_left (by linarith only [h₁]) hp,
        mul_le_mul_of_nonneg_left (by linarith only [h₂]) hp⟩
    · simp [tent, max_eq_left (sub_nonpos.mpr (le_of_not_ge hx))]
  have hlo := ((hf.mul (y-ε)).mono ha.1 fun t => (hb t).1)
  have hhi := (ha.1.mono (hf.mul (y+ε)) fun t => (hb t).2)
  rw [mul_comm (l.θ x r)] at hlo hhi
  exact abs_le.mpr ⟨by linarith only [le_of_mul_le_mul_right hlo ht],
    by linarith only [le_of_mul_le_mul_right hhi ht]⟩

theorem surplus (hh : EquippedLab h C) (hs : Strong h z) {v : Vec ι} (hv : v ≠ 0)
    (j : R) (m b x r : ℝ) (hr : 0 < r) (hm : ∀ t : Line z, t.role ≠ j → 1 ≤ a.K * |m - t.m|) :
    ∃ ε : ℝ, 0 < ε ∧ Thick (fun t : Line z => t.Active ∧ t.role ≠ j ∧
      ε ≤ tent x r ((t.b-b)/(m-t.m)) * (v ⬝ᵥ h.val t)^2) := by
  have hex : ∃ j' y, j' ≠ j ∧ h.Supp z j' y ∧ v ⬝ᵥ y ≠ 0 := by
    by_contra! hn
    exact hv (hs j v hn)
  obtain ⟨j',y,hj,hy,hv'⟩ := hex
  have hd : m - y h.m ≠ 0 := by
    intro heq
    have hk := zero_lt_one.trans_le a.hk
    obtain ⟨_,ht⟩ := hy
    obtain ⟨t,ha,htj,_,hty⟩ := (ht (1/a.K) (by positivity)).witness
    have hsep := hm t (by rwa [htj])
    rw [sub_eq_zero.mp heq, abs_sub_comm, ← (L.normed hh ha).2, ← Real.dist_eq] at hsep
    have hlt := (dist_le_pi_dist (h.val t) y h.m).trans_lt hty
    exact (not_lt_of_ge hsep) ((lt_div_iff₀' hk).mp hlt)
  let p : ℝ × Vec ι := (b + (m - y h.m)*x,y)
  let φ := fun q : ℝ × Vec ι => tent x r ((q.1-b)/(m-q.2 h.m)) * (v ⬝ᵥ q.2)^2
  have hc : ContinuousAt φ p := by
    have hx : ContinuousAt (fun q : ℝ × Vec ι => (q.1-b)/(m-q.2 h.m)) p :=
      (continuous_fst.sub continuous_const).continuousAt.div
        (continuous_const.sub ((continuous_apply h.m).comp continuous_snd)).continuousAt hd
    exact (continuousAt_const.max (continuousAt_const.sub (hx.sub continuousAt_const).abs)).mul
      ((continuous_const.dotProduct continuous_snd).pow 2).continuousAt
  have hp : 0 < φ p := by
    dsimp [φ,p]
    rw [add_sub_cancel_left, mul_comm (m-y h.m), mul_div_cancel_right₀ _ hd]
    exact mul_pos (lt_max_of_lt_right (by simpa using hr)) (sq_pos_of_ne_zero hv')
  have hn : ∀ᶠ q in 𝓝 p, φ p / 2 < φ q := hc.eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨_,half_pos hp,(L.cover hh hy p.1 hδ).mono ?_⟩
  rintro t ⟨ha,htj,hb,ht⟩
  refine ⟨ha,by rwa [htj],?_⟩
  rw [← (L.normed hh ha).2]
  exact (hnear (y := (t.b,h.val t)) (by rw [Prod.dist_eq,Real.dist_eq]; exact max_lt hb ht)).le

private lemma tent_sum (z : Lens Y C F) (H : ℝ) :
    ∃ M, Z.Sum (fun t : Line z => tent 0 H t.b) M := by
  let g : Cost := fun i t => tent 0 H ((z.atI i).b t)
  have hg : Localized z g := by
    refine ⟨max 1 H, one_pos.trans_le (le_max_left _ _), Eventually.of_forall fun i t _ => ?_⟩
    unfold g tent
    rw [sub_zero, abs_of_nonneg (le_max_left _ _)]
    refine ⟨max_le (zero_le_one.trans (le_max_left _ _))
      ((sub_le_self _ (abs_nonneg _)).trans (le_max_right _ _)), fun hn => ?_⟩
    exact le_max_of_le_right (le_of_not_gt fun he => hn (max_eq_left (sub_nonpos.mpr he.le)))
  exact ⟨massL z g, g, hg, fun t => (tent_cont z.time t.intercept 0 H).limUnder_eq, rfl⟩

theorem equal_sums {f : Line z → ℝ} {H : ℝ} (hf : ∀ l, 0 ≤ f l)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Z.Sum g 0 ∧ ∀ l, f l ≤ g l + ε * tent 0 H l.b) :
    ∀ δ : ℝ, 0 < δ → ¬ Thick (fun t => δ ≤ f t) := by
  intro δ hd ht
  obtain ⟨p,w,hw,hs,hp⟩ := ht.weight
  obtain ⟨M,hM⟩ := tent_sum z H
  let ε := δ*w / (|M|+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨g,hg,hb⟩ := h ε he
  have hle : δ*w ≤ 0 + ε*M := by
    apply (hs.mul δ).mono (hg.add (hM.mul ε))
    intro t
    refine le_trans ?_ (hb t)
    rcases hp t with h0 | ⟨h1,ht⟩
    · simpa [h0] using hf t
    · simpa [h1] using ht
  rw [zero_add] at hle
  have hlt := mul_lt_mul_of_pos_left ((le_abs_self M).trans_lt (lt_add_one _)) he
  rw [show ε * (|M|+1) = δ*w from div_mul_cancel₀ _ (by positivity)] at hlt
  exact hlt.not_ge hle

end Erdos104.N
