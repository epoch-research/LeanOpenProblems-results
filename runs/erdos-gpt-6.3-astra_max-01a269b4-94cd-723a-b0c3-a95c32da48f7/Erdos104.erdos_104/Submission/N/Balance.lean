import Submission.N.Frame
import Submission.N.Finance
import Submission.N.Telescope
import Submission.N.Spot
import Submission.N.Wall

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {l : Line z} {x r : ℝ} {Q : Film z κ} {g : Chart ι} {b d : ι → Pay}

private abbrev Lit (w : Crop z) (l : Line z) (x r : ℝ) :=
  ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 → p ∈ w.pulse.A i

private lemma dot_bound {u : ι → Pay} [Nonempty ι] (hu : ∀ j, Bounded w.pulse.s (u j))
    (hb : ∀ j, Bounded w.pulse.s (b j)) :
    Bounded w.pulse.s (fun i p => predVec u i p ⬝ᵥ predVec b i p) := by
  choose B hp hm using hu
  choose A ha hn using hb
  refine ⟨∑ j, B j * A j,Finset.sum_pos (fun j _ => mul_pos (hp j) (ha j)) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr hm,eventually_all.mpr hn] with i hi hj p hm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hi j _ hm) (hj j _ hm) (abs_nonneg _) (hp j).le

omit [Fintype ι] in
private lemma eval_b {N : ℝ} (hb : ∀ j, Bounds w.pulse.s (b j) N) (hi : Lit w l x r)
    {t : Line z} (hs : supported l t x r) (j : ι) :
    Tendsto (fun i => b j i (l.pair t i)) z.U (𝓝 (sample l t (b j))) ∧ |sample l t (b j)| ≤ N := by
  have hj := hb j
  unfold Bounds at hj
  rw [show w.pulse.s.U = z.U from w.Ueq] at hj
  have hd : ∀ᶠ i in z.U, |b j i (l.pair t i)| ≤ N := by
    filter_upwards [hj,sample_limit hi hs] with i h1 h2
    exact h1 _ ((w.inside i).1 (Finset.mem_inter.mp h2).2)
  have ht := Bd.tend (t := z.time) (f := fun i => b j i (l.pair t i)) ⟨N,by simpa using hd⟩
  exact ⟨ht,le_of_tendsto ht.abs hd⟩

private lemma consume (hr : 0 < r) (hi : Lit w l x r) (hθ : 0 < l.θ x r)
    {N : ℝ} (hp : 0 < N) (hb : ∀ j, Bounds w.pulse.s (b j) N) :
    ∃ u : Vec ι, ‖u‖ ≤ N ∧ ∀ j, contact l x r (fun t => sample l t (b j)) (u j) := by
  choose s _ hs using fun j => frame hr hi ⟨N,hp,hb j⟩ (q := fun t => sample l t (b j))
    (fun t ht => (eval_b hb hi ht _).1)
  refine ⟨fun j => s j/l.θ x r,(pi_norm_le_iff_of_nonneg hp.le).mpr fun j => ?_,fun j => ?_⟩
  · rw [Real.norm_eq_abs,abs_div, abs_of_pos hθ, div_le_iff₀ hθ]
    have hfund := l.fund x r hr
    rw [mul_one] at hfund
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [← neg_mul]; refine (hfund.mul (-N)).mono (hs j) fun t => ?_
      unfold Z.cone;split
      · simp
      next ht =>
        by_cases hv : tent x r (l.inter t) = 0
        · simp [hv]
        rw [mul_one,mul_comm (-N)]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (eval_b hb hi ⟨ht,hv⟩ j).2).1 (le_max_left _ _)
    · refine (hs j).mono (hfund.mul N) fun t => ?_
      unfold Z.cone;split
      · simp
      next ht =>
        by_cases hv : tent x r (l.inter t) = 0
        · simp [hv]
        rw [mul_one,mul_comm N]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (eval_b hb hi ⟨ht,hv⟩ j).2).2 (le_max_left _ _)
  · rw [contact,mul_div_cancel₀ _ hθ.ne']; exact hs j

private lemma dot_sum {q : ι → Line z → ℝ} {u : Vec ι}
    (hq : ∀ j, contact l x r (q j) (u j)) (v : Vec ι) :
    contact l x r (fun t => v ⬝ᵥ (fun j => q j t)) (v ⬝ᵥ u) := by
  have h₁ := G.sum_finset (fun j => (hq j).mul (v j)) Finset.univ
  rw [contact,dotProduct,Finset.mul_sum]
  rw [show (∑ j, l.θ x r * (v j * u j)) = ∑ j, v j * (l.θ x r * u j) from
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  apply h₁.cong;intro t
  by_cases hv : l.role = t.role
  · simp [Z.cone,hv]
  simp only [Z.cone,if_neg hv,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma est_limit [Nonempty ι] (hr : 0 < r) (hi : Lit w l x r)
    {N : ℝ} (hp : 0 < N) (hb : ∀ j, Bounds w.pulse.s (b j) N)
    {u : Vec ι} (hs : ∀ j, contact l x r (fun t => sample l t (b j)) (u j))
    {v : ι → Pay} (hv : ∀ j, Bounded w.pulse.s (v j)) {e : Vec ι}
    (he : ∀ t, supported l t x r → Tendsto (fun i => predVec v i (l.pair t i)) z.U (𝓝 e)) :
    Tendsto (frameSum l x r (fun i p => predVec v i p ⬝ᵥ predVec b i p)) z.U (𝓝 (l.θ x r * (e ⬝ᵥ u))) := by
  have ht (t : Line z) (ht : supported l t x r) :
      Tendsto (fun i => predVec v i (l.pair t i) ⬝ᵥ predVec b i (l.pair t i)) z.U
        (𝓝 (e ⬝ᵥ (fun j => sample l t (b j)))) :=
    ((continuous_fst.dotProduct continuous_snd).tendsto _).comp ((he t ht).prodMk_nhds
      (tendsto_pi_nhds.mpr fun j => (eval_b hb hi ht j).1))
  obtain ⟨s,h₁,h₂⟩ := frame hr hi (dot_bound hv fun j => ⟨N,hp,hb j⟩) ht
  rwa [← h₂.eq (dot_sum (q := fun j t => sample l t (b j)) hs e) (fun _ => rfl)]

private lemma same {f g : Pay} {u : ℝ}
    (he : Tendsto (frameSum l x r (f-g)) z.U (𝓝 0))
    (hg : Tendsto (frameSum l x r g) z.U (𝓝 u)) :
    Tendsto (frameSum l x r f) z.U (𝓝 u) := by
  have ht := he.add hg
  rw [zero_add] at ht
  apply ht.congr; intro i
  simp only [frameSum,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_div,sub_add_cancel]

lemma partner_eval (hh : EquippedLab h C) (ho : Shows Q w f) {t : Line z}
    (hne : l.role ≠ t.role) (hp : ∀ᶠ i in z.U, l.pair t i ∈ w.pulse.A i) (j : ι) :
    Tendsto (fun i => partner w.pulse ((h.pass hh w).h j) f i (l.pair t i)) z.U
      (𝓝 (if t.Active then h.val t j * Q.out t (l.inter t) else 0)) := by
  have hin : ∀ᶠ i in z.U, t.pair l i ∈ core (z.atI i) := hp.mono fun _ h => core_swap (Finset.mem_inter.mp h).2
  have hs := Line.probe hne.symm
  split_ifs with ha
  · have hac : ∀ᶠ i in z.U, t.pair l i ∈ w.pulse.A i :=
      ((hs.active.mpr ha).and hin).mono fun _ h => Finset.mem_inter.mpr h
    have heq : t.inter l = l.inter t := by unfold Line.inter; rw [← neg_div_neg_eq,neg_sub,neg_sub]
    refine ((tendsto_pi_nhds.mp (pass_val hh w hs hac) j).mul
      (ho.eval hs hac (heq ▸ Line.meet hne.symm : Tendsto _ _ (𝓝 (t.point (l.inter t)))))).congr' ?_
    filter_upwards [hac] with i hi
    simp only [partner,Pulse.z,flag,Line.pair,Prod.swap_prod_mk] at *
    rw [if_pos hi,one_mul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ultrafilter.eventually_not.mpr (hs.active.not.mpr ha)] with i hi
    simp [partner,Pulse.z,flag,Line.pair,Crop.pulse, keep,show (t.seq i,l.seq i) ∉ Y.A (parent i) from hi]

theorem account (hh : EquippedLab h C) (hg : Known h C g) (ho : Shows Q w f)
    (hD : Budgeted (h.pass hh w) (route z g) f b d D) {N : ℝ} (hN : 0 < N)
    (hb : ∀ j, Bounds w.pulse.s (b j) N) (hp : coreCost w D l) (hl : l.Active)
    (hr : 0 < r) (hi' : inside l x r) : ∃ u : Vec ι, ‖u‖ ≤ N ∧ Accounts h Q l x r u := by
  have : Nonempty ι := ⟨h.o⟩
  have hi := active_core w hl hi'
  have hθ : 0 < l.θ x r := by
    have ht := H.flat hh.equip z l hl
    rw [ht.2 _ _ hr]; exact mul_pos ht.1 (sq_pos_of_pos hr)
  obtain ⟨u,hu,hs⟩ := consume hr hi hθ hN hb
  refine ⟨u,hu,?_,?_⟩
  · have hlim : Tendsto (frameSum l x r (est (h.pass hh w) b)) z.U (𝓝 (l.θ x r * (h.val l ⬝ᵥ u))) :=
      est_limit hr hi hN hb hs (v := (h.pass hh w).h) (fun j => ((h.pass hh w).ok j).bound)
        (fun _ hv => pass_val hh w (Line.probe hv.1) (sample_limit hi hv))
    have hf := same (tiny_row hD.budget hp hD.fix hr hi) hlim
    obtain ⟨s,h₁,h₂⟩ := frame hr hi ho.ok.bound (q := fun t => Q.out l (l.inter t))
      fun t hv => ho.eval (Line.probe hv.1) (sample_limit hi hv) (Line.meet hv.1)
    rwa [contact,← tendsto_nhds_unique h₁ hf]
  intro j
  have hlim : Tendsto (frameSum l x r (estimate (route z g) b j)) z.U (𝓝 (l.θ x r * (gm g l j ⬝ᵥ u))) := by
    refine est_limit hr hi hN hb hs (v := route z g j) (fun k => restrict_bound w (hg j k).pred) ?_
    intro t hv
    refine tendsto_pi_nhds.mpr fun k => ((Line.probe hv.1).near (hg j k).pred (hg j k).steady).congr' ?_
    filter_upwards [sample_limit hi hv] with i hi'
    simp only [predVec,route,P.inner,flag,if_pos (Finset.mem_inter.mp hi').2,one_mul]
  have hf := same (quiet_row hD.budget hp (hD.pr j) hr hi)
    (same (tiny_row hD.budget hp (hD.coord j) hr hi) hlim)
  obtain ⟨s,h₁,h₂⟩ := frame hr hi (partner_bound _ ((h.pass hh w).ok j).bound ho.ok.bound)
    (q := fun t => if t.Active then h.val t j * Q.out t (l.inter t) else 0)
    fun t hv => partner_eval hh ho hv.1 (sample_limit hi hv) j
  have hv (i : ι) : See Y.s C (h.h i) := ⟨(h.ok i).bound,(hh.paid i).calm⟩
  have hm := dot_sum (l := l) (x := x) (r := r) (u := gm g l j)
    (q := fun k t => if t.Active then h.val t j * h.val t k else 0)
    (fun k => product_rate (hv j) (hv k) (hg j k) l x r hr) u
  rw [tendsto_nhds_unique h₁ hf,dotProduct_comm (gm g l j) u] at h₂
  have ht := h₂.add (hm.mul (-1))
  rw [neg_one_mul,add_neg_cancel] at ht
  refine ht.cong fun t => ?_
  by_cases ha : t.Active <;> by_cases hl' : l.role = t.role <;>
    simp [Z.cone,hl',ha,←sub_eq_add_neg]
  have hh' : u ⬝ᵥ (fun k => h.val t j * h.val t k) = h.val t j * (h.val t ⬝ᵥ u) := by
    rw [dotProduct,dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh']; ring

end Erdos104.N
