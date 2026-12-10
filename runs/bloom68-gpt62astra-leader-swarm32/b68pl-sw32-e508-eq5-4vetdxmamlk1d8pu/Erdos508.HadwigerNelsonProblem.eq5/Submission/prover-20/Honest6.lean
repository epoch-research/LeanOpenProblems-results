import Mathlib

/-! Even path neighborhoods and the exclusion of a visible two-colour interface at a unit edge. -/

noncomputable section
open Set Metric Filter Topology Complex

namespace HN

/-- A point on both unit circles with prescribed chord direction and length `t`. -/
def chordMid (t : ℝ) : ℂ := ((t / 2 : ℝ) : ℂ) - (Real.sqrt (1 - (t/2)^2) : ℂ) * Complex.I

private lemma chordMid_algebra {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 2) :
    ‖chordMid t‖ = 1 ∧ ‖chordMid t - (t : ℂ)‖ = 1 := by
  have h0 : 0 ≤ 1-(t/2)^2 := by nlinarith [mul_nonneg (show 0 ≤ 1+t/2 by linarith) (show 0 ≤ 1-t/2 by linarith)]
  have hs := Real.sq_sqrt h0
  have h₁ : (chordMid t).re = t/2 := by simp [chordMid]
  have h₂ : (chordMid t).im = -Real.sqrt (1-(t/2)^2) := by simp [chordMid]
  constructor
  · have h := Complex.sq_norm (chordMid t)
    rw [normSq_apply,h₁,h₂] at h
    have : ‖chordMid t‖ ^ 2 = 1^2 := by nlinarith
    rcases _root_.sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
    · exact h
    · linarith [norm_nonneg (chordMid t)]
  · have h := Complex.sq_norm (chordMid t - (t : ℂ))
    simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero,h₁,h₂] at h
    have : ‖chordMid t - (t : ℂ)‖ ^ 2 = 1^2 := by nlinarith
    rcases _root_.sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
    · exact h
    · linarith [norm_nonneg (chordMid t - (t : ℂ))]

private lemma chordMid_cont : Continuous chordMid := by unfold chordMid; fun_prop

/-- For `p` and `p+t*v` (`‖v‖=1`), both joints are unit distance from the constructed point. -/
lemma chordMid_dist {p v : ℂ} (hv : ‖v‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 2) :
    dist p (p + v * chordMid t) = 1 ∧ dist (p + v*(t:ℂ)) (p + v*chordMid t) = 1 := by
  obtain ⟨h,h'⟩ := chordMid_algebra ht0 ht
  constructor
  · simpa [dist_eq_norm, hv, ← neg_mul, norm_mul] using h
  · rw [dist_comm,dist_eq_norm, add_sub_add_left_eq_sub, ←mul_sub,norm_mul,hv,one_mul,h']

/-- Any sufficiently short move from `p` is a four-step unit walk via a fixed point `r`
  near `p`; the other two vertices stay near one prescribed unit neighbour of `p`. -/
lemma locally_twoHop_overlap {p y : ℂ} (hpy : dist y p = 1) {B D : Set ℂ}
    (hB : B ∈ 𝓝 p) (hD : D ∈ 𝓝 y) :
    ∃ r ∈ B, ∀ᶠ q in 𝓝 p, ∃ z ∈ D, dist q z = 1 ∧ dist r z = 1 := by
  let v := Complex.I * (y-p)
  have hv : ‖v‖ = 1 := by simp only [v,norm_mul,Complex.norm_I,one_mul,←dist_eq_norm,hpy]
  have hO : chordMid 0 = -Complex.I := by simp [chordMid]
  let R := fun t : ℝ => p + v*(t:ℂ)
  let Z := fun t : ℝ => p + v*chordMid t
  have rB : ∀ᶠ t in 𝓝 (0:ℝ), R t ∈ B := by
    apply (show ContinuousAt R 0 by dsimp [R]; fun_prop).eventually_mem
    simpa [R] using hB
  have zD : ∀ᶠ t in 𝓝 (0:ℝ), Z t ∈ interior D := by
    apply (show ContinuousAt Z 0 by dsimp [Z]; exact continuousAt_const.add (continuousAt_const.mul chordMid_cont.continuousAt)).eventually_mem
    have hZ : Z 0 = y := by simp [Z,hO,v,mul_assoc]; ring_nf; simp
    simpa [hZ] using (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hD))
  obtain ⟨t,ht,hr,hz,ht'⟩ := (frequently_gt_nhds (0:ℝ)).and_eventually
    (rB.and (zD.and (gt_mem_nhds (show (0:ℝ)<2 by norm_num)))) |>.exists
  have hR : R t - p = v*(t:ℂ) := by simp [R]
  have hd : ‖R t-p‖ = t := by simp [hR,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hp : R t ≠ p := by intro he; simp [he] at hd; linarith
  let V := fun q : ℂ => (R t-q) / (‖R t-q‖:ℂ)
  have hVp : V p = v := by simp [V,hR,hv,Real.norm_eq_abs,abs_of_pos ht,ht.ne']
  let L := fun q : ℂ => q + V q * chordMid ‖R t-q‖
  have hL : ContinuousAt L p := by
    have hn : (‖R t-p‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
    have hV : ContinuousAt V p := by dsimp [V]; fun_prop (disch := assumption)
    dsimp only [L]; exact continuousAt_id.add (hV.mul (chordMid_cont.continuousAt.comp ((continuousAt_const.sub continuousAt_id).norm)))
  have hLp : L p = Z t := by simp [L,hVp,hd,Z]
  have hLD : ∀ᶠ q in 𝓝 p, L q ∈ D := by
    exact hL.eventually_mem (mem_interior_iff_mem_nhds.mp (hLp ▸ hz))
  have hdistcont : ContinuousAt (fun q : ℂ ↦ ‖R t-q‖) p := by fun_prop
  have hsmall : ∀ᶠ q in 𝓝 p, ‖R t-q‖ < 2 := hdistcont (gt_mem_nhds (show ‖R t-p‖ < 2 by rwa [hd]))
  have hpos : ∀ᶠ q in 𝓝 p, 0 < ‖R t-q‖ := hdistcont (lt_mem_nhds (show 0 < ‖R t-p‖ by rwa [hd]))
  refine ⟨R t,hr,?_⟩
  filter_upwards [hLD,hpos,hsmall] with q hq hpq hqt
  have hn : (‖R t-q‖:ℂ) ≠ 0 := by exact_mod_cast hpq.ne'
  have vq : ‖V q‖ = 1 := by simp [V,Complex.norm_real,hpq.ne']
  have he : q + V q * (‖R t-q‖ : ℂ) = R t := by simp [V,hn]
  exact ⟨L q,hq,(chordMid_dist (p:=q) vq hpq.le hqt).1,he ▸ (chordMid_dist (p:=q) vq hpq.le hqt).2⟩


private lemma eventually_palette_subset {ι : Type*} [Finite ι] (F : ι → Set ℂ)
    (hF : ∀ i, IsClosed (F i)) (p : ℂ) (S : Set ι)
    (hp : {i | p ∈ F i} ⊆ S) : ∀ᶠ q in 𝓝 p, {i | q ∈ F i} ⊆ S := by
  have h : ∀ i, ∀ᶠ q in 𝓝 p, (q ∈ F i) → i ∈ S := by
    intro i
    by_cases hi : i ∈ S
    · exact Filter.Eventually.of_forall (fun _ _ => hi)
    · have hn : p ∉ F i := fun h => hi (hp h)
      filter_upwards [(hF i).isOpen_compl.mem_nhds hn] with q hq
      exact fun h => (hq h).elim
  exact Filter.eventually_all.mpr h

lemma binary_locally_constant {ι : Type*} (c : ℂ → ι)
    (hc : ∀ p q : ℂ, dist p q = 1 → c p ≠ c q) {a b : ι}
    {p y : ℂ} (hpy : dist y p = 1)
    (hB : ∀ᶠ q in 𝓝 p, c q ∈ ({a,b} : Set ι))
    (hD : ∀ᶠ q in 𝓝 y, c q ∈ ({a,b} : Set ι)) :
    ∃ k, ∀ᶠ q in 𝓝 p, c q = k := by
  let B := {q | c q ∈ ({a,b} : Set ι)}
  obtain ⟨r,hr,h⟩ := locally_twoHop_overlap (B:=B) (D:=B) hpy hB hD
  refine ⟨c r,?_⟩
  filter_upwards [h,hB] with q hz hq
  rcases hz with ⟨z,hz,hqz,hrz⟩
  have hq' := hc q z hqz
  have hr' := hc r z hrz
  change c r ∈ ({a,b} : Set ι) at hr
  change c z ∈ ({a,b} : Set ι) at hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr hz hq
  grind

/-- If a two-hued honest interface `i,j` accumulates at `x`, the palette anywhere
  on its unit circle is not contained in `i,j`.  `c` need only respect the closures
  and agree with the open core colors; no measurability is used. -/
theorem exclusion_of_honest_contact {ι : Type*} [Finite ι] (U : ι → Set ℂ)
    (c : ℂ → ι) (hc : ∀ z w : ℂ, dist z w = 1 → c z ≠ c w)
    (hcU : ∀ i z, z ∈ U i → c z = i)
    (hcF : ∀ z, z ∈ closure (U (c z))) {i j : ι} (hij : i ≠ j) {x y : ℂ}
    (hxy : dist y x = 1)
    (hat : x ∈ closure {z : ℂ | {k | z ∈ closure (U k)} = ({i,j} : Set ι)}) :
    ¬ ({k | y ∈ closure (U k)} ⊆ ({i,j} : Set ι)) := by
  intro hy
  let F := fun k => closure (U k)
  let B := {z | {k | z ∈ F k} ⊆ ({i,j} : Set ι)}
  have hB : B ∈ 𝓝 y := eventually_palette_subset F (fun _ => isClosed_closure) y _ hy
  have hcY : ∀ᶠ p in 𝓝 x, ∀ᶠ z in 𝓝 (p + (y-x)), c z ∈ ({i,j} : Set ι) := by
    have hcont : ContinuousAt (fun p : ℂ => p + (y-x)) x := by fun_prop
    have hY : interior B ∈ 𝓝 (x+(y-x)) := by simpa using interior_mem_nhds.mpr hB
    filter_upwards [hcont hY] with p hp
    filter_upwards [mem_interior_iff_mem_nhds.mp hp] with z hz
    exact hz (hcF z)
  obtain ⟨p,hP,hpc⟩ := mem_closure_iff_nhds.mp hat _ hcY
  have hpc' : {k | p ∈ F k} = ({i,j} : Set ι) := hpc
  have hct : ∀ᶠ z in 𝓝 p, c z ∈ ({i,j} : Set ι) := by
    filter_upwards [eventually_palette_subset F (fun _ => isClosed_closure) p _ hpc'.subset] with z hz
    exact hz (hcF z)
  obtain ⟨k,hk⟩ := binary_locally_constant c hc (p:=p) (show dist (p+(y-x)) p = 1 by simp [dist_eq_norm] at hxy ⊢; exact hxy) hct hP
  have hi : p ∈ closure (U i) := by change i ∈ {k | p ∈ F k}; simp [hpc']
  have hj : p ∈ closure (U j) := by change j ∈ {k | p ∈ F k}; simp [hpc']
  obtain ⟨zi,hzi,hzui⟩ := mem_closure_iff_nhds.mp hi _ hk
  obtain ⟨zj,hzj,hzuj⟩ := mem_closure_iff_nhds.mp hj _ hk
  exact hij ((hcU _ _ hzui).symm.trans (hzi.trans (hzj.symm.trans (hcU _ _ hzuj))))

/-- Dense-core API variant, with the distance constraint expressed via complex norm. -/
theorem honest_exclusion (U : Fin 5 → Set ℂ) (c : ℂ → Fin 5)
    (hc : ∀ z w : ℂ, ‖z-w‖ = 1 → c z ≠ c w)
    (hcU : ∀ i z, z ∈ U i → c z = i)
    (hcl : ∀ z, z ∈ closure (U (c z))) {i j : Fin 5} (hij : i ≠ j) {x y : ℂ}
    (hxy : ‖y-x‖ = 1)
    (hat : x ∈ closure {z : ℂ | {k | z ∈ closure (U k)} = ({i,j} : Set (Fin 5))}) :
    ¬ ({k | y ∈ closure (U k)} ⊆ ({i,j} : Set (Fin 5))) :=
  exclusion_of_honest_contact U c (fun z w h ↦ hc z w (by simpa only [Complex.dist_eq] using h))
    hcU hcl hij (by simpa only [Complex.dist_eq] using hxy) hat

end HN
