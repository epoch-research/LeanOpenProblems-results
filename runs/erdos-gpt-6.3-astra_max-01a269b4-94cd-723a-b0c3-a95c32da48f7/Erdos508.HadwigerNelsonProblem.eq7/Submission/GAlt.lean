import Submission.GArc

/-! # Alternation at a center with a single lock -/
namespace Erdos508.Geom.Cover
open Real Set Topology Filter
noncomputable section
variable (C : Cover)

private lemma altUnit (p : ℂ) (t : ℝ) : dist p (p + u t) = 1 := by
  rw [dist_comm]; simp [dist_eq_norm_sub,un]

private lemma altNext (p : ℂ) (t : ℝ) : dist (p + u t) (p + u (t+1)) = 1 := by
  have E (s : ℝ) : u s = Complex.exp (↑(s*(π/3)) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact (Complex.re_add_im (u s)).symm
  have add : u (t+1) = u t * u 1 := by
    rw [E,E,E,← Complex.exp_add]; congr 1; push_cast; ring
  have a : ‖u 1 - 1‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [u,Real.cos_pi_div_three,Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [dist_comm,dist_eq_norm_sub,add_sub_add_left_eq_sub,add,← mul_sub_one,norm_mul,un,one_mul]
  nlinarith [norm_nonneg (u 1 - 1)]

private lemma altLive {p : ℂ} {t : ℝ} (g : C.Good p t) {i : Hue} (hi : i ∈ C.P p t) :
    C.Live p t i := by
  unfold Good at g
  filter_upwards [g] with s hs using hs.symm ▸ hi

private def altG (p : ℂ) : Set ℝ :=
  {s | C.Good p s ∧ C.Good p (s-1) ∧ C.Good p (s+1)}

private lemma altDense (p : ℂ) : Dense (C.altG p) := by
  have o : IsOpen {s | C.Good p s} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ s in 𝓝 t, C.P p s = C.P p t at ht
    change ∀ᶠ s in 𝓝 t, C.Good p s
    filter_upwards [ht,eventually_eventually_nhds.mpr ht] with s hs h
    unfold Good
    rwa [hs]
  have d := C.good_dense p
  exact d.inter_of_isOpen_left
    ((d.preimage (Homeomorph.subRight (1:ℝ)).isOpenMap).inter_of_isOpen_left
      (d.preimage (Homeomorph.addRight (1:ℝ)).isOpenMap)
      (o.preimage (Homeomorph.subRight (1:ℝ)).continuous)) o

private lemma altBefore (p : ℂ) (e : Hue) :
    ∃ a : ℝ, C.Good p a ∧ e ∉ C.P p a ∧ C.Good p (a+1) := by
  obtain ⟨s,gs⟩ := (C.altDense p).nonempty
  by_cases h : e ∈ C.P p s
  · refine ⟨s-1,gs.2.1,?_,by simpa using gs.1⟩
    intro he
    exact C.step (C.altLive gs.2.1 he) (by simpa using h)
  exact ⟨s,gs.1,h,gs.2.2⟩

private lemma altLeft {G : Set ℝ} (d : Dense G) (t : ℝ) : ∃ᶠ s in 𝓝[<] t, s ∈ G := by
  rw [frequently_nhdsWithin_iff]
  intro h
  obtain ⟨s,st,hs⟩ := ((frequently_lt_nhds t).and_eventually
    (eventually_eventually_nhds.mpr h)).exists
  obtain ⟨r,gr,m⟩ := d.inter_nhds_nonempty (inter_mem (gt_mem_nhds st) hs)
  exact m.2 ⟨gr,m.1⟩

-- First generic occurrence of e after a generic interval without e.
private lemma altSwitch (p : ℂ) (e : Hue)
    (after : ∀ a, C.Good p a → e ∉ C.P p a → C.Good p (a+1) → e ∈ C.P p (a+1)) :
    ∃ t : ℝ, (∀ᶠ s in 𝓝[<] t, s ∈ C.altG p → e ∉ C.P p s) ∧
      ∃ᶠ s in 𝓝[>] t, s ∈ C.altG p ∧ e ∈ C.P p s := by
  obtain ⟨a,ga,ea,gb⟩ := C.altBefore p e
  have eb := C.altLive gb (after a ga ea gb)
  let S := {s | a < s ∧ s ∈ C.altG p ∧ e ∈ C.P p s}
  have ne : S.Nonempty := by
    obtain ⟨s,g,h,m⟩ := (C.altDense p).inter_nhds_nonempty
      (inter_mem (lt_mem_nhds (show a < a+1 by linarith)) eb)
    exact ⟨s,h,g,m⟩
  let t := sInf S
  have gl : IsGLB S t := isGLB_csInf ne ⟨a,fun _ h => h.1.le⟩
  have fr := gl.frequently_nhds_mem ne
  have at' : a < t := by
    apply (gl.2 (show a ∈ lowerBounds S from fun _ h => h.1.le)).lt_of_ne
    intro eq
    rw [← eq] at fr
    obtain ⟨s,hs,es⟩ := (fr.and_eventually ga).exists
    exact ea (es ▸ hs.2.2)
  have old : ∀ᶠ s in 𝓝[<] t, s ∈ C.altG p → e ∉ C.P p s := by
    filter_upwards [Ioo_mem_nhdsLT at'] with s hs gs m
    exact hs.2.not_ge (gl.1 (show s ∈ S from ⟨hs.1,gs,m⟩))
  have nt : t ∉ S := by
    intro h
    have f := C.altLive h.2.1.1 h.2.2
    obtain ⟨s,gs,b,m⟩ := ((altLeft (C.altDense p) t).and_eventually
      (old.and (f.filter_mono nhdsWithin_le_nhds))).exists
    exact b gs m
  refine ⟨t,old,?_⟩
  rw [frequently_nhdsWithin_iff]
  exact fr.mono fun s h => ⟨h.2,(gl.1 h).lt_of_ne (fun eq => nt (eq.symm ▸ h))⟩

private lemma altImpossible (p : ℂ) (e : Hue) (U : Set Hue) (nu : U.Nonempty)
    (coverU : (C.L p)ᶜ ⊆ {e} ∪ U)
    (size : ∀ y, C.Hard y → (C.L y).ncard ≤ ({e} ∪ U : Set Hue).ncard + 1)
    (choice : ∀ s, C.Good p s → e ∉ C.P p s → U ⊆ C.P p s) : False := by
  obtain ⟨i,hi⟩ := nu
  have adj (s : ℝ) (g : C.Good p s) (m : e ∉ C.P p s) (g' : C.Good p (s+1)) :
      e ∈ C.P p (s+1) := by
    by_contra b
    exact C.step (C.altLive g (choice s g m hi)) (choice _ g' b hi)
  obtain ⟨t,old,new⟩ := C.altSwitch p e adj
  have left (s : ℝ) (gs : s ∈ C.altG p) (m : e ∉ C.P p s) :
      C.Live p (s-1) e ∧ C.Live p (s+1) e := by
    refine ⟨C.altLive gs.2.1 ?_,C.altLive gs.2.2 (adj s gs.1 m gs.2.2)⟩
    by_contra b
    have hh := adj _ gs.2.1 b (by simpa using gs.1)
    exact m (by simpa using hh)
  have right (s : ℝ) (gs : s ∈ C.altG p) (m : e ∈ C.P p s) (j : Hue) (hj : j ∈ U) :
      C.Live p (s-1) j ∧ C.Live p (s+1) j := by
    refine ⟨C.altLive gs.2.1 (choice _ gs.2.1 ?_ hj),
      C.altLive gs.2.2 (choice _ gs.2.2 (C.step (C.altLive gs.1 m)) hj)⟩
    intro b
    exact C.step (C.altLive gs.2.1 b) (by simpa using m)
  have up (r : ℝ) : ∀ᶠ s in 𝓝 r, C.P p s ⊆ C.P p r :=
    ((continuous_const.add uc : Continuous (fun s => p + u s)).tendsto r).eventually
      (C.upper (p + u r))
  have tr : Tendsto (fun r : ℝ => r+1) (𝓝 t) (𝓝 (t+1)) := (continuous_id.add continuous_const).tendsto t
  have both := (up t).and (tr.eventually (up (t+1)))
  obtain ⟨l,gl,ol,sl,sl'⟩ := ((altLeft (C.altDense p) t).and_eventually
    (old.and (both.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨r,⟨gr,er⟩,sr,sr'⟩ := (new.and_eventually (both.filter_mono nhdsWithin_le_nhds)).exists
  have sub : {e} ∪ U ⊆ C.P p t := union_subset (singleton_subset_iff.mpr (sr er))
    ((choice l gl.1 (ol gl)).trans sl)
  have plus : {e} ∪ U ⊆ C.P p (t+1) := union_subset
    (singleton_subset_iff.mpr (sl' (adj _ gl.1 (ol gl) gl.2.2)))
    ((choice _ gr.2.2 (C.step (C.altLive gr.1 er))).trans sr')
  have hard : C.Hard (p + u t) := by
    intro j _
    by_cases h : j ∈ C.L p
    · exact ⟨p,h,(dist_comm _ _).trans (altUnit p t)⟩
    exact ⟨_,plus (coverU h),altNext p t⟩
  apply C.transfer p t {e} U (C.altG p) (C.altDense p)
  · have sz : (C.P p t).ncard ≤ ({e} ∪ U : Set Hue).ncard + 1 := size _ hard
    have := ncard_sdiff_add_ncard_of_subset sub
    omega
  · intro j hj
    by_contra b
    exact hj.2 (coverU b)
  · filter_upwards [old] with s hs gs j hj
    obtain rfl : j = e := hj
    exact left s gs (hs gs)
  · exact new.mono fun s h => right s h.1 h.2

private lemma altCompl (p : ℂ) : (C.L p).ncard + (C.L p)ᶜ.ncard = 5 := by
  rw [ncard_add_ncard_compl]; simp [Hue]

theorem noJ (C : Cover) (h : C.Thin) (x : ℂ) (n : (C.L x).ncard = 3)
    (g : ∀ i ∈ C.L x, ∀ j ∈ C.L x, C.Strong {i,j} x) : False := by
  obtain ⟨e,f,ne,eq⟩ := ncard_eq_two.mp (show (C.L x)ᶜ.ncard = 2 by
    have := C.altCompl x; omega)
  have E : ({e} ∪ {f} : Set Hue) = {e,f} := by rw [singleton_union]
  apply C.altImpossible x e {f} (singleton_nonempty _) (by rw [E,eq])
  · intro y _
    rw [E,ncard_pair ne]
    exact h y
  intro t gt m
  apply singleton_subset_iff.mpr
  by_contra b
  have s : C.P x t ⊆ C.L x := by
    intro i hi
    by_contra a
    have : i ∈ ({e,f} : Set Hue) := eq ▸ (show i ∈ (C.L x)ᶜ from a)
    rcases this with rfl|rfl
    · exact m hi
    · exact b hi
  have all : C.L x ⊆ C.P x t := by
    intro i hi
    by_contra a
    have card := ncard_sdiff_singleton_of_mem hi
    obtain ⟨j,k,_,q⟩ := ncard_eq_two.mp (show (C.L x \ {i}).ncard = 2 by omega)
    have sub : {j,k} ⊆ C.L x := q ▸ (sdiff_subset : C.L x \ {i} ⊆ C.L x)
    apply g j (sub (by simp)) k (sub (by simp)) _ (altUnit x t)
    rw [← q]
    exact fun l hl => ⟨s hl,fun e' => a ((show l = i from e') ▸ hl)⟩
  obtain ⟨i,hi⟩ := C.cover x
  exact C.wide hi (fun j hj _ => C.altLive gt (all hj)) _ (altUnit x t) (all hi)

private lemma altPair {p : ℂ} (hp : C.Hard p) (n : (C.L p).ncard = 4)
    {t : ℝ} (gt : C.Good p t) (s : C.P p t ⊆ C.L p) :
    ∃ a ∈ C.L p, ∃ b ∈ C.L p, a ≠ b ∧ C.P p t = {a,b} ∧ ¬C.Strong {a,b} p := by
  have lo : ¬ (C.P p t).ncard ≤ 1 := by
    intro le
    obtain ⟨i,sub⟩ := (ncard_le_one_iff_subset_singleton (Set.toFinite _)).mp le
    obtain ⟨j,hj⟩ := C.cover (p + u t)
    obtain rfl : j = i := sub hj
    exact C.singleton j (s hj) _ (altUnit p t) sub
  have hi : ¬ (C.L p \ C.P p t).ncard ≤ 1 := by
    intro le
    obtain ⟨i,sub⟩ := (ncard_le_one_iff_subset_singleton (Set.toFinite _)).mp le
    obtain ⟨k,hk,hsub⟩ : ∃ k ∈ C.L p, C.L p \ C.P p t ⊆ {k} := by
      by_cases h : i ∈ C.L p
      · exact ⟨i,h,sub⟩
      obtain ⟨k,hk⟩ := C.cover p
      exact ⟨k,hk,fun j hj => False.elim (h ((show j = i from sub hj) ▸ hj.1))⟩
    obtain ⟨y,hy,d⟩ := hp k hk
    refine C.wide (t := t) hk ?_ y d hy
    intro j hj ne
    apply C.altLive gt
    by_contra b
    exact ne (hsub ⟨hj,b⟩)
  have := ncard_sdiff_add_ncard_of_subset s
  obtain ⟨a,b,ne,q⟩ := ncard_eq_two.mp (show (C.P p t).ncard = 2 by omega)
  refine ⟨a,s (by rw [q]; simp),b,s (by rw [q]; simp),ne,q,?_⟩
  exact fun strong => strong _ (altUnit p t) q.subset

theorem twoLocks (C : Cover) (h4 : ∀ p, C.Hard p → (C.L p).ncard ≤ 4) (p : ℂ)
    (hp : C.Hard p) (n : (C.L p).ncard = 4) :
    ∃ a ∈ C.L p, ∃ b ∈ C.L p, ∃ c ∈ C.L p, ∃ d ∈ C.L p,
      ¬C.Strong {a,b} p ∧ ¬C.Strong {c,d} p ∧ ({a,b}:Set Hue) ≠ {c,d} := by
  obtain ⟨e,eq⟩ := ncard_eq_one.mp (show (C.L p)ᶜ.ncard = 1 by
    have := C.altCompl p; omega)
  have sub (t : ℝ) (m : e ∉ C.P p t) : C.P p t ⊆ C.L p := by
    intro i hi
    by_contra b
    have E : i ∈ ({e} : Set Hue) := eq ▸ (show i ∈ (C.L p)ᶜ from b)
    exact m ((show i = e from E) ▸ hi)
  obtain ⟨t,gt,m,_⟩ := C.altBefore p e
  obtain ⟨a,ha,b,hb,ne,q,f⟩ := C.altPair hp n gt (sub t m)
  by_contra bad
  apply C.altImpossible p e {a,b} (by exact ⟨a,by simp⟩) (by rw [eq]; exact subset_union_left)
  · intro y hy
    have me : e ∉ ({a,b} : Set Hue) := by rwa [← q]
    rw [singleton_union,ncard_insert_of_notMem me,ncard_pair ne]
    exact h4 y hy
  intro s gs ms
  obtain ⟨c,hc,d,hd,_,r,f'⟩ := C.altPair hp n gs (sub s ms)
  have E : ({a,b} : Set Hue) = {c,d} := by
    by_contra v
    exact bad ⟨a,ha,b,hb,c,hc,d,hd,f,f',v⟩
  rw [E,r]

end
end Erdos508.Geom.Cover
