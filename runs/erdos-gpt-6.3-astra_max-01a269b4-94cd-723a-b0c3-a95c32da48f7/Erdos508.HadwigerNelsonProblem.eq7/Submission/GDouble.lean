import Submission.GWord
import Submission.GSign
import Submission.GArc

/-! # Exclusion of two complementary locks -/
namespace Erdos508.Geom.Cover
open Real Set Topology Filter
noncomputable section
attribute [local fun_prop] uc

private lemma GDunit (p : ℂ) (t : ℝ) : dist p (p + u t) = 1 := by
  rw [dist_comm]; simp [dist_eq_norm_sub,un]

private lemma GDnext (p : ℂ) (t : ℝ) : dist (p + u t) (p + u (t+1)) = 1 := by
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

private lemma GDtrans (t : ℝ) (w : ℂ) : ∃ᶠ r in 𝓝 t, u r ≠ w ∧ u r ≠ -w := by
  by_cases h : u t ≠ w ∧ u t ≠ -w
  · exact fun he => he.self_of_nhds h
  have a : ∀ᶠ r in 𝓝[>] t, t < r := self_mem_nhdsWithin
  refine Frequently.filter_mono (f := 𝓝[>] t) ?_ nhdsWithin_le_nhds
  apply Eventually.frequently
  filter_upwards [a,(eventually_lt_nhds (show t < t+3 by linarith)).filter_mono nhdsWithin_le_nhds] with r l b
  have g := Real.sin_pos_of_pos_of_lt_pi (show 0 < (r-t)*(π/3) by
    exact mul_pos (sub_pos.mpr l) (by positivity)) (by nlinarith [Real.pi_pos])
  rw [sub_mul, Real.sin_sub] at g
  change 0 < (u r).im * (u t).re - (u r).re * (u t).im at g
  by_contra! f
  push Not at h
  rcases eq_or_ne (u t) w with h'|h' <;> rcases eq_or_ne (u r) w with f'|f'
  · rw [h',f'] at g; nlinarith
  · rw [h',f f'] at g; simp at g; nlinarith
  · rw [h h',f'] at g; simp at g; nlinarith
  · rw [h h',f f'] at g; simp at g; nlinarith

variable (C : Cover)

private lemma GDupper (p : ℂ) (t : ℝ) : ∀ᶠ r in 𝓝 t, C.P p r ⊆ C.P p t :=
  (show ContinuousAt (fun r => p + u r) t by fun_prop).eventually (C.upper _)

private lemma GDangle {y z : ℂ} (d : dist y z = 1) : ∃ t, y + u t = z := by
  rw [dist_comm,dist_eq_norm_sub] at d
  obtain ⟨t,h⟩ := uall _ d
  exact ⟨t,by rw [h,add_sub_cancel]⟩

private lemma GDstrong {p : ℂ} {t : ℝ} {A : Set Hue} (l : ∀ i ∈ A, C.Live p t i) :
    C.Strong A (p + u t) := by
  intro z d s
  obtain ⟨r,rfl⟩ := GDangle d
  obtain ⟨q,⟨m,n⟩,sub⟩ := ((GDtrans r (u t)).and_eventually (C.GDupper (p + u t) r)).exists
  obtain ⟨i,hi⟩ := C.cover (p + u t + u q)
  rcases C.sweep (l i (s (sub hi))) ((dist_comm _ _).trans (GDunit _ q)) hi with e|e
  · exact n (by linear_combination e)
  · exact m (by linear_combination e)

private lemma GDfull {p y : ℂ} {e : Hue} {A B : Set Hue}
    (all : ∀ i : Hue, i ∈ A ∨ i ∈ B ∨ i = e) (d : dist p y = 1)
    (k : C.Strong B y) {t : ℝ} (l : ∀ i ∈ A, C.Live p t i) : C.Live y t e := by
  have near : ∀ᶠ s in 𝓝 t, ∀ i ∈ A, C.Live p s i := by
    refine eventually_all.mpr fun i => ?_
    by_cases a : i ∈ A
    · exact (eventually_eventually_nhds.mpr (l i a)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (a h)
  filter_upwards [eventually_eventually_nhds.mpr near] with s hs
  obtain ⟨q,⟨m',n'⟩,sub',hq⟩ := ((GDtrans s (y-p)).and_eventually ((C.GDupper y s).and hs)).exists
  by_contra ne
  apply k (y + u q) (GDunit _ q)
  intro i hi
  rcases all i with a|b|rfl
  · have D : dist (y + u q) (p + u q) = 1 := by rw [dist_add_right, dist_comm]; exact d
    rcases C.sweep (hq i a) D hi with H|H
    · exact False.elim (n' (by linear_combination H))
    · exact False.elim (m' (by linear_combination -H))
  · exact b
  · exact False.elim (ne (sub' hi))

private lemma GDpair {p : ℂ} {i j : Hue} (hi : i ∈ C.L p) (hj : j ∈ C.L p)
    {t : ℝ} (s : C.P p t ⊆ {i,j}) : C.P p t = {i,j} := by
  apply Subset.antisymm s
  have a := C.singleton i hi _ (GDunit p t)
  have b := C.singleton j hj _ (GDunit p t)
  change ¬ C.P p t ⊆ {i} at a
  change ¬ C.P p t ⊆ {j} at b
  grind

private lemma GDtriple {y : ℂ} {a b e : Hue} (H : C.Hard y) (h : C.L y = {a,b,e}) :
    C.Strong {a,b,e} y := by
  intro z dz m
  obtain ⟨t,rfl⟩ := GDangle dz
  obtain ⟨r,gr,sr⟩ := ((mem_closure_iff_frequently.mp (C.good_dense y t)).and_eventually
    (C.GDupper y t)).exists
  have s : C.P y r ⊆ {a,b,e} := sr.trans m
  have g : ∀ᶠ q in 𝓝 r, C.P y q = C.P y r := gr
  have block (i : Hue) (hi : i ∈ C.L y) (rest : ∀ j ∈ C.L y, j ≠ i → j ∈ C.P y r) : False := by
    obtain ⟨w,hw,dw⟩ := H i hi
    exact C.wide hi (t:=r) (fun j hj n => g.mono fun q hq => hq.symm ▸ rest j hj n) w dw hw
  by_cases ha : a ∈ C.P y r
  · by_cases hb : b ∈ C.P y r
    · apply block e (by simp [h]); rw [h]; grind
    · have eq := C.GDpair (p:=y) (t:=r) (i:=a) (j:=e) (by simp [h]) (by simp [h]) (by grind)
      apply block b (by simp [h]); rw [h,eq]; grind
  · have eq := C.GDpair (p:=y) (t:=r) (i:=b) (j:=e) (by simp [h]) (by simp [h]) (by grind)
    apply block a (by simp [h]); rw [h,eq]; grind

private lemma GDswap (h4 : ∀ p, C.Hard p → (C.L p).ncard ≤ 4)
    {p y z : ℂ} (dy : dist p y = 1) (dz : dist p z = 1) (d : dist y z = 1)
    {a b e : Hue} {c d₁ : Hue} (B : Set Hue) (Beq : B = {c,d₁}) (Bp : B ⊆ C.L p)
    (all : ∀ i : Hue, i ∈ ({a,b} : Set Hue) ∨ i ∈ B ∨ i = e)
    (Y : ({a,b} : Set Hue) ⊆ C.L y) (ye : e ∈ C.L y)
    (Z : ({a,b} : Set Hue) ⊆ C.L z) (ze : e ∈ C.L z) : ∃ i ∈ B, i ∈ C.L y := by
  have hy : C.Hard y := by
    intro i _
    rcases all i with h|h|rfl
    · exact ⟨z,Z h,d⟩
    · exact ⟨p,Bp h,(dist_comm _ _).trans dy⟩
    · exact ⟨z,ze,d⟩
  have hz : C.Hard z := by
    intro i _
    rcases all i with h|h|rfl
    · exact ⟨y,Y h,(dist_comm _ _).trans d⟩
    · exact ⟨p,Bp h,(dist_comm _ _).trans dz⟩
    · exact ⟨y,ye,(dist_comm _ _).trans d⟩
  by_contra! no
  have k := C.GDtriple (a:=a) (b:=b) (e:=e) hy (by ext i; specialize all i; grind)
  have small : (C.L z ∩ B).Subsingleton := by
    intro i hi j hj
    by_contra ne
    have both : B ⊆ C.L z := by rw [Beq] at hi hj ⊢; grind
    have eq : C.L z = univ := by ext x; specialize all x; grind
    have q := h4 z hz
    simp [eq,Hue] at q
  obtain ⟨r,rfl⟩ := GDangle d
  have near : ∀ᶠ s in 𝓝 r, (C.P y r ∩ B ∩ C.P y s).Nonempty := by
    filter_upwards [C.GDupper y r] with s hs
    have ns : ¬ C.P y s ⊆ {a,b,e} := k _ (GDunit y s)
    obtain ⟨i,h1,h2⟩ := not_subset.mp ns
    exact ⟨i,⟨hs h1,by specialize all i; grind⟩,h1⟩
  obtain ⟨i,⟨hi,ib⟩,_⟩ := near.self_of_nhds
  have l : C.Live y r i := by
    filter_upwards [near] with s hs
    obtain ⟨j,hj,hjs⟩ := hs
    exact (small hj ⟨hi,ib⟩) ▸ hjs
  rcases C.sweep l dz (Bp ib) with h|h
  · simp [h] at dy
  · rw [h,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,Complex.norm_two,un] at dy
    norm_num at dy

private lemma GDgeneric (p : ℂ) : ∃ G : Set ℝ, Dense G ∧ (∀ t, t ∈ G ↔ t+1 ∈ G) ∧
    ∀ t ∈ G, C.Good p t := by
  have op : IsOpen {t | C.Good p t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    change ∀ᶠ s in 𝓝 t, C.P p s = C.P p t at ht
    filter_upwards [ht,eventually_eventually_nhds.mpr ht] with s he hs
    exact hs.mono fun _ h => h.trans he.symm
  let T (n : ℤ) := {t : ℝ | C.Good p (t + n)}
  refine ⟨⋂ n, T n, dense_iInter_of_isOpen (fun n => op.preimage
    (continuous_id.add continuous_const)) ?_, ?_, ?_⟩
  · intro n t
    apply mem_closure_iff_frequently.mpr
    intro h
    have q := (show ContinuousAt (fun r : ℝ => r - n) (t + n) by fun_prop).eventually
      (show ∀ᶠ r in 𝓝 (t + n - n), r ∉ T n by simpa using h)
    obtain ⟨r,hr,m⟩ := ((mem_closure_iff_frequently.mp (C.good_dense p (t+n))).and_eventually q).exists
    exact m (show C.Good p (r-n+n) by simpa using hr)
  · intro t
    simp only [mem_iInter,T,mem_ofPred_eq]
    constructor
    · intro h n; convert h (n+1) using 1; push_cast; ring
    · intro h n; convert h (n-1) using 1; push_cast; ring
  · intro t ht
    simpa [T] using mem_iInter.mp ht 0

private lemma GDminus {p : ℂ} {x : ℝ} {i : Hue} (h : C.Live p x i) : i ∉ C.P p (x-1) := by
  intro m
  have d : dist (p + u (x-1)) (p + u x) = 1 := by simpa using GDnext p (x-1)
  have n := GDunit p (x-1)
  rcases C.sweep h d m with H|H
  · simp [H] at n
  · rw [dist_comm,H,dist_eq_norm_sub,add_sub_cancel_left,norm_mul,Complex.norm_two,un] at n
    norm_num at n

set_option maxHeartbeats 1000000 in
theorem noDouble (C : Cover) (h4 : ∀ p, C.Hard p → (C.L p).ncard ≤ 4)
    (p : ℂ) (a b c d : Hue) (h : C.L p = {a,b,c,d})
    (n : ({a,b,c,d} : Set Hue).ncard = 4) (hard : C.Hard p)
    (u0 : ¬C.Strong {a,b} p) (v0 : ¬C.Strong {c,d} p)
    (cross : ∀ i ∈ ({a,b} : Set Hue), ∀ j ∈ ({c,d} : Set Hue), C.Strong {i,j} p) : False := by
  have size : (C.L p)ᶜ.ncard = 1 := by rw [ncard_compl,h,n,show Nat.card Hue = 5 by simp [Hue]]
  obtain ⟨e,he⟩ := ncard_eq_one.mp size
  have all (i : Hue) : i ∈ ({a,b} : Set Hue) ∨ i ∈ ({c,d} : Set Hue) ∨ i = e := by
    by_cases hi : i ∈ C.L p
    · rw [h] at hi; grind
    · exact Or.inr (Or.inr (show i ∈ ({e} : Set Hue) from he ▸ (show i ∈ (C.L p)ᶜ from hi)))
  have rev (i : Hue) : i ∈ ({c,d} : Set Hue) ∨ i ∈ ({a,b} : Set Hue) ∨ i = e := by
    specialize all i; tauto
  let D : Fin 3 → Set Hue := ![{e},{a,b},{c,d}]
  have choice (t : ℝ) : ∃ i, D i ⊆ C.P p t := by
    by_cases ee : e ∈ C.P p t
    · exact ⟨0,singleton_subset_iff.mpr ee⟩
    have sub : C.P p t ⊆ {a,b,c,d} := by intro i hi; specialize all i; grind
    by_cases U : a ∈ C.P p t ∧ b ∈ C.P p t
    · exact ⟨1,show ({a,b} : Set Hue) ⊆ C.P p t by grind⟩
    by_cases V : c ∈ C.P p t ∧ d ∈ C.P p t
    · exact ⟨2,show ({c,d} : Set Hue) ⊆ C.P p t by grind⟩
    have ban (i) (hi : i ∈ ({a,b} : Set Hue)) (j) (hj : j ∈ ({c,d} : Set Hue)) :
        ¬ C.P p t ⊆ {i,j} := cross i hi j hj _ (GDunit p t)
    have ac := ban a (by simp) c (by simp)
    have ad := ban a (by simp) d (by simp)
    have bc := ban b (by simp) c (by simp)
    have bd := ban b (by simp) d (by simp)
    exfalso
    rcases not_subset.mp ac with ⟨i,hi,ni⟩
    rcases not_subset.mp ad with ⟨j,hj,nj⟩
    rcases not_subset.mp bc with ⟨k,hk,nk⟩
    rcases not_subset.mp bd with ⟨l,hl,nl⟩
    grind
  choose f hf using choice
  obtain ⟨G,g,shift,good⟩ := C.GDgeneric p
  have live (t) (gt : t ∈ G) (i : Fin 3) (ht : f t = i) : ∀ j ∈ D i, C.Live p t j := by
    subst i
    intro j hj
    exact (show ∀ᶠ s in 𝓝 t, C.P p s = C.P p t from good _ gt).mono fun s hs => hs.symm ▸ (hf t) hj
  have ne (i) : (D i).Nonempty := by fin_cases i <;> simp [D]
  have cases (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (ij : i ≠ j) :
      i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 := by omega
  refine wordImpossible (G:=G) (f:=f) (P:=fun t i => C.Meets p t (D i))
    ⟨g,shift,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [C.GDupper p x] with t ht m
    obtain ⟨j,hj,hjt⟩ := m
    exact hx ⟨j,hj,ht hjt⟩
  · intro t _
    obtain ⟨i,hi⟩ := ne (f t)
    exact ⟨i,hi,(hf t) hi⟩
  · intro t gt eq
    obtain ⟨i,hi⟩ := ne (f (t+1))
    exact C.step (live _ gt _ eq i hi) ((hf _) hi)
  · intro x i H
    have l (j) (hj : j ∈ D i) : C.Live p x j := by
      filter_upwards [eventually_eventually_nhds.mpr H] with r hr
      obtain ⟨s,gs,hs,m⟩ := ((mem_closure_iff_frequently.mp (g r)).and_eventually
        (hr.and (C.GDupper p r))).exists
      exact m ((hf s) (by rwa [hs gs]))
    constructor
    · rintro ⟨j,hj,m⟩; exact C.step (l j hj) m
    · rintro ⟨j,hj,m⟩; exact C.GDminus (l j hj) m
  · intro x i j hi hj ij swap
    have pair (s t) (H : WPair G f x s t) : D s ⊆ C.P p x ∧ D t ⊆ C.P p (x+1) := by
      have nxt := (show ContinuousAt (fun r : ℝ => r+1) x by fun_prop).eventually (C.GDupper p (x+1))
      obtain ⟨r,⟨_,rfl,rfl⟩,m,q⟩ := (H.and_eventually ((C.GDupper p x).and nxt)).exists
      exact ⟨(hf r).trans m,(hf (r+1)).trans q⟩
    obtain ⟨Y,ze⟩ := pair _ _ swap.1
    obtain ⟨ye,Z⟩ := pair _ _ swap.2
    have eY : e ∈ C.P p x := ye (mem_singleton e)
    have eZ : e ∈ C.P p (x+1) := ze (mem_singleton e)
    have back := (dist_comm _ _).trans (GDnext p x)
    rcases cases i j hi hj ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have bp : ({c,d} : Set Hue) ⊆ C.L p := by rw [h]; grind
      exact ⟨C.GDswap h4 (GDunit p x) (GDunit p _) (GDnext p x) _ rfl bp all Y eY Z eZ,
        C.GDswap h4 (GDunit p _) (GDunit p x) back _ rfl bp all Z eZ Y eY⟩
    · have bp : ({a,b} : Set Hue) ⊆ C.L p := by rw [h]; grind
      exact ⟨C.GDswap h4 (GDunit p x) (GDunit p _) (GDnext p x) _ rfl bp rev Y eY Z eZ,
        C.GDswap h4 (GDunit p _) (GDunit p x) back _ rfl bp rev Z eZ Y eY⟩
  · by_cases sep : ∀ x, ¬ (WLim G f x 1 ∧ WLim G f x 2)
    · exact Or.inl sep
    push Not at sep
    obtain ⟨x,h1,h2⟩ := sep
    have k (i) (lim : WLim G f x i) : C.Strong (D i) (p + u x) := by
      have cl := (C.closedStrong (D i)).preimage (continuous_const.add uc : Continuous (fun r => p + u r))
      apply cl.closure_subset
      exact mem_closure_iff_frequently.mpr (lim.mono fun r hr => C.GDstrong (live r hr.1 i hr.2))
    have full (t) (gt : t ∈ G) (nt : f t ≠ 0) : C.Live (p + u x) t e := by
      rcases (show f t = 1 ∨ f t = 2 by omega) with eq|eq
      · exact C.GDfull all (GDunit p x) (k 2 h2) (live t gt _ eq)
      · exact C.GDfull rev (GDunit p x) (k 1 h1) (live t gt _ eq)
    right
    intro t gt
    by_contra! bad
    exact C.step (full t gt bad.1) (full _ ((shift t).mp gt) bad.2).self_of_nhds
  · intro i j hi hj ij s t x y gs gt fs ft X Y
    rcases cases i j hi hj ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C.signs h n hard v0 (live _ gs _ fs) (live _ gt _ ft) X Y
    · have revh : C.L p = {c,d,a,b} := by rw [h]; ext; grind
      exact C.signs revh (by rw [← revh,h,n]) hard u0 (live _ gs _ fs) (live _ gt _ ft) X Y

end
end Erdos508.Geom.Cover
