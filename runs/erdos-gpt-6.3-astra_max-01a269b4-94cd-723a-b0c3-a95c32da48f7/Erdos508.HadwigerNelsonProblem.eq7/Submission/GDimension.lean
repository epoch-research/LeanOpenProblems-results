import Submission.GCore
import Submission.Polar
import Submission.Sector

/-! # A triple contact with three strong links

Unit balls about interior points are clopen relative to their color. They give
locally constant representatives on a compact disk. If the strong links form a
star at every contact, detouring mesh edges through the centers of these stars
makes the sector test exact on every small face, contrary to boundary parity.
-/

namespace Erdos508.Geom.Cover
open Set Metric Filter Topology Erdos508.Parity Erdos508.Parity.Sector
noncomputable section

private def GDdisk := closedBall (0 : ℂ) 100

variable (C : Cover)

private lemma GDrep (i : Hue) : ∃ v : ℂ → ℂ, ∀ x ∈ GDdisk, i ∈ C.L x →
    dist x (v x) ≤ 1 ∧ ∀ᶠ y in 𝓝 x, v y = v x := by
  classical
  let U (z : interior (C.Q i)) := ball (z : ℂ) 1
  have cov : GDdisk ∩ C.Q i ⊆ ⋃ z, U z := by
    intro x hx
    have m := hx.2
    rw [C.reg i] at m
    obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp m 1 one_pos
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,d⟩
  obtain ⟨s,hs⟩ := ((isCompact_closedBall _ _).inter_right (C.closed i)).elim_finite_subcover
    U (fun _ => isOpen_ball) cov
  let P (x z : ℂ) := ∃ a ∈ s, z = (a : ℂ) ∧ dist x a < 1
  refine ⟨fun x => Classical.epsilon (P x), ?_⟩
  intro x hx hi
  obtain ⟨a,ha,d⟩ := mem_iUnion₂.mp (hs ⟨hx,hi⟩)
  have m : P x (Classical.epsilon (P x)) := Classical.epsilon_spec (p := P x) ⟨a,a,ha,rfl,d⟩
  constructor
  · obtain ⟨b,_,e,hb⟩ := m
    change dist x (Classical.epsilon (P x)) ≤ 1
    rw [e]; exact hb.le
  have stable : ∀ᶠ y in 𝓝 x, ∀ b ∈ s, dist y (b : ℂ) < 1 ↔ dist x b < 1 := by
    apply (eventually_all_finset s).mpr
    intro b _
    have c : ContinuousAt (fun z : ℂ => dist z b) x := by fun_prop
    rcases (C.avoid i x b hi b.property).lt_or_gt with h|h
    · filter_upwards [c.eventually (gt_mem_nhds h)] with y hy using iff_of_true hy h
    · filter_upwards [c.eventually (lt_mem_nhds h)] with y hy using
        iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr h.le)
  filter_upwards [stable] with y hy
  apply congrArg Classical.epsilon
  funext z
  apply propext
  exact ⟨fun ⟨b,hb,e,h⟩ => ⟨b,hb,e,(hy b hb).mp h⟩,
    fun ⟨b,hb,e,h⟩ => ⟨b,hb,e,(hy b hb).mpr h⟩⟩

private lemma GDuniform (P : ℂ → ℂ → Prop) (h : ∀ p ∈ GDdisk, ∀ᶠ y in 𝓝 p, P p y)
    (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, δ ≤ ε ∧ ∀ x ∈ GDdisk, ∃ p ∈ GDdisk,
      ∀ y, dist y x ≤ δ → dist y p ≤ ε ∧ P p y := by
  let U (p : GDdisk) := ball (p : ℂ) ε ∩ interior {y | P p y}
  have hc : GDdisk ⊆ ⋃ p, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self he,mem_interior_iff_mem_nhds.mpr (h x hx)⟩
  obtain ⟨d,hd,b⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall _ _)
    (c := U) (fun _ => isOpen_ball.inter isOpen_interior) hc
  refine ⟨min (d/2) ε, lt_min (by positivity) he, min_le_right .., ?_⟩
  intro x hx
  obtain ⟨p,hp⟩ := b x hx
  refine ⟨p,p.property,?_⟩
  intro y hy
  have a := hp (mem_ball.mpr (show dist y x < d by linarith [(le_min_iff.mp hy).1]))
  exact ⟨(mem_ball.mp a.1).le,interior_subset a.2⟩

private def GDchart (v : Hue → ℂ → ℂ) (p y : ℂ) := C.L y ⊆ C.L p ∧
  (∀ i ∈ C.L y, v i y = v i p) ∧ (∀ i j, C.Strong {i,j} y → C.Strong {i,j} p)

private lemma GDcharts : ∃ (v : Hue → ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧
    (∀ i x, x ∈ GDdisk → i ∈ C.L x → dist x (v i x) ≤ 1) ∧
    ∀ x ∈ GDdisk, ∃ p ∈ GDdisk, ∀ y, dist y x ≤ ρ → C.GDchart v p y := by
  choose v hv using C.GDrep
  have H (p : ℂ) (hp : p ∈ GDdisk) : ∀ᶠ y in 𝓝 p, C.GDchart v p y := by
    have h₁ : ∀ᶠ y in 𝓝 p, ∀ i ∈ C.L p, v i y = v i p :=
      (eventually_all_finite (C.L p).toFinite).mpr fun i hi => (hv i p hp hi).2
    have h₂ : ∀ᶠ y in 𝓝 p, ∀ i j, C.Strong {i,j} y → C.Strong {i,j} p := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : C.Strong {i,j} p
      · exact Eventually.of_forall fun _ _ => h
      filter_upwards [(C.closedStrong {i,j}).isOpen_compl.mem_nhds h] with y hy h'
      exact False.elim (hy h')
    filter_upwards [C.upper p,h₁,h₂] with y hy a b using ⟨hy,fun i hi => a i (hy hi),b⟩
  obtain ⟨ρ,pos,small,hr⟩ := GDuniform _ H 1 one_pos
  refine ⟨v,ρ,pos,small,fun i x hx hi => (hv i x hx hi).1,?_⟩
  intro x hx
  obtain ⟨p,hp,h⟩ := hr x hx
  exact ⟨p,hp,fun y d => (h y d).2⟩

private def GDreach (ρ : ℝ) (p x : ℂ) := dist x p ≤ ρ / 2 ∧ C.L x ⊆ C.L p

private lemma GDedges (ρ : ℝ) (hρ : 0 < ρ) : ∃ (e : ℂ → ℂ → ℂ) (δ : ℝ),
    0 < δ ∧ δ ≤ ρ / 2 ∧ (∀ x y, e x y = e y x) ∧ ∀ x ∈ GDdisk,
    ∀ y, dist x y ≤ δ → e x y ∈ GDdisk ∧ C.GDreach ρ (e x y) x ∧ C.GDreach ρ (e x y) y := by
  obtain ⟨δ,pos,sm,h⟩ := GDuniform (fun p y => C.L y ⊆ C.L p)
    (fun p _ => C.upper p) (ρ/2) (by positivity)
  let A (x y p : ℂ) := p ∈ GDdisk ∧ C.GDreach ρ p x ∧ C.GDreach ρ p y
  refine ⟨fun x y => Classical.epsilon (A x y),δ,pos,sm,?_,?_⟩
  · intro x y
    apply congrArg Classical.epsilon
    funext p
    exact propext (and_congr_right fun _ => and_comm)
  intro x hx y d
  obtain ⟨p,hp,a⟩ := h x hx
  exact Classical.epsilon_spec (p := A x y)
    ⟨p,hp,a x (by rw [dist_self]; exact pos.le),a y (by rwa [dist_comm])⟩

private def GDno := ∀ x, (C.L x).ncard = 3 →
  ∃ i ∈ C.L x, ∃ j ∈ C.L x, ¬C.Strong {i,j} x

/-- With no full triple, all nontrivial strong links share a vertex. -/
private lemma GDhub (h : C.Thin) (n : C.GDno) (x : ℂ) : ∃ r ∈ C.L x,
    ∀ i ∈ C.L x, ∀ j ∈ C.L x, C.Strong {i,j} x → i = j ∨ i = r ∨ j = r := by
  by_cases d : (C.L x).ncard = 3
  · obtain ⟨a,ha,b,hb,m⟩ := n x d
    have ab : a ≠ b := by
      rintro rfl
      exact m (by simpa using C.singleton a ha)
    have m' : ¬ C.Strong {b,a} x := by rwa [Set.pair_comm]
    obtain ⟨u,v,w,uv,uw,vw,e⟩ := Set.ncard_eq_three.mp d
    simp only [e,mem_insert_iff,mem_singleton_iff] at ha hb ⊢
    have aux : ∃ r, (r = u ∨ r = v ∨ r = w) ∧ r ≠ a ∧ r ≠ b := by
      by_contra! h'
      have hu := h' u (Or.inl rfl)
      have hv := h' v (Or.inr (Or.inl rfl))
      have hw := h' w (Or.inr (Or.inr rfl))
      grind only
    obtain ⟨r,hr,ra,rb⟩ := aux
    refine ⟨r,hr,?_⟩
    intro i hi j hj s
    grind only
  by_cases d' : (C.L x).ncard = 2
  · obtain ⟨u,v,_,e⟩ := Set.ncard_eq_two.mp d'
    simp only [e,mem_insert_iff,mem_singleton_iff]
    exact ⟨u,Or.inl rfl,by grind only⟩
  obtain ⟨i,hi⟩ := C.cover x
  have s := Set.ncard_le_one_iff_subsingleton.mp (show (C.L x).ncard ≤ 1 from by
    have := h x; omega)
  exact ⟨i,hi,fun _ ha _ hb _ => Or.inl (s ha hb)⟩

/-- A link to the hub from each color, and an exact potential on all strong links. -/
private lemma GDstar (h : C.Thin) (g : C.Linked) (n : C.GDno) (v : Hue → ℂ → ℂ) (x : ℂ) :
    ∃ r ∈ C.L x, (∀ i ∈ C.L x, C.Strong {i,r} x) ∧ ∃ a : Hue → F,
      ∀ i ∈ C.L x, ∀ j ∈ C.L x, C.Strong {i,j} x → cut (v i x) (v j x) = a i + a j := by
  obtain ⟨r,hr,hub⟩ := C.GDhub h n x
  refine ⟨r,hr,?_,fun i => cut (v i x) (v r x),?_⟩
  · intro i hi
    by_cases e : r = i
    · subst r; simpa using C.singleton i hi
    obtain ⟨a,ha,b,hb,h₁,h₂,s⟩ := g x {i} i r hi hr rfl e
    change a = i at h₁
    change b ≠ i at h₂
    subst a
    rcases hub _ hi _ hb s with eq|eq|eq
    · exact (h₂ eq.symm).elim
    · exact (e eq.symm).elim
    · rwa [← eq]
  · intro i hi j hj s
    dsimp only
    rcases hub _ hi _ hj s with eq|eq|eq
    · rw [eq,diag,F.add_eq_zero]
    · rw [eq,diag,zero_add,Sector.symm]
    · rw [eq,diag,add_zero]

/- The mesh interface does not assume that all faces lie inside its rim.
Project to the unit disk before rescaling, so only compact estimates are needed. -/
private def GDproj (x : ℂ) := (100 : ℝ) • clip 0 x

private lemma GDinside (x : ℂ) : GDproj x ∈ GDdisk := by
  have d : dist 0 (clip 0 x) ≤ 1 := by
    rcases le_total (dist 0 x) 1 with h|h
    · rwa [clip_inside h]
    · exact (clip_unit h).le
  rw [dist_zero_left] at d
  rw [GDdisk,mem_closedBall,dist_zero_right,GDproj,norm_smul,Real.norm_of_nonneg (by norm_num)]
  linarith

private lemma GDlip {δ : ℝ} {x y : ℂ} (h : dist x y ≤ δ/200) :
    dist (GDproj x) (GDproj y) ≤ δ := by
  rw [GDproj,GDproj,dist_smul₀,Real.norm_of_nonneg (by norm_num)]
  linarith [clip_lip 0 x y]

/-- The sector argument of `Patch.odd_boundary`, on a rescaled plain mesh. -/
private lemma GDmesh {δ : ℝ} (pos : 0 < δ) (sm : δ ≤ 1)
    (v : ℂ → ℂ) (w : ℂ → ℂ → ℂ) (hs : ∀ x y, w x y = w y x)
    (hv : ∀ x ∈ GDdisk, dist x (v x) ≤ 4)
    (hw : ∀ x ∈ GDdisk, ∀ y, dist x y ≤ δ → dist x (w x y) ≤ 4)
    (hz : ∀ x ∈ GDdisk, ∀ y ∈ GDdisk, ∀ z ∈ GDdisk,
      dist x y ≤ δ → dist y z ≤ δ → dist z x ≤ δ →
      broken v w x y + broken v w y z + broken v w z x = 0) : False := by
  obtain ⟨T,inst,⟨P⟩⟩ := exists_mesh (δ / 200) 1 (by positivity) le_rfl
  let f (x y : ℂ) := broken v w (GDproj x) (GDproj y)
  have zero : ∑ t, (P.tri t).bd f = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    obtain ⟨a,b,c⟩ := P.fine t
    exact hz _ (GDinside _) _ (GDinside _) _ (GDinside _) (GDlip a) (GDlip b) (GDlip c)
  rw [P.stokes _ (fun x y => broken_symm v w hs _ _) (fun x => broken_diag v w _)] at zero
  let rim (k : ℕ) := GDproj (P.rim k)
  have scale (k : ℕ) : rim k = (100 : ℝ) • P.u k := by
    have d : dist 0 (P.u k) ≤ 1 := by rw [dist_zero_left,P.norm]
    unfold rim GDproj Mesh.rim
    rw [one_smul,clip_inside d]
  have inside (k : ℕ) : rim k ∈ GDdisk := GDinside _
  have rim_im (k : ℕ) : (rim k).im = 100 * (P.u k).im := by
    rw [scale,Complex.smul_im,smul_eq_mul]
  let b (k : ℕ) := broken v w (rim k) (rim (k+1))
  have dm (k : ℕ) : dist (rim k) (rim (k+1)) ≤ δ := GDlip (P.rimstep k)
  have d (k : ℕ) : 25 ≤ ‖rim k‖ := by rw [scale,norm_smul,P.norm]; norm_num
  have a (k : ℕ) := potential (d k) (le_trans (hv _ (inside k)) (by norm_num))
    (le_trans (hw _ (inside k) _ (dm k)) (by norm_num))
  have e (k : ℕ) := potential (d k) (le_trans (hw _ (inside k) _ (dm k)) (by norm_num))
    (show dist (rim k) (v (rim (k+1))) ≤ 10 by
      linarith [dist_triangle (rim k) (rim (k+1)) (v (rim (k+1))),dm k,hv _ (inside (k+1))])
  have up (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+3*P.m) :
      b k = lo (v (rim k)) + lo (v (rim (k+1))) := by
    have z : 0 ≤ (rim k).im := by
      rw [rim_im]; exact mul_nonneg (by norm_num) (P.upper k (by omega))
    unfold b
    rw [broken, (a k).1 z,(e k).1 z,telescope]
  have dn (k : ℕ) (j : 3*P.m ≤ k) (hk : k < 3*P.m+3*P.m) :
      b k = hi (v (rim k)) + hi (v (rim (k+1))) := by
    have z : (rim k).im ≤ 0 := by
      rw [rim_im]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (P.lower k j (by omega))
    unfold b
    rw [broken, (a k).2 z,(e k).2 z,telescope]
  have ul := sum_path 0 (3*P.m) (fun k => lo (v (rim k))) b up
  simp only [zero_add] at ul
  have dl := sum_path (3*P.m) (3*P.m) (fun k => hi (v (rim k))) b dn
  have m := show 3*P.m + 3*P.m = 6*P.m by omega
  rw [m] at dl
  have y := P.periodic 0
  rw [zero_add] at y
  have rr : rim (6*P.m) = rim 0 := by rw [scale,scale,y]
  rw [rr] at dl
  apply one_ne_zero (α := F)
  symm
  rw [← zero]
  change ∑ k ∈ Finset.range (6*P.m), b k = 1
  rw [← m,Finset.sum_range_add,ul,dl]
  have r : 0 ≤ (v (rim 0)).re := by
    have h := abs_le.mp (re_abs (le_trans (hv _ (inside 0)) (by norm_num)))
    have a : (rim 0).re = 100 := by simp [scale,P.first]
    linarith
  have l : (v (rim (3*P.m))).re < 0 := by
    have h := abs_le.mp (re_abs (le_trans (hv _ (inside (3*P.m))) (by norm_num)))
    have a : (rim (3*P.m)).re = -100 := by simp [scale,P.mid]
    linarith
  rcases lt_or_ge (v (rim 0)).im 0 with h|h
  · simp [lo,hi,r,not_le.mpr l,h,not_le.mpr h]
  · simp [lo,hi,r,not_le.mpr l,h,not_lt.mpr h]

/-- Some triple contact has all three strong links. -/
theorem junction (C : Cover) (h : C.Thin) (g : C.Linked) :
    ∃ x, (C.L x).ncard = 3 ∧ ∀ i ∈ C.L x, ∀ j ∈ C.L x, C.Strong {i,j} x := by
  by_contra! n
  obtain ⟨v,ρ,pos,sm,near,charts⟩ := C.GDcharts
  obtain ⟨e,δ,dpos,dsm,es,edges⟩ := C.GDedges ρ pos
  choose f hf using C.cover
  have mem (x : ℂ) : f x ∈ C.L x := hf x
  choose r hr link A pot using C.GDstar h g n v
  let V (x : ℂ) := v (f x) x
  let W (x y : ℂ) := v (r (e x y)) (e x y)
  refine GDmesh dpos (by linarith) V W ?_ ?_ ?_ ?_
  · intro x y; unfold W; rw [es]
  · intro x hx
    exact (near _ _ hx (mem x)).trans (by norm_num)
  · intro x hx y d
    obtain ⟨he,a,_⟩ := edges x hx y d
    exact (dist_triangle x (e x y) (W x y)).trans
      ((add_le_add a.1 (near _ _ he (hr _))).trans (by linarith))
  intro x hx y hy z hz dxy dyz dzx
  obtain ⟨p,_,chart⟩ := charts x hx
  -- Both halves of each detour are strong links in the same chart.
  have half (u m : ℂ) (hu : dist u x ≤ δ) (hm : dist m x ≤ ρ) (l : C.L u ⊆ C.L m) :
      cut (V u) (v (r m) m) = A p (f u) + A p (r m) := by
    have a := chart u (by linarith)
    have b := chart m hm
    unfold V
    rw [a.2.1 _ (mem u),b.2.1 _ (hr m)]
    exact pot p _ (a.1 (mem u)) _ (b.1 (hr m)) (b.2.2 _ _ (link m _ (l (mem u))))
  have edge (u t : ℂ) (hu : u ∈ GDdisk) (du : dist u x ≤ δ) (dt : dist t x ≤ δ)
      (d : dist u t ≤ δ) : broken V W u t = A p (f u) + A p (f t) := by
    obtain ⟨_,a,b⟩ := edges u hu t d
    have m : dist (e u t) x ≤ ρ := by
      linarith [dist_triangle (e u t) u x,dist_comm u (e u t),a.1]
    unfold broken W
    rw [Sector.symm _ (V t),half u _ du m a.2,half t _ dt m b.2,
      add_comm (A p (f t)),telescope]
  have dxx : dist x x ≤ δ := by rw [dist_self]; exact dpos.le
  have dyx : dist y x ≤ δ := by rwa [dist_comm]
  rw [edge x y hx dxx dyx dxy,edge y z hy dyx dzx dyz,edge z x hz dzx dxx dzx,
    telescope,add_comm (A p (f z)),F.add_eq_zero]

end
end Erdos508.Geom.Cover
