import Submission.RoleBins

/-! Finite-height capture. -/
set_option linter.style.openClassical false

noncomputable section
open Finset
open scoped Classical
namespace Erdos104.LittleDrawing
variable {V E : Type*}

abbrev Plane (R : Type*) := R × R

def sqDist {R : Type*} [Ring R] (a b : Plane R) : R := (a.1-b.1)^2 + (a.2-b.2)^2

structure Drawing (R : Type*) [Ring R] (P : Finset V) (T : Finset E) (w : E → Fin 3 → V) where
  site : V → Plane R
  center : E → Plane R
  sites_inj : Set.InjOn site ↑P
  centers_inj : Set.InjOn center ↑T
  slots_inj : ∀ e ∈ T, Function.Injective (w e)
  slots_mem : ∀ e ∈ T, ∀ i, w e i ∈ P
  unit : ∀ e ∈ T, ∀ i, sqDist (center e) (site (w e i)) = 1

variable {P : Finset V} {T : Finset E} {w : E → Fin 3 → V}

def Drawing.restrict {R : Type*} [Ring R] (d : Drawing R P T w) {H : Finset E} (h : H ⊆ T) :
    Drawing R P H w where
  site := d.site
  center := d.center
  sites_inj := d.sites_inj
  centers_inj := d.centers_inj.mono h
  slots_inj _ he := d.slots_inj _ (h he)
  slots_mem _ he := d.slots_mem _ (h he)
  unit _ he := d.unit _ (h he)

private def z (p : Plane ℝ) : ℂ := ⟨p.1, p.2⟩
private lemma zinj : Function.Injective z := fun _ _ h => Prod.ext (Complex.mk.inj h).1 (Complex.mk.inj h).2

private lemma dist_one {a b : Plane ℝ} (h : sqDist a b = 1) : dist (z a) (z b) = 1 := by
  have hs : dist (z a) (z b) ^ 2 = 1 := by
    simpa only [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      z, ← sq, sqDist] using h
  nlinarith [dist_nonneg (x:=(z a)) (y:=(z b))]

theorem Drawing.pair_cap (d : Drawing ℝ P T w) {v u : V} (hv : v ∈ P) (hu : u ∈ P) (hne : v ≠ u) :
    (RoleBins.pairCenters T w v u).card ≤ 2 := by
  by_contra! hl
  obtain ⟨e,he,f,hf,g,hg,h1,h2,h3⟩ := two_lt_card.mp hl
  have info {e} (he : e ∈ RoleBins.pairCenters T w v u) : e ∈ T ∧
      dist (z (d.center e)) (z (d.site v)) = 1 ∧ dist (z (d.center e)) (z (d.site u)) = 1 := by
    obtain ⟨het,⟨i,rfl⟩,⟨j,rfl⟩⟩ := RoleBins.mem_pairCenters.mp he
    exact ⟨het,dist_one (d.unit e het i),dist_one (d.unit e het j)⟩
  obtain ⟨he,hev,heu⟩ := info he
  obtain ⟨hf,hfv,hfu⟩ := info hf
  obtain ⟨hg,hgv,hgu⟩ := info hg
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
    (fun h => hne (d.sites_inj hv hu (zinj h))) (fun h => h1 (d.centers_inj he hf (zinj h)))
    hev hfv hgv heu hfu hgu
  rcases h with h | h
  · exact h2 (d.centers_inj he hg (zinj h.symm))
  · exact h3 (d.centers_inj hf hg (zinj h.symm))

private def rotate (t : ℝ) (p : Plane ℝ) : Plane ℝ :=
  ((p.1+t*p.2)/Real.sqrt (1+t^2), (p.2-t*p.1)/Real.sqrt (1+t^2))

private lemma rotate_dist (t : ℝ) (a b : Plane ℝ) : sqDist (rotate t a) (rotate t b) = sqDist a b := by
  have ht : 0 < 1+t^2 := by positivity
  have hd := Real.sqrt_pos.mpr ht
  have hs := Real.sq_sqrt ht.le
  dsimp [sqDist,rotate]; field_simp
  rw [hs]; ring

private def slopes (D : Finset (Plane ℝ)) : Finset ℝ :=
  ((D ×ˢ D).image fun x => (x.2.1-x.1.1)/(x.1.2-x.2.2)) ∪
  ((D ×ˢ D).image fun x => (x.1.2-x.2.2)/(x.1.1-x.2.1))

private lemma axes (D : Finset (Plane ℝ)) : ∃ t : ℝ,
    Set.InjOn (fun p => (rotate t p).1) ↑D ∧ Set.InjOn (fun p => (rotate t p).2) ↑D := by
  obtain ⟨t, ht⟩ := (slopes D).finite_toSet.exists_notMem
  have hs : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨t, ?_, ?_⟩
  · intro a ha b hb h
    have he : a.1+t*a.2 = b.1+t*b.2 := (div_left_inj' hs.ne').mp h
    by_cases h2 : a.2 = b.2
    · exact Prod.ext (by rw [h2] at he; linarith) h2
    · exfalso; apply ht; apply mem_union_left
      refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr h2)).mpr; linarith
  · intro a ha b hb h
    have he : a.2-t*a.1 = b.2-t*b.1 := (div_left_inj' hs.ne').mp h
    by_cases h1 : a.1 = b.1
    · exact Prod.ext h1 (by rw [h1] at he; linarith)
    · exfalso; apply ht; apply mem_union_right
      refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr h1)).mpr; linarith

theorem Drawing.chart_copy (d : Drawing ℝ P T w) :
    ∃ (p : V → Plane ℝ) (q : E → Plane ℝ) (a : ℝ), 0 < a ∧ a < 1 ∧
      Set.InjOn (fun v => (p v).1) ↑P ∧ Set.InjOn q ↑T ∧
      ∀ e ∈ T, ∀ i, |(q e).1-(p (w e i)).1| ≤ a ∧ sqDist (q e) (p (w e i)) = 1 := by
  let D := P.image d.site ∪ T.image d.center
  obtain ⟨t,hx,hy⟩ := axes D
  let p := fun v => rotate t (d.site v)
  let q := fun e => rotate t (d.center e)
  have ps {v} (h : v ∈ P) : d.site v ∈ D := mem_union_left _ (mem_image_of_mem _ h)
  have qs {e} (h : e ∈ T) : d.center e ∈ D := mem_union_right _ (mem_image_of_mem _ h)
  let dx := fun (ei : E × Fin 3) => |(q ei.1).1-(p (w ei.1 ei.2)).1|
  let X := insert 0 ((T ×ˢ (univ : Finset (Fin 3))).image dx)
  have X0 : 0 ∈ X := mem_insert_self ..
  have unit (e) (he : e ∈ T) (i) : sqDist (q e) (p (w e i)) = 1 := (rotate_dist ..).trans (d.unit e he i)
  have bound : ∀ x ∈ X, x < 1 := by
    intro x hx'; rcases mem_insert.mp hx' with rfl | hr
    · norm_num
    obtain ⟨⟨e,i⟩,hei,rfl⟩ := mem_image.mp hr
    have he := (mem_product.mp hei).1
    have vne : (q e).2 ≠ (p (w e i)).2 := by
      intro h
      have h' := hy (qs he) (ps (d.slots_mem e he i)) h
      have hh := d.unit e he i; simp [h',sqDist] at hh
    have hh := unit e he i; change _ ^ 2 + _ ^ 2 = 1 at hh
    have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr vne)
    dsimp only [dx]; rw [abs_lt]; constructor <;> nlinarith
  let hX : X.Nonempty := ⟨0,X0⟩
  let m := X.max' hX
  have h0 : 0 ≤ m := le_max' X 0 X0
  have h1 : m < 1 := bound _ (max'_mem X hX)
  refine ⟨p,q,(m+1)/2, by linarith, by linarith, ?_, ?_, ?_⟩
  · intro v hv u hu h; exact d.sites_inj hv hu (hx (ps hv) (ps hu) h)
  · intro e he f hf h; exact d.centers_inj he hf (hx (qs he) (qs hf) (congrArg Prod.fst h))
  · intro e he i
    have hdx : dx (e,i) ∈ X := mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨he, mem_univ i⟩))
    refine ⟨(le_max' X _ hdx).trans ?_, unit e he i⟩; change m ≤ (m+1)/2; linarith

end Erdos104.LittleDrawing
