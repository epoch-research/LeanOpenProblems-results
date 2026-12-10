import Submission.SphericalMotion

/-! # Three-coordinate adapters for the spherical line packets -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Quaternion Polynomial Finset BigOperators
open MvPolynomial
open Erdos1083.SphericalSection Erdos1083.SphericalMotion
namespace Erdos1083.SphericalInstance

abbrev Poly := MvPolynomial (Fin 3) ℂ

def affParam (x v : Vec) (i : Fin 3) : ℂ[X] :=
  Polynomial.C (x i : ℂ) + Polynomial.X * Polynomial.C (v i : ℂ)

def rest (x v : Vec) : Poly →ₐ[ℂ] ℂ[X] := aeval (affParam x v)

def vars3 : Fin 4 → Poly := Fin.cases 1 X

def project : SphericalSection.R →ₐ[ℂ] Poly := aeval vars3

private theorem var_deg (i : Fin 4) : (vars3 i).totalDegree ≤ 1 := by
  induction i using Fin.cases <;> simp [vars3]

private theorem linear_subst_deg {σ τ K : Type*} [Field K]
    (y : σ → MvPolynomial τ K) (hy : ∀ i, (y i).totalDegree ≤ 1) (f : MvPolynomial σ K) :
    (aeval y f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [←support_sum_monomial_coeff f]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_).trans (le_totalDegree hm))
  simpa using Nat.mul_le_mul_left (m _) (hy _)

private theorem params_eq {a b : A} (ha : Good a) (hb : Good b) (hn : rden a b≠0) (i : Fin 4) :
    (rest (vec (baseQ a b)) (vec (dirQ a b))) (vars3 i) = param a b i := by
  have eqP : ∀ j : Fin 4,
      param a b j = Polynomial.C ((Quaternion.equivTuple ℝ (baseQ a b) j:ℝ):ℂ) +
        Polynomial.X*Polynomial.C ((Quaternion.equivTuple ℝ (dirQ a b) j:ℝ):ℂ) := by
    have hh (q : A) (j : Fin 4) : coords (lift q) j = ((Quaternion.equivTuple ℝ q j:ℝ):ℂ) := by fin_cases j <;> rfl
    have hs (q : A) (s : ℝ) (j : Fin 4) : Quaternion.equivTuple ℝ (s • q) j = s * Quaternion.equivTuple ℝ q j := by fin_cases j <;> rfl
    intro j; simp only [param,hh,den,baseQ,dirQ,hs,Complex.ofReal_mul, Complex.ofReal_inv,rden]
  rw [eqP]
  cases i using Fin.cases with
  | zero => simp [vars3, Quaternion.equivTuple_apply, base_re hn, dir_re ha hb]
  | succ i =>
    change (aeval _) (X i : Poly) = _
    rw [aeval_X]
    fin_cases i <;> rfl

private theorem restriction_project {a b : A} (ha : Good a) (hb : Good b) (hn : rden a b≠0) (f : R) :
    (rest (vec (baseQ a b)) (vec (dirQ a b))) (project f) = restriction a b f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [project,restriction]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    simp only [map_mul,hf]
    have hu : project (X i) = vars3 i := aeval_X vars3 i
    have hv : restriction a b (X i) = param a b i := aeval_X (param a b) i
    rw [hu,hv,params_eq ha hb hn]

/-- Rank for literal real three-coordinate affine lines in a scalar-one chart.
No semicontinuity or complex-rank assumptions; all polynomials have explicit
complex coefficients and the points/line coefficients themselves are real. -/
theorem affParam_rank (S T : Finset A) (hS : ∀a∈S, Good a) (hT : ∀b∈T, Good b)
    (hST : ∀a∈S, ∀b∈T, b≠ -a) (E : Finset (A×A)) (hE : E ⊆ S×ˢT) (m : ℕ) :
    ∃ f : Fin m × E → Poly, (∀ j, (f j).totalDegree ≤ S.card + T.card + 2*m) ∧
      LinearIndependent ℂ (fun j => fun e : E =>
        rest (vec (baseQ e.1.1 e.1.2)) (vec (dirQ e.1.1 e.1.2)) (f j)) := by
  have hD (a) (ha:a∈S) (b) (hb:b∈T) : rden a b ≠ 0 := (denom_pos (hS _ ha) (hT _ hb) (hST _ ha _ hb)).ne'
  obtain ⟨f,hd,hi⟩ := packet_restrictions_independent S T hS hT (fun a ha b hb => by
    change ((rden a b:ℝ):ℂ) ≠ 0; exact_mod_cast hD _ ha _ hb) E hE m
  refine ⟨fun j => project (f j), fun j => (linear_subst_deg vars3 var_deg _).trans (hd j), ?_⟩
  have h (e:E) (j) := restriction_project (hS _ (Finset.mem_product.mp (hE e.2)).1)
    (hT _ (Finset.mem_product.mp (hE e.2)).2)
    (hD _ (Finset.mem_product.mp (hE e.2)).1 _ (Finset.mem_product.mp (hE e.2)).2) (f j)
  simpa only [h] using hi

/-- Euclidean coordinates on the unit sphere. -/
abbrev Site := EuclideanSpace ℝ (Fin 3)

def site (x : Site) : A := pureVec x.ofLp

theorem site_injective : Function.Injective site := by
  intro x y H
  have HH := congrArg vec H
  apply WithLp.ofLp_injective 2; simpa [site] using HH

theorem site_neg (x : Site) : site (-x) = -site x := map_neg pureVec x.ofLp

private theorem normSq_site (x : Site) : Quaternion.normSq (site x) = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,Quaternion.normSq_def']
  change 0^2+x.ofLp 0^2+x.ofLp 1^2+x.ofLp 2^2=_; ring

theorem site_good {x : Site} (hx : ‖x‖=1) : Good (site x) :=
  ⟨rfl, by rw [normSq_site,hx,one_pow]⟩

private theorem normSq_site_sub (x y : Site) : Quaternion.normSq (site x-site y) = dist x y^2 := by
  rw [dist_eq_norm_sub,←normSq_site]
  congr 1; exact (map_sub pureVec x.ofLp y.ofLp).symm

private def sourceEmb : Site ↪ A := ⟨site,site_injective⟩

theorem act_inj {h : A} (hh : h ≠ 0) : Function.Injective (action h) := by
  intro x y H
  have H' := congrArg (fun z : A => h⁻¹*z*h) H
  simpa [action,mul_assoc,hh] using H'

private def targetEmb (h : A) (hh : h ≠ 0) : Site ↪ A := ⟨fun x => action h (site x), (act_inj hh).comp site_injective⟩

def pBase (h : A) (z : Site×Site) := vec (baseQ (site z.1) (action h (site z.2)))
def pDir (h : A) (z : Site×Site) := vec (dirQ (site z.1) (action h (site z.2)))

/-- Rank on arbitrary subsets of the original labels (only their coordinates
were rotated). The parameter and source indices remain the original indices. -/
theorem rank_rotated (P : Finset Site) (hP : ∀x∈P, ‖x‖=1) {h:A} (hh:h≠0)
    (hST : ∀a∈P,∀b∈P, action h (site b) ≠ -site a) (Y : Finset (Site×Site))
    (hY : Y⊆P×ˢP) (m : ℕ) :
    ∃ f : Fin m × Y → Poly, (∀j, (f j).totalDegree ≤ P.card + P.card +2*m) ∧
      LinearIndependent ℂ (fun j => fun e:Y => rest (pBase h e.val) (pDir h e.val) (f j)) := by
  classical
  let tEmb := targetEmb h hh
  let ι := sourceEmb.prodMap tEmb
  let e := Finset.equivMap ι Y
  have hS : ∀a∈P.map sourceEmb, Good a := by
    intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha; exact site_good (hP _ hx)
  have hT : ∀b∈P.map tEmb, Good b := by
    intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha; exact action_good hh (site_good (hP _ hx))
  have hA : ∀a∈P.map sourceEmb, ∀b∈P.map tEmb, b ≠ -a := by
    intro a ha b hb; obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb; exact hST _ hx _ hy
  have hE : Y.map ι ⊆ (P.map sourceEmb) ×ˢ (P.map tEmb) := by
    intro k hk; obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hY hz)
    exact Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨z.1,ha,rfl⟩, Finset.mem_map.mpr ⟨z.2,hb,rfl⟩⟩
  obtain ⟨f,hd,hli⟩ := affParam_rank (P.map sourceEmb) (P.map tEmb) hS hT hA _ hE m
  let ei := (Equiv.refl (Fin m)).prodCongr e
  refine ⟨f ∘ ei, fun j => by simpa using hd (ei j),?_⟩
  exact (hli.comp _ ei.injective).map' (LinearEquiv.funCongrLeft ℂ ℂ[X] e).toLinearMap
    (LinearMap.ker_eq_bot.mpr (LinearEquiv.funCongrLeft ℂ ℂ[X] e).injective)

def On (h : A) (x : Vec) (z : Site×Site) := ∃t:ℝ, pBase h z+t • pDir h z=x

theorem on_iff {a b : Site} (ha:‖a‖=1) (hb:‖b‖=1) (h:A) (hh:h≠0) (hop:action h (site b)≠-site a) (x : Vec) :
    On h x (a,b) ↔ chart x*site a = action h (site b) * chart x := by
  rw [match_chart_iff (site_good ha) (action_good hh (site_good hb)) hop]
  exact exists_congr fun _ => eq_comm

theorem exists_label_frame (P : Finset Site) (hP : ∀x∈P, ‖x‖=1) (hopp : ∀a∈P,∀b∈P,b≠-a) :
    ∃ h : A, h ≠ 0 ∧ (∀a∈P,∀b∈P, action h (site b)≠ -site a) ∧
      ∀a∈P,∀b∈P,∀c∈P,∀d∈P, dist a c=dist b d → ∃x:Vec, On h x (a,b) ∧ On h x (c,d) := by
  classical
  have noAnt (a) (ha:a∈P) (b) (hb:b∈P) : site b ≠ -site a := by
    rw [←site_neg]; exact fun H => hopp _ ha _ hb (site_injective H)
  let K := (P×P)×(P×P)
  let witnessProp (k : K) (q : A) := q ≠ 0 ∧ (dist k.1.1.val k.2.1.val=dist k.1.2.val k.2.2.val →
      q*site k.1.1.val=site k.1.2.val*q ∧ q*site k.2.1.val=site k.2.2.val*q)
  have hf (k:K) : ∃q, witnessProp k q := by
    by_cases H : dist k.1.1.val k.2.1.val=dist k.1.2.val k.2.2.val
    · obtain ⟨q,hq,h1,h2⟩ := exists_two_matches (site_good (hP _ k.1.1.2)) (site_good (hP _ k.1.2.2))
        (site_good (hP _ k.2.1.2)) (site_good (hP _ k.2.2.2))
        (noAnt _ k.1.1.2 _ k.1.2.2) (by rw [normSq_site_sub,normSq_site_sub,H])
      exact ⟨q,hq,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨1,one_ne_zero, fun e=> (H e).elim⟩
  choose q hq using hf
  obtain ⟨h,hh,hframe,hopp'⟩ := exists_common_chart (P.map sourceEmb) (P.map sourceEmb) (Finset.univ.image q)
    (by intro a ha b hb; obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp ha; obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp hb; exact noAnt _ hy _ hz)
    (by intro p hp; obtain ⟨k,-,rfl⟩:=Finset.mem_image.mp hp; exact (hq k).1)
  have hs' (a) (ha:a∈P) (b) (hb:b∈P) := hopp' _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩) _ (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
  refine ⟨h,hh,hs',?_⟩
  intro a ha b hb c hc d hd He
  let k : K := ((⟨a,ha⟩,⟨b,hb⟩),(⟨c,hc⟩,⟨d,hd⟩))
  obtain ⟨h1,h2⟩ := (hq k).2 He
  let p := normalize (h * q k)
  have hr : p.re=1 := normalize_re (hframe _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))
  refine ⟨vec p,(on_iff (hP _ ha) (hP _ hb) h hh (hs' _ ha _ hb) _).2 ?_,
    (on_iff (hP _ hc) (hP _ hd) h hh (hs' _ hc _ hd) _).2 ?_⟩
  · rw [chart_vec hr]; exact shifted_match hh h1
  · rw [chart_vec hr]; exact shifted_match hh h2

end Erdos1083.SphericalInstance
