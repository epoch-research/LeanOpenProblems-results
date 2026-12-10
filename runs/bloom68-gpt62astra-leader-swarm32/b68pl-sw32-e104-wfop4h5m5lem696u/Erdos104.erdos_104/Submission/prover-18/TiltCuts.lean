import FormalConjecturesUtil

/-! # Small linear tilts for finite sign counts

At a critical point of `p (1+ux+vy)` off `p=0`, the Euler-type polynomial
`W=p+x p_x+y p_y` cannot vanish, and `p_x+uW=p_y+vW=0`. Stripping the components of
the first equation lying in `W=0` makes the two equations coprime for all but finitely
many second parameters. On an irreducible curve one instead controls the tangential
derivative. All parameter choices can be made in any positive neighborhood of zero.
-/
noncomputable section
namespace Erdos104.TiltCuts
open MvPolynomial Finset
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Pt := Fin 2 → ℝ
def tilt (u v : ℝ) : Poly := 1 + C u*X 0 + C v*X 1
def W (p : Poly) := p + X 0*pderiv 0 p + X 1*pderiv 1 p

lemma derivative_drop (p : Poly) (i : Fin 2) (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨m,hm,hmax⟩ := (pderiv i p).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun s => s.sum fun _ e => e)
  have hc := mem_support_iff.mp hm; rw [coeff_pderiv] at hc
  have hm' : m+Finsupp.single i 1∈p.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hs := le_totalDegree hm'
  rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl), Finsupp.sum_single_index (by rfl)] at hs
  change (pderiv i p).totalDegree=m.sum (fun _ e => e) at hmax
  rw [hmax]; omega

lemma der_bound (p : Poly) (i : Fin 2) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv i p=0
  · simp [h]
  · exact (derivative_drop p i h).le

lemma var_der_bound (p : Poly) (i : Fin 2) : (X i*pderiv i p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv i p=0
  · simp [h]
  · have := totalDegree_mul (X i) (pderiv i p); rw [totalDegree_X] at this
    have := derivative_drop p i h; omega

lemma degree_W (p : Poly) : (W p).totalDegree ≤ p.totalDegree :=
  (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le le_rfl (var_der_bound p 0))) (var_der_bound p 1))

lemma degree_eqn (p : Poly) (i : Fin 2) (u : ℝ) :
    (pderiv i p + C u*W p).totalDegree ≤ p.totalDegree := by
  apply (totalDegree_add ..).trans (max_le (der_bound p i) ?_)
  exact (totalDegree_mul ..).trans (by simpa using degree_W p)

/-- Modulo a divisor not dividing the slope, an affine family vanishes for at most
one scalar. This includes `f=0` to exclude parameters giving the zero polynomial. -/
lemma finite_bad (f a b : Poly) (h : ¬f∣b) : {u : ℝ | f∣a+C u*b}.Finite := by
  apply Set.Subsingleton.finite
  intro u hu v hv
  by_contra! huv
  have ht := dvd_sub hu hv
  change f∣(a+C u*b)-(a+C v*b) at ht
  have eq : (a+C u*b)-(a+C v*b) = C (u-v)*b := by rw [map_sub]; ring
  rw [eq] at ht
  have U := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huv)).map (C : ℝ→+*Poly))
  exact h (U.dvd_mul_left.mp ht)

lemma strip (a b H : Poly) (hn : H≠0) : ∃ F : Poly, F∣H ∧
    (∀x : Pt, eval x b≠0 → eval x H=0 → eval x F=0) ∧
    {v : ℝ | ¬IsRelPrime F (a+C v*b)}.Finite := by
  classical
  induction H using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ H hu => exact ⟨H,dvd_rfl,fun _ _ => id,Set.finite_empty.subset (by simp [hu.isRelPrime_left])⟩
  | h₃ H r hH hr ih =>
    obtain ⟨F,dF,hF,hbad⟩ := ih hH
    by_cases hb : r∣b
    · refine ⟨F,dF.trans (dvd_mul_left ..),?_,hbad⟩
      intro x hx hz
      have hne : eval x r≠0 := by
        apply mt _ hx; intro h0; obtain ⟨s,rfl⟩ := hb; simp [h0]
      exact hF x hx ((mul_eq_zero.mp ((map_mul (eval x) _ _).symm.trans hz)).resolve_left hne)
    · refine ⟨r*F,mul_dvd_mul_left _ dF,?_,?_⟩
      · intro x hx hz
        rw [map_mul] at hz ⊢; rcases mul_eq_zero.mp hz with h|h <;> simp [h,hF x hx]
      · apply ((finite_bad r a b hb).union hbad).subset
        intro u hu; change r∣a+C u*b ∨ ¬ IsRelPrime F (a+C u*b)
        by_contra! g
        exact hu ((hr.irreducible.isRelPrime_iff_not_dvd.mpr g.1).mul_left g.2)

lemma tilt_d0 (u v : ℝ) : pderiv 0 (tilt u v)=C u := by
  simp [tilt,show (1:Fin 2)≠0 by decide]
lemma tilt_d1 (u v : ℝ) : pderiv 1 (tilt u v)=C v := by
  simp [tilt,show (0:Fin 2)≠1 by decide]

lemma crit (p : Poly) (x : Pt) (hP : eval x p≠0) (u v : ℝ)
    (h : ∀i : Fin 2, eval x (pderiv i (p*tilt u v))=0) :
    eval x (W p)≠0 ∧ eval x (pderiv 0 p+C u*W p)=0 ∧ eval x (pderiv 1 p+C v*W p)=0 := by
  have h₀ := h 0; have h₁ := h 1
  rw [pderiv_mul,tilt_d0,map_add,map_mul,map_mul,eval_C] at h₀
  rw [pderiv_mul,tilt_d1,map_add,map_mul,map_mul,eval_C] at h₁
  have rel : eval x (tilt u v)*eval x (W p)=eval x p := by
    unfold W; simp only [map_add,map_mul,eval_X]; unfold tilt at h₀ h₁ ⊢
    simp only [map_add,map_one,map_mul,eval_X,eval_C] at h₀ h₁ ⊢
    linear_combination x 0*h₀+x 1*h₁
  have ne := hP ∘ rel.symm.trans
  have nz : eval x (tilt u v) ≠ 0 := left_ne_zero_of_mul ne
  refine ⟨right_ne_zero_of_mul ne,?_,?_⟩ <;> simp only [map_add,map_mul,eval_C]
  · apply (mul_eq_zero.mp (show eval x (tilt u v)*(eval x (pderiv 0 p)+u*eval x (W p))=0 by linear_combination h₀+u*rel)).resolve_left nz
  · apply (mul_eq_zero.mp (show eval x (tilt u v)*(eval x (pderiv 1 p)+v*eval x (W p))=0 by linear_combination h₁+v*rel)).resolve_left nz

/-- Both tests have degree at most the UNtilted degree. Every critical point at which
`p` is nonzero is a common zero; no nonsingularity, real-root count or proper topology
assumptions enter the algebraic conclusion. -/
theorem full (p : Poly) {ε : ℝ} (hε : 0 < ε) : ∃ u ∈ Set.Ioo 0 ε, ∃ v ∈ Set.Ioo 0 ε,
    ∃ H J : Poly, H≠0 ∧ J≠0 ∧ IsRelPrime H J ∧ H.totalDegree ≤ p.totalDegree ∧ J.totalDegree ≤ p.totalDegree ∧
    ∀x : Pt, eval x p≠0 → (∀i : Fin 2, eval x (pderiv i (p*tilt u v))=0) → eval x H=0 ∧ eval x J=0 := by
  classical
  by_cases hz : W p=0
  · obtain ⟨u,hu⟩ := Set.nonempty_Ioo.mpr hε
    refine ⟨u,hu,u,hu,1,1,one_ne_zero,one_ne_zero,isUnit_one.isRelPrime_left,by simp,by simp,?_⟩
    intro x hx h; exact ((crit p x hx u u h).1 (by simp [hz])).elim
  have hb : ¬ (0 : Poly)∣W p := by simpa using hz
  obtain ⟨u,hu,hsu⟩ := ((Set.Ioo_infinite hε).sdiff (finite_bad 0 (pderiv 0 p) _ hb)).nonempty
  let H := pderiv 0 p+C u*W p
  have Hn : H≠0 := by simpa only [Set.mem_ofPred_eq,zero_dvd_iff] using hsu
  obtain ⟨F,hF,hCrit,B⟩ := strip (pderiv 1 p) (W p) H Hn
  obtain ⟨v,hv,hsv⟩ := ((Set.Ioo_infinite hε).sdiff ((finite_bad 0 (pderiv 1 p) _ hb).union B)).nonempty
  have v1 := mt Or.inl hsv; have v2 := mt Or.inr hsv
  simp only [Set.mem_ofPred_eq,zero_dvd_iff,not_not] at v1 v2
  refine ⟨u,hu,v,hv,F,_,?_,v1,v2,(totalDegree_le_of_dvd_of_isDomain hF Hn).trans (degree_eqn p 0 u),degree_eqn p 1 v,?_⟩
  · rintro rfl; exact Hn (zero_dvd_iff.mp hF)
  · intro x hp hc
    obtain ⟨w,h1,h2⟩ := crit p x hp u v hc
    exact ⟨hCrit _ w h1,h2⟩


/-- In characteristic zero a nonconstant absolutely univariate or multivariate polynomial
has at least one nonzero partial. Only irreducibility/nonunit is needed to force nonconstant. -/
lemma irred_partial (f : Poly) (hf : Irreducible f) : ∃i, ¬ f∣pderiv i f := by
  by_contra! h
  have all0 (i : Fin 2) : pderiv i f=0 := by
    by_contra hn
    exact (derivative_drop f i hn).not_ge (totalDegree_le_of_dvd_of_isDomain (h i) hn)
  have deg : f.totalDegree=0 := by
    apply (totalDegree_eq_zero_iff _ _).mpr
    intro m hm i; by_contra! hi
    have eq := coeff_pderiv (i:=i) f (m-Finsupp.single i 1)
    rw [all0,coeff_zero,Finsupp.sub_add_single_one_cancel hi] at eq
    exact mul_ne_zero (mem_support_iff.mp hm) (by positivity) eq.symm
  have fc := totalDegree_eq_zero_iff_eq_C.mp deg
  have cn : coeff 0 f ≠ 0 := by
    intro h; exact hf.ne_zero (fc.trans (by simp [h]))
  exact hf.not_isUnit (fc ▸ (isUnit_iff_ne_zero.mpr cn).map (C : ℝ→+*Poly))

/-- Pick arbitrarily small independent parameters avoiding a nontrivial affine
family modulo `f`. The target divisor here need not be prime. -/
lemma choose_two (f A B D : Poly) (h : ¬(f∣A ∧ f∣B ∧ f∣D)) {ε : ℝ} (he : 0 < ε) :
    ∃u∈Set.Ioo 0 ε, ∃v∈Set.Ioo 0 ε, ¬f∣A+C u*B+C v*D := by
  classical
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr he
  by_cases hB : f∣B
  · by_cases hD : f∣D
    · refine ⟨t,ht,t,ht,fun bad => h ⟨?_ ,hB,hD⟩⟩
      exact (dvd_add_left (hB.mul_left _)).mp ((dvd_add_left (hD.mul_left _)).mp bad)
    · obtain ⟨v,hv,hvd⟩ := ((Set.Ioo_infinite he).sdiff (finite_bad f (A+C t*B) D hD)).nonempty
      exact ⟨t,ht,v,hv,hvd⟩
  · obtain ⟨u,hu,hud⟩ := ((Set.Ioo_infinite he).sdiff (finite_bad f (A+C t*D) B hB)).nonempty
    refine ⟨u,hu,t,ht,fun hb => hud ?_⟩
    change f∣A+C t*D+C u*B; rw [add_right_comm]; exact hb

def cross (p f : Poly) := pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f

lemma cross_linear (p f : Poly) (u v : ℝ) :
    cross (p*tilt u v) f = cross p f + C u*(X 0*cross p f+p*pderiv 1 f) + C v*(X 1*cross p f-p*pderiv 0 f) := by
  unfold cross; rw [pderiv_mul,pderiv_mul,tilt_d0,tilt_d1]; unfold tilt; ring

lemma gradient_tilt_deg (p : Poly) (u v : ℝ) (i : Fin 2) :
    (pderiv i (p*tilt u v)).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv i (p*tilt u v)=0
  · simp [h]
  · have bnd (t : ℝ) (i : Fin 2) : ((C t*X i:Poly)).totalDegree≤1 := by simpa using totalDegree_mul (C t : Poly) (X i)
    have hl : (tilt u v).totalDegree≤1 := (totalDegree_add ..).trans
      (max_le ((totalDegree_add ..).trans (max_le (by simp) (bnd ..))) (bnd ..))
    have h' := totalDegree_mul p (tilt u v); have := derivative_drop _ _ h; omega

lemma cross_deg (p f : Poly) (u v : ℝ) : (cross (p*tilt u v) f).totalDegree ≤ p.totalDegree+f.totalDegree := by
  unfold cross
  apply (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_))
  all_goals exact add_le_add (gradient_tilt_deg ..) (der_bound ..)

/-- The single tangential derivative on an irreducible curve can be made coprime to
that curve. This includes singular isolated smooth-locus limits without extra genericity
assumptions on `p` or restrictions on the type of irreducible plane curve. -/
theorem curve (p f : Poly) (hf : Irreducible f) (hp : ¬f∣p) {ε : ℝ} (hε : 0 < ε) :
    ∃u∈Set.Ioo 0 ε, ∃v∈Set.Ioo 0 ε, cross (p*tilt u v) f ≠ 0 ∧
      IsRelPrime f (cross (p*tilt u v) f) ∧ (cross (p*tilt u v) f).totalDegree≤p.totalDegree+f.totalDegree := by
  obtain ⟨i,hnd⟩ := irred_partial f hf
  have neq : ¬(f∣cross p f ∧ f∣X 0*cross p f+p*pderiv 1 f ∧ f∣X 1*cross p f-p*pderiv 0 f) := by
    rintro ⟨h0,h1,h2⟩
    have hy : f∣p*pderiv 1 f := (dvd_add_right (h0.mul_left _)).mp h1
    have hx : f∣p*pderiv 0 f := (dvd_sub_right (h0.mul_left _)).mp h2
    have y := (hf.prime.dvd_mul.mp hy).resolve_left hp
    have x := (hf.prime.dvd_mul.mp hx).resolve_left hp
    fin_cases i
    · exact hnd x
    · exact hnd y
  obtain ⟨u,hu,v,hv,hn⟩ := choose_two _ _ _ _ neq hε
  rw [←cross_linear] at hn
  exact ⟨u,hu,v,hv,fun hz => hn (hz ▸ dvd_zero _),hf.isRelPrime_iff_not_dvd.mpr hn,cross_deg ..⟩

end Erdos104.TiltCuts
