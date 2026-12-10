import Submission.PolarSecant

/-! # Intersections in opposite valuative boxes

Two split unit circles give a quadratic equation for either abscissa. Over an
algebraically closed valued field, distinct sizes of its constant and squared
linear terms single out exactly one local branch. -/

namespace Erdos104.PolarIntersection

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

private theorem quad_sol [IsAlgClosed F] (d t : F) : ∃ u : F, u*(u-d)=t := by
  open Polynomial in
    let p : F[X] := X^2-C d*X-C t
    have hp : p.natDegree = 2 := by dsimp [p]; compute_degree!
    have hr : p.degree ≠ 0 := by
      intro hz
      have hm : p.natDegree=0 := by simp [Polynomial.natDegree,hz]
      omega
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hr
    refine ⟨x, ?_⟩
    simp only [Polynomial.IsRoot,p,eval_sub,eval_mul,eval_X,eval_pow,eval_C] at hx
    linear_combination hx

/-- A quadratic and its reflected root cannot both be close to the first
 pivot. This requires no rank-one or completeness hypothesis on the value group. -/
theorem near_root [IsAlgClosed F] (d t : F) (h : v t<(v d)^2) :
    ∃! u : F, u*(u-d)=t ∧ v u<v d := by
  obtain ⟨s,hs⟩ := quad_sol d t
  have hprod : v s * v (d-s) < v d * v d := by
    rw [v.map_sub_swap d s,←v.map_mul,hs,←pow_two]
    exact h
  have hex : ∃ u : F, u*(u-d)=t ∧ v u<v d := by
    by_cases h1 : v s<v d
    · exact ⟨s,hs,h1⟩
    · have h2 : v (d-s)<v d := by
        by_contra! h2
        exact hprod.not_ge (mul_le_mul' (le_of_not_gt h1) h2)
      refine ⟨d-s,?_,h2⟩
      linear_combination hs
  obtain ⟨u,hu,htu⟩ := hex
  refine ⟨u,⟨hu,htu⟩,?_⟩
  rintro s ⟨hs,hts⟩
  have hp : (s-u)*(s+u-d)=0 := by linear_combination hs-hu
  rcases mul_eq_zero.mp hp with hsame|hd
  · exact sub_eq_zero.mp hsame
  · have : v (s+u) < v d := (map_add_le_max v s u).trans_lt (max_lt hts htu)
    rw [sub_eq_zero.mp hd] at this
    exact (lt_irrefl _ this).elim

/-- A site `a` hits a split-center position `p`. -/
def Hit (a p : F×F) : Prop := (a.1-p.1)*(a.2-p.2)=1

private theorem root_of_hit {a c p : F×F} (ha : Hit a p) (hc : Hit c p) :
    (p.1-a.1)*(p.1-c.1)*(a.2-c.2)=c.1-a.1 := by
  unfold Hit at *
  linear_combination (c.1-p.1)*ha - (a.1-p.1)*hc

/-- If the product of the two intersite coordinate differences has size
 greater than one, there is a unique intersection near the first site's
 abscissa (and hence near the second site's ordinate). -/
theorem unique_branch [IsAlgClosed F] (a c : F×F)
    (hgap : 1 < v (c.1-a.1) * v (a.2-c.2)) :
    ∃! p : F×F, Hit a p ∧ Hit c p ∧ v (p.1-a.1) < v (c.1-a.1) := by
  let d := c.1-a.1
  let e := a.2-c.2
  change 1 < v d * v e at hgap
  have hd : d≠0 := fun h ↦ by simp [h] at hgap
  have he : e≠0 := fun h ↦ by simp [h] at hgap
  have hvt : v (d/e) < (v d)^2 := by
    rw [v.map_div,pow_two]
    apply (div_lt_iff₀ (v.pos_iff.mpr he)).mpr
    simpa [mul_assoc] using mul_lt_mul_of_pos_left hgap (v.pos_iff.mpr hd)
  obtain ⟨u,⟨hu,hus⟩,huniq⟩ := near_root v d (d/e) hvt
  let x := a.1+u
  have ux : x-a.1=u := by simp [x]
  have hdc : c.1≠x := fun hx ↦ hus.ne (by rw [←ux,←hx])
  let y := c.2 - (c.1-x)⁻¹
  have hprod : (x-a.1)*(x-c.1)*e=d := by
    convert (eq_div_iff he).mp hu using 1; dsimp [x,d]; ring
  have hca : Hit c (x,y) := by
    change (c.1-x)*(c.2-(c.2-(c.1-x)⁻¹))=1
    simp [sub_ne_zero.mpr hdc]
  have haa : Hit a (x,y) := by
    change (a.1-x)*(a.2-(c.2-(c.1-x)⁻¹))=1
    field_simp [sub_ne_zero.mpr hdc]
    dsimp [d,e] at hprod
    linear_combination hprod
  refine ⟨(x,y),⟨haa,hca,by change v (x-a.1)<v d; rwa [ux]⟩,?_⟩
  intro p hp
  rcases hp with ⟨pa,pc,pnear⟩
  have proot : (p.1-a.1)*(p.1-a.1-d)=d/e := by
    apply (eq_div_iff he).mpr; dsimp [d,e]
    convert root_of_hit pa pc using 1; ring
  have px : p.1=x := by
    have := huniq (p.1-a.1) ⟨proot,pnear⟩
    dsimp [x]; linear_combination this
  refine Prod.ext px ?_
  change (c.1-p.1)*(c.2-p.2)=1 at pc
  rw [px] at pc
  have hpc : c.2-p.2 = 1/(c.1-x) := (eq_div_iff (sub_ne_zero.mpr hdc)).mpr (by rwa [mul_comm])
  change p.2 = c.2-(c.1-x)⁻¹
  rw [one_div] at hpc
  linear_combination -hpc

theorem ultra (x y z : F) : v (x-z) ≤ max (v (x-y)) (v (y-z)) := by
  simpa only [sub_add_sub_cancel] using map_add_le_max v (x-y) (y-z)

theorem shell (s x y : F) (h : v (x-y)<v (s-x)) : v (s-y)=v (s-x) := by
  simpa only [sub_add_sub_cancel] using v.map_add_eq_of_lt_left (x:=s-x) (y:=x-y) h

/-- Size control for two opposite ultrametric contractions between coordinate
 windows. No division, linear order of values only. -/
theorem opposite_bounds {L M dx dy u w : Γ} (h : L*M<1)
    (hu : u≤L*max w dy) (hw : w≤M*max u dx) :
    u ≤ max (L*dy) (L*M*dx) ∧ w ≤ max (M*dx) (M*L*dy) := by
  have aux {L M dx dy u w : Γ} (h : L*M<1) (hu : u≤L*max w dy) (hw : w≤M*max u dx) :
      u ≤ max (L*dy) (L*M*dx) := by
    by_contra! hyp
    have u0 : 0<u := zero_le.trans_lt hyp
    have h1 : L*dy<u := (le_max_left ..).trans_lt hyp
    have h2 : L*M*dx<u := (le_max_right ..).trans_lt hyp
    have h3 : L*M*u<u := by simpa only [one_mul] using mul_lt_mul_of_pos_right h u0
    have hlw : L*w<u := calc
      L*w ≤ L*(M*max u dx) := by gcongr
      _ = max (L*M*u) (L*M*dx) := by simp only [←mul_assoc,mul_max]
      _ < u := max_lt h3 h2
    rw [mul_max] at hu
    exact hu.not_gt (max_lt hlw h1)
  exact ⟨aux h hu hw,aux (by simpa only [mul_comm M L] using h) hw hu⟩

private theorem inv_eq {a b : F} (h : a*b=1) : a=b⁻¹ := by
  have hb : b≠0 := right_ne_zero_of_mul_eq_one h
  apply (eq_div_iff hb).2 at h
  simpa using h

/-- A secant along either orientation of a unit circle, in the ambient value group. -/
theorem hit_secant_x {a p q : F×F} (hp : Hit a p) (hq : Hit a q) :
    v (p.1-q.1) = v (p.2-q.2) / (v (a.2-p.2)*v (a.2-q.2)) := by
  have pe : p.1 = PolarSecant.graph a.2 a.1 p.2 := by
    unfold PolarSecant.graph; linear_combination -(inv_eq hp)
  have qe : q.1 = PolarSecant.graph a.2 a.1 q.2 := by
    unfold PolarSecant.graph; linear_combination -(inv_eq hq)
  have pm := sub_ne_zero.mp (right_ne_zero_of_mul_eq_one hp)
  have qm := sub_ne_zero.mp (right_ne_zero_of_mul_eq_one hq)
  rw [pe,qe,PolarSecant.graph_difference _ _ _ _ pm qm,v.map_div,v.map_mul,v.map_sub_swap q.2 p.2]

theorem hit_secant_y {a p q : F×F} (hp : Hit a p) (hq : Hit a q) :
    v (p.2-q.2) = v (p.1-q.1) / (v (a.1-p.1)*v (a.1-q.1)) :=
  hit_secant_x v (a:=(a.2,a.1)) (p:=(p.2,p.1)) (q:=(q.2,q.1))
    (by dsimp [Hit] at hp ⊢; rwa [mul_comm]) (by dsimp [Hit] at hq ⊢; rwa [mul_comm])

/-- The unique near branch is also near the opposite ordinate, and the other
 two spoke magnitudes are exactly the corresponding pivot distances. -/
theorem branch_norms {a c p : F×F} (hc : Hit c p) (hnear : v (p.1-a.1)<v (c.1-a.1))
    (hgap : 1<v (c.1-a.1)*v (a.2-c.2)) :
    v (c.1-p.1)=v (c.1-a.1) ∧ v (p.2-c.2)<v (a.2-c.2) ∧ v (a.2-p.2)=v (a.2-c.2) := by
  have hs := shell v c.1 a.1 p.1 (by rwa [v.map_sub_swap a.1 p.1])
  have hq : 0<v (c.1-a.1) := zero_le.lt_of_ne (by intro hz; rw [←hz,zero_mul] at hgap; exact hgap.not_ge zero_le)
  have hvc : v (p.2-c.2) < v (a.2-c.2) := by
    have hcy : c.2-p.2 = (c.1-p.1)⁻¹ := inv_eq (by simpa [Hit,mul_comm] using hc : (c.2-p.2)*(c.1-p.1)=1)
    rw [v.map_sub_swap p.2 c.2,hcy,v.map_inv,hs,←one_div]
    exact (div_lt_iff₀ hq).mpr (by simpa only [mul_comm (v (a.2-c.2))] using hgap)
  exact ⟨hs,hvc,shell v a.2 c.2 p.2 (by rwa [v.map_sub_swap c.2 p.2])⟩

/-- A candidate satisfying two opposite secant estimates stays close in the
 first coordinate to the first sample, and in the second to the other. This
 also applies after nonlinear shears, whenever the two estimates hold. -/
theorem capture_bounds {p qA qC : F×F} {L M : Γ} (hLM : L*M<1)
    (hA : v (p.1-qA.1) ≤ L*v (p.2-qA.2)) (hC : v (p.2-qC.2) ≤ M*v (p.1-qC.1)) :
    v (p.1-qA.1) ≤ max (L*v (qA.2-qC.2)) (L*M*v (qA.1-qC.1)) ∧
    v (p.2-qC.2) ≤ max (M*v (qA.1-qC.1)) (M*L*v (qA.2-qC.2)) := by
  apply opposite_bounds hLM
  · apply hA.trans
    gcongr
    rw [v.map_sub_swap qA.2 qC.2]; exact ultra v p.2 qC.2 qA.2
  · apply hC.trans
    gcongr
    exact ultra v p.1 qA.1 qC.1

/-- The residual branch, selected using only the two sites, realizes two
 opposite secant estimates against *all* respective test points in their
 active ranges. The test points are independent. -/
theorem unique_transverse_branch [IsAlgClosed F] (a c : F×F)
    (hgap : 1<v (c.1-a.1)*v (a.2-c.2)) :
    ∃! p : F×F, Hit a p ∧ Hit c p ∧ v (p.1-a.1)<v (c.1-a.1) ∧
      (∀ q : F×F, Hit a q → v (q.2-c.2)<v (a.2-c.2) →
        v (p.1-q.1) = (v (a.2-c.2)^2)⁻¹*v (p.2-q.2)) ∧
      (∀ q : F×F, Hit c q → v (q.1-a.1)<v (c.1-a.1) →
        v (p.2-q.2) = (v (c.1-a.1)^2)⁻¹*v (p.1-q.1)) := by
  obtain ⟨p,⟨ha,hc,hn⟩,huniq⟩ := unique_branch v a c hgap
  obtain ⟨hcx,-,hay⟩ := branch_norms v hc hn hgap
  refine ⟨p,⟨ha,hc,hn,?_,?_⟩,fun q hq ↦ huniq q ⟨hq.1,hq.2.1,hq.2.2.1⟩⟩
  · intro q hqa hq
    have hqy := shell v a.2 c.2 q.2 (by rwa [v.map_sub_swap c.2 q.2])
    rw [hit_secant_x v ha hqa,hay,hqy,pow_two,div_eq_mul_inv,mul_comm]
  · intro q hqc hq
    have hqx := shell v c.1 a.1 q.1 (by rwa [v.map_sub_swap a.1 q.1])
    rw [hit_secant_y v hc hqc,hcx,hqx,pow_two,div_eq_mul_inv,mul_comm]

/-- A unique slot (depending only on the two sites) satisfies these simultaneous
 *strict* coordinate accuracies for every eligible pair of query samples and
 every box they inhabit, including arbitrarily many nested or varying boxes. -/
theorem star_windows [IsAlgClosed F] (a c : F×F) (hgap : 1<v (c.1-a.1)*v (a.2-c.2)) :
    ∃ p : F×F, Hit a p ∧ Hit c p ∧ v (p.1-a.1)<v (c.1-a.1) ∧
      (∀ q, Hit a q → Hit c q → v (q.1-a.1)<v (c.1-a.1) → q=p) ∧
      ∀ (qA qC : F×F) (D H : Γ), Hit a qA → Hit c qC →
        v (qA.2-c.2)<v (a.2-c.2) → v (qC.1-a.1)<v (c.1-a.1) →
        v (qA.1-qC.1)≤D → v (qA.2-qC.2)≤H →
        H/(v (a.2-c.2)^2)<D → D/(v (c.1-a.1)^2)<H →
        v (p.1-qA.1)<D ∧ v (p.2-qC.2)<H := by
  obtain ⟨p,⟨hpA,hpC,hn,hpx,hpy⟩,-⟩ := unique_transverse_branch v a c hgap
  refine ⟨p,hpA,hpC,hn,?_,?_⟩
  · intro q hqa hqc hqn
    obtain ⟨s,-,hs⟩ := unique_branch v a c hgap
    exact (hs q ⟨hqa,hqc,hqn⟩).trans (hs p ⟨hpA,hpC,hn⟩).symm
  · intro qA qC D H hA hC hqa hqc hD hH hDX hHY
    let L := (v (a.2-c.2)^2)⁻¹
    let M := (v (c.1-a.1)^2)⁻¹
    have hLM : L*M<1 := by
      simpa only [L,M,mul_pow,mul_inv_rev] using inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgap (n:=2) (by decide))
    have hcap := capture_bounds v hLM (hpx qA hA hqa).le (hpy qC hC hqc).le
    have h1 : L*H < D := by simpa only [L,div_eq_mul_inv,mul_comm] using hDX
    have h2 : M*D < H := by simpa only [M,div_eq_mul_inv,mul_comm] using hHY
    have d0 : 0<D := zero_le.trans_lt h1
    have h0 : 0<H := zero_le.trans_lt h2
    refine ⟨hcap.1.trans_lt (max_lt ?_ ?_),hcap.2.trans_lt (max_lt ?_ ?_)⟩
    · exact lt_of_le_of_lt (by gcongr) h1
    · exact lt_of_le_of_lt (by gcongr) (show L*M*D<D from (mul_lt_mul_of_pos_right hLM d0).trans_eq (one_mul D))
    · exact lt_of_le_of_lt (by gcongr) h2
    · rw [mul_comm M L]
      exact lt_of_le_of_lt (by gcongr) (show L*M*H<H from (mul_lt_mul_of_pos_right hLM h0).trans_eq (one_mul H))

/-- For open windows strict membership of the two witnesses suffices; the
 maps may send the radii themselves to the boundary. The width condition
 rules out the other (far abscissa) branch. -/
theorem open_window_intersection [IsAlgClosed F] (a c qA qC : F×F) (D H : Γ)
    (hgap : 1<v (c.1-a.1)*v (a.2-c.2)) (hA : Hit a qA) (hC : Hit c qC)
    (hqa : v (qA.2-c.2)<v (a.2-c.2)) (hqc : v (qC.1-a.1)<v (c.1-a.1))
    (hx : v (qA.1-qC.1)<D) (hy : v (qA.2-qC.2)<H) (hD : D≤v (c.1-a.1))
    (hDX : H/(v (a.2-c.2)^2)≤D) (hHY : D/(v (c.1-a.1)^2)≤H) :
    ∃! p : F×F, Hit a p ∧ Hit c p ∧ v (p.1-qA.1)<D ∧ v (p.2-qC.2)<H := by
  let L := (v (a.2-c.2)^2)⁻¹
  let M := (v (c.1-a.1)^2)⁻¹
  have d0 : 0<D := zero_le.trans_lt hx
  have h0 : 0<H := zero_le.trans_lt hy
  have q0 : 0<v (c.1-a.1) := d0.trans_le hD
  have p0 : 0<v (a.2-c.2) := by
    by_contra! h
    rw [le_antisymm h zero_le,mul_zero] at hgap
    exact hgap.not_ge zero_le
  have l0 : 0<L := inv_pos.mpr (pow_pos p0 2)
  have m0 : 0<M := inv_pos.mpr (pow_pos q0 2)
  have hLM : L*M<1 := by
    simpa only [L,M,mul_pow,mul_inv_rev] using inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgap (n:=2) (by decide))
  have h1 : L*H ≤ D := by simpa only [L,div_eq_mul_inv,mul_comm] using hDX
  have h2 : M*D ≤ H := by simpa only [M,div_eq_mul_inv,mul_comm] using hHY
  obtain ⟨p,⟨hpA,hpC,hn,hpx,hpy⟩,-⟩ := unique_transverse_branch v a c hgap
  have hcap := capture_bounds v hLM (hpx qA hA hqa).le (hpy qC hC hqc).le
  have hdy : L*v (qA.2-qC.2)<D := (mul_lt_mul_of_pos_left hy l0).trans_le h1
  have hdx : M*v (qA.1-qC.1)<H := (mul_lt_mul_of_pos_left hx m0).trans_le h2
  refine ⟨p,⟨hpA,hpC,hcap.1.trans_lt (max_lt hdy ?_),hcap.2.trans_lt (max_lt hdx ?_)⟩,?_⟩
  · rw [mul_assoc]; exact (mul_lt_mul_of_pos_left hdx l0).trans_le h1
  · rw [mul_assoc]; exact (mul_lt_mul_of_pos_left hdy m0).trans_le h2
  · rintro q ⟨hqa',hqc',hx',-⟩
    have hay : v (a.2-qA.2)=v (a.2-c.2) := shell v a.2 c.2 qA.2 (by rwa [v.map_sub_swap c.2 qA.2])
    have hax : v (qA.1-a.1)<v (c.1-a.1) := by
      rw [v.map_sub_swap qA.1 a.1,inv_eq hA,v.map_inv,hay,←one_div]
      exact (div_lt_iff₀ p0).mpr hgap
    have hnear := (ultra v q.1 qA.1 a.1).trans_lt (max_lt (hx'.trans_le hD) hax)
    obtain ⟨s,-,hs⟩ := unique_branch v a c hgap
    exact (hs q ⟨hqa',hqc',hnear⟩).trans (hs p ⟨hpA,hpC,hn⟩).symm

end Erdos104.PolarIntersection
