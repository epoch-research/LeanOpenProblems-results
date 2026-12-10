import FormalConjecturesUtil
/-! Elementary two-dimensional integral-point decomposition at smooth reductions modulo primes.
A residue class at a nonsingular point of a plane curve has every triangle divisible by `p³`.
Within a small enough box it lies on an actual affine line; polynomial roots over `ℚ[X]` then
count both the genuinely contained lines and the isolated points on the other candidate lines. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Curve17
open Polynomial Finset
open scoped Polynomial
noncomputable section
abbrev Bi (R : Type*) [Semiring R] := Polynomial (Polynomial R)
abbrev Pt := ℤ × ℤ

def dx (F : Bi ℤ) (x y : ℤ) := ((F.eval (C y)).derivative).eval x

def area (a b c : Pt) : ℤ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

/-- Integral two-variable first-order Taylor development; no denominators. -/
theorem taylor2 (F : Bi ℤ) (x y t u v : ℤ) : ∃ h : ℤ,
    F.evalEval (x+t*u) (y+t*v) = F.evalEval x y + t*(dx F x y*u + F.derivative.evalEval x y*v) + t^2*h := by
  obtain ⟨a,ha⟩ := (F.eval (C y)).exists_mul_sq_add_linear_part_eq_eval_add x (t*u)
  obtain ⟨b,hb⟩ := (F.derivative.eval (C y)).exists_mul_sq_add_linear_part_eq_eval_add x (t*u)
  obtain ⟨c,hc⟩ := (F.map (evalRingHom (x+t*u))).exists_mul_sq_add_linear_part_eq_eval_add y (t*v)
  simp only [derivative_map,map_evalRingHom_eval] at hc
  change _ + dx F x y*(t*u) + F.evalEval x y = F.evalEval (x+t*u) y at ha
  change _ + _ + F.derivative.evalEval x y = F.derivative.evalEval (x+t*u) y at hb
  refine ⟨a*u^2+c*v^2 + ((F.derivative.eval (C y)).derivative.eval x + b*(t*u))*u*v,?_⟩
  rw [←hc,←ha,←hb]; ring

private lemma tangent_dvd {F : Bi ℤ} {s t q u v : ℤ} (hq : q ≠ 0)
    (h : F.evalEval s t=0) (h' : F.evalEval (s+q*u) (t+q*v)=0) :
    q ∣ dx F s t*u+F.derivative.evalEval s t*v := by
  obtain ⟨z,hz⟩ := taylor2 F s t q u v
  rw [h,h',zero_add] at hz
  have he : q*(dx F s t*u+F.derivative.evalEval s t*v+q*z)=0 := by linear_combination -hz
  exact ⟨-z,by linarith [(mul_eq_zero.mp he).resolve_left hq]⟩

/-- The sharp power `q³`, not just the `q²` given by equal residues. -/
theorem cube_dvd_area {F : Bi ℤ} {q : ℕ} (hp:q.Prime) {a b c : Pt}
    (za:F.evalEval a.1 a.2=0) (zb:F.evalEval b.1 b.2=0) (zc:F.evalEval c.1 c.2=0)
    (ha:¬(q:ℤ)∣F.derivative.evalEval a.1 a.2)
    (xab:(q:ℤ)∣b.1-a.1) (yab:(q:ℤ)∣b.2-a.2) (xac:(q:ℤ)∣c.1-a.1) (yac:(q:ℤ)∣c.2-a.2) :
    (q:ℤ)^3 ∣ area a b c := by
  obtain ⟨u,hu⟩:=xab; obtain ⟨v,hv⟩:=yab
  obtain ⟨U,hU⟩:=xac; obtain ⟨V,hV⟩:=yac
  have q0 : (q:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eb : F.evalEval (a.1+(q:ℤ)*u) (a.2+(q:ℤ)*v)=0 := by convert! zb using 2 <;> linarith
  have ec : F.evalEval (a.1+(q:ℤ)*U) (a.2+(q:ℤ)*V)=0 := by convert! zc using 2 <;> linarith
  obtain ⟨i,hi⟩:=tangent_dvd q0 za eb; obtain ⟨j,hj⟩:=tangent_dvd q0 za ec
  have dv : (q:ℤ) ∣ F.derivative.evalEval a.1 a.2*(u*V-v*U) :=
    ⟨u*j-U*i,by linear_combination u*hj-U*hi⟩
  obtain ⟨k,hk⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).resolve_left ha
  refine ⟨k,?_⟩
  unfold area
  rw [hu,hv,hU,hV]
  linear_combination (q:ℤ)^2*hk

lemma area_size {a b c : Pt} {N : ℕ} (h : ∀ p ∈ ({a,b,c}:Finset Pt), p.1.natAbs≤N ∧ p.2.natAbs≤N) :
    (area a b c).natAbs ≤ 8*N^2 := by
  have ha:=h a (by simp); have hb:=h b (by simp); have hc:=h c (by simp)
  have b1 : (b.1-a.1).natAbs ≤ 2*N := (Int.natAbs_sub_le ..).trans (by omega)
  have b2 : (b.2-a.2).natAbs ≤ 2*N := (Int.natAbs_sub_le ..).trans (by omega)
  have c1 : (c.1-a.1).natAbs ≤ 2*N := (Int.natAbs_sub_le ..).trans (by omega)
  have c2 : (c.2-a.2).natAbs ≤ 2*N := (Int.natAbs_sub_le ..).trans (by omega)
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  calc _ ≤ (2*N)*(2*N)+(2*N)*(2*N) := by gcongr
       _ = _ := by ring

abbrev red (R : Type*) [CommRing R] (F : Bi ℤ) : Bi R := F.map (mapRingHom (Int.castRingHom R))
private lemma red_ev (R : Type*) [CommRing R] (F:Bi ℤ) (x y:ℤ) :
    (red R F).evalEval (x:R) (y:R) = ((F.evalEval x y:ℤ):R) :=
  map_mapRingHom_evalEval (Int.castRingHom R) F x y

def lines (F : Bi ℤ) : Finset ℚ[X] := (red ℚ F).roots.toFinset.filter (fun l=>l.natDegree≤1)

theorem card_lines (F : Bi ℤ) : (lines F).card ≤ F.natDegree :=
  card_filter_le .. |>.trans <| Multiset.toFinset_card_le _ |>.trans <| (card_roots' _).trans natDegree_map_le

private theorem eval_deg {R : Type*} [CommRing R] (F : Bi R) (l : R[X]) (hl:l.natDegree≤1)
    {D : ℕ} (hd : ∀i, (F.coeff i).natDegree ≤ D) :
    (F.eval l).natDegree ≤ D + F.natDegree := by
  rw [F.eval_eq_sum_range' (by omega : F.natDegree < F.natDegree+1) l]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi': i≤F.natDegree := by simpa using hi
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (hd i) (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left i hl : i*l.natDegree ≤ i) |>.trans hi')

private def code (q : ℕ) (s : Pt) : ZMod q × ZMod q := (s.1,s.2)

/-- The codes of the nonsingular reductions occupy at most `p·deg_Y F` cells. -/
theorem code_count (F : Bi ℤ) (S : Finset Pt) {p : ℕ} (hp:p.Prime)
    (hz : ∀a∈S,F.evalEval a.1 a.2=0) (hs : ∀a∈S,¬(p:ℤ)∣F.derivative.evalEval a.1 a.2) :
    (S.image (code p)).card ≤ F.natDegree*p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let T := S.image (code p)
  apply (card_le_mul_card_image (f:=Prod.fst) T F.natDegree ?_).trans
  · exact Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans (by simp [ZMod.card]))
  · intro u _
    let G := (red (ZMod p) F).map (evalRingHom u)
    apply (card_le_card_of_injOn (t:=G.roots.toFinset) Prod.snd ?_ ?_).trans
    · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans natDegree_map_le))
    · intro s h
      rcases mem_filter.mp h with ⟨hb,he⟩
      rcases mem_image.mp hb with ⟨a,ha,rfl⟩
      change (a.1:ZMod p)=u at he
      subst u
      have hh : (red (ZMod p) F.derivative).evalEval (a.1:ZMod p) (a.2:ZMod p) ≠ 0 := by
        rw [red_ev]
        intro he
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (F.derivative.evalEval a.1 a.2) p).mp (by simpa using he.symm)
        exact hs a ha (by simpa using this)
      apply Multiset.mem_toFinset.mpr
      apply mem_roots'.mpr
      refine ⟨?_,?_⟩
      · intro hg
        have := congrArg (fun r : (ZMod p)[X]=>r.derivative.eval (a.2:ZMod p)) hg
        apply hh
        simpa only [G,red,derivative_map,map_evalRingHom_eval,derivative_zero,eval_zero] using this
      · change G.eval (a.2:ZMod p)=0
        rw [map_evalRingHom_eval,red_ev, hz _ ha,Int.cast_zero]
    · intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he

private def throughPt (a b : Pt) : ℚ[X] := C (a.2:ℚ) +
  C (((b.2:ℚ)-a.2)/((b.1:ℚ)-a.1)) * (X-C (a.1:ℚ))

private lemma through_degree (a b : Pt) : (throughPt a b).natDegree ≤ 1 := by
  unfold throughPt; rw [natDegree_C_add]
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le

private lemma through_eval {a b c : Pt} (h : a.1≠b.1) (he:area a b c=0) :
    (throughPt a b).eval (c.1:ℚ)=(c.2:ℚ) := by
  unfold throughPt
  simp only [eval_add,eval_C,eval_sub,eval_mul,eval_X]
  have hx : (b.1:ℚ)-(a.1:ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
  have hz : ((b.1:ℚ)-a.1)*(c.2-a.2)-((b.2:ℚ)-a.2)*(c.1-a.1)=0 := by
    exact_mod_cast he
  field_simp
  linear_combination -hz

private lemma eval_on {R : Type*} [CommRing R] (F : Bi R) (l:R[X]) (x:R) :
    (F.eval l).eval x=F.evalEval x (l.eval x) := by
  change evalRingHom x (F.eval l) = _
  rw [←eval₂_at_apply,eval₂_evalRingHom]; rfl

/-- Number of off-line points with a specified good prime.  The ambiguity of sorting by
coordinate residue is harmless: only degree times the number of abscissa classes are possible,
and each such pair of residues supports one exact line. -/
theorem nonsingular_count (F:Bi ℤ) {N D p:ℕ} (hp:p.Prime) (hsz:8*N^2 < p^3)
    (hd:∀i,(F.coeff i).natDegree ≤ D) (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt → ℤ) (S:Set Pt))
    (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (hz:∀s∈S,F.evalEval s.1 s.2=0) (hs:∀s∈S,¬(p:ℤ)∣F.derivative.evalEval s.1 s.2)
    (off:∀s∈S,∀l∈lines F,l.eval (s.1:ℚ)≠(s.2:ℚ)) :
    S.card ≤ (1+D+F.natDegree)*F.natDegree*p := by
  classical
  rw [Nat.mul_assoc]
  apply (card_le_mul_card_image (f:=code p) S (1+D+F.natDegree) ?_).trans
  · exact Nat.mul_le_mul_left _ (code_count _ S hp hz hs)
  · intro r _
    let T:=S.filter (fun s=>code p s=r)
    change T.card≤_
    by_cases h:1<T.card
    case neg => omega
    case pos =>
      obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp h
      have sub : T⊆S := filter_subset ..
      let l:=throughPt a b
      have loc (c:Pt) (hc:c∈T) : l.eval (c.1:ℚ)=(c.2:ℚ) := by
        apply through_eval (fun z=>hab (hx (sub ha) (sub hb) z))
        have dv {v w:Pt} (hv:v∈T) (hw:w∈T) : (p:ℤ)∣w.1-v.1 ∧ (p:ℤ)∣w.2-v.2 := by
          have eq:= (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
          exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrArg Prod.fst eq),
                 (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (congrArg Prod.snd eq)⟩
        have d:=cube_dvd_area hp (hz _ (sub ha)) (hz _ (sub hb)) (hz _ (sub hc)) (hs _ (sub ha))
          (dv ha hb).1 (dv ha hb).2 (dv ha hc).1 (dv ha hc).2
        apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
        rw [Int.natAbs_pow,Int.natAbs_natCast]
        apply (area_size ?_).trans_lt hsz
        intro z hz'
        simp only [mem_insert, mem_singleton] at hz'
        rcases hz' with rfl|rfl|rfl <;> apply box _ (sub ‹_ ∈ T›)
      have red0 : red ℚ F ≠ 0 := by
        apply (Polynomial.map_ne_zero_iff (map_injective (Int.castRingHom ℚ) Int.cast_injective)).mpr
        rintro rfl
        simpa using hs _ (sub ha)
      have no : (red ℚ F).eval l≠0 := by
        intro h0
        have mem: l∈lines F := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots red0).mpr h0),through_degree ..⟩
        exact off _ (sub ha) l mem (loc a ha)
      let K := (red ℚ F).eval l
      apply (card_le_card_of_injOn (t:=K.roots.toFinset) (fun z:Pt=>(z.1:ℚ)) ?_ ?_).trans
      · apply (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans ?_
        have dg (i:ℕ) : ((red ℚ F).coeff i).natDegree ≤ D := by
          simp only [red,coeff_map]
          exact natDegree_map_le.trans (hd i)
        exact (eval_deg _ _ (through_degree ..) dg).trans (by have : (red ℚ F).natDegree ≤ F.natDegree := natDegree_map_le; omega)
      · intro c hc
        apply Multiset.mem_toFinset.mpr ((mem_roots no).mpr ?_)
        change ((red ℚ F).eval l).eval (c.1:ℚ)=0
        rw [eval_on,loc _ hc,red_ev,hz _ (sub hc),Int.cast_zero]
      · intro c hc d hd h
        exact hx (sub hc) (sub hd) (Int.cast_inj.mp h)

/-- All pencils needed to account for singularities of the original polynomial as well. -/
def derivs (F : Bi ℤ) (j:ℕ) : Bi ℤ := derivative^[j] F
def catalog (F : Bi ℤ) (D:ℕ) := (range D).biUnion (fun j=>lines (derivs F j))

theorem card_catalog (F : Bi ℤ) {D:ℕ} (hD: F.natDegree≤ D) : (catalog F D).card ≤ D^2 := by
  apply (card_biUnion_le).trans
  calc
    _≤∑_∈range D,D := sum_le_sum (fun i _=> (card_lines _).trans ((natDegree_iterate_derivative F i).trans (by omega)))
    _=_ := by simp [pow_two]

private lemma good_order (f : ℤ[X]) (hf : f≠0) (y:ℤ) (hy:f.eval y=0) :
    ∃ j < f.natDegree, (derivative^[j] f).eval y=0 ∧ (derivative (derivative^[j] f)).eval y≠0 := by
  classical
  let A (i:ℕ) := (derivative^[i] f).eval y ≠ 0
  have top : A f.natDegree := by
    have d0 : (derivative^[f.natDegree] f).natDegree=0 :=
      Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative f _).trans (by simp))
    unfold A; rw [eq_C_of_natDegree_eq_zero d0,eval_C,coeff_iterate_derivative]
    simpa only [zero_add,Nat.descFactorial_self,nsmul_eq_mul,coeff_natDegree] using
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (leadingCoeff_ne_zero.mpr hf) : (f.natDegree.factorial:ℤ)*f.leadingCoeff≠0)
  have he : ∃ n,A n := ⟨_,top⟩
  have yes:=Nat.find_spec he
  have le:=Nat.find_min' he top
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero (show Nat.find he≠0 by intro h; simp [A,h,hy] at yes)
  have no:=Nat.find_min he (show j<Nat.find he by omega)
  refine ⟨j,by omega,Classical.not_not.mp no,?_⟩
  simpa only [A,hj,Function.iterate_succ_apply'] using yes

lemma good_derivative {F : Bi ℤ} {x y:ℤ} (hz:F.evalEval x y=0) (hn:F.map (evalRingHom x)≠0) :
    ∃j<F.natDegree, (derivs F j).evalEval x y=0 ∧ (derivs F j).derivative.evalEval x y≠0 := by
  obtain ⟨j,hj,hz0,hn0⟩:= good_order _ hn y (by rwa [map_evalRingHom_eval])
  refine ⟨j,hj.trans_le natDegree_map_le,?_,?_⟩
  · simpa only [derivs,iterate_derivative_map,map_evalRingHom_eval] using hz0
  · simpa only [derivs,iterate_derivative_map,derivative_map,map_evalRingHom_eval] using hn0

private lemma pick_prime (Q:Finset ℕ) (hp:∀p∈Q,p.Prime) {z : ℤ} (hz : z≠0) (ht : z.natAbs < ∏p∈Q,p) :
    ∃ p∈Q, ¬(p:ℤ)∣z := by
  by_contra! h
  have hs : Q⊆z.natAbs.primeFactors := by
    intro p hQ
    exact Nat.mem_primeFactors.mpr ⟨hp p hQ,Int.natCast_dvd.mp (h _ hQ),Int.natAbs_ne_zero.mpr hz⟩
  exact (not_le_of_gt ht) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) ((prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)))

private lemma bad_x_count (F : Bi ℤ) (h0:F≠0) {D:ℕ} (hd:∀i,(F.coeff i).natDegree≤D)
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt→ℤ) (S:Set Pt)) :
    #{s∈S|F.map (evalRingHom s.1) = 0} ≤ D := by
  let r:=F.coeff F.natDegree
  apply (card_le_card_of_injOn (t:=r.roots.toFinset) Prod.fst ?_ ?_).trans
  · exact (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans (hd _)
  · intro s hs
    apply Multiset.mem_toFinset.mpr ((mem_roots (by simpa [r,coeff_natDegree] using h0)).mpr ?_)
    have := congrArg (fun p:ℤ[X]=>p.coeff F.natDegree) (mem_filter.mp hs).2
    simpa only [r,coeff_map,coe_evalRingHom,coeff_zero,IsRoot.def] using this
  · exact hx.mono (filter_subset ..)

def exceptional (S : Finset Pt) (L : Finset ℚ[X]) : Finset Pt := by
  classical exact S.filter (fun s=>∀l∈L,l.eval (s.1:ℚ)≠(s.2:ℚ))

@[simp] theorem mem_exceptional {s:Pt} {S:Finset Pt} {L:Finset ℚ[X]} :
    s∈exceptional S L ↔ s∈S ∧ ∀l∈L,l.eval (s.1:ℚ)≠(s.2:ℚ) := by
  classical simp only [exceptional,mem_filter]

/-- Effective plane curve to lines bound for graph points, with an explicit prime-product
height condition rather than an implicit constant depending on the polynomial.  All catalog
members are rational polynomials of degree at most one.  At `p≍N^(2/3)` and bidegree `N^o(1)`,
the exceptional cardinality is `N^(2/3+o(1))` if the list of primes has length `N^o(1)`. -/
theorem curve_lines (F : Bi ℤ) (h0:F≠0) {D N:ℕ} (dY:F.natDegree≤D) (dX:∀i,(F.coeff i).natDegree≤D)
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt→ℤ) (S:Set Pt))
    (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N) (hz:∀s∈S,F.evalEval s.1 s.2=0)
    (Q:Finset ℕ) (hp:∀p∈Q,p.Prime) (hsz:∀p∈Q,8*N^2 < p^3)
    (bud:∀s∈S, ∀j<D, ((derivs F j).derivative.evalEval s.1 s.2).natAbs < ∏p∈Q,p) :
    (catalog F D).card≤D^2 ∧ (∀l∈catalog F D, l.natDegree≤1) ∧
    (exceptional S (catalog F D)).card ≤ D + D*((1+2*D)*D*(∑p∈Q,p)) := by
  classical
  refine ⟨card_catalog _ dY,?_,?_⟩
  · intro l hl
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp hj).2
  · let E:= exceptional S (catalog F D)
    let V:= {s∈S|F.map (evalRingHom s.1)=0}
    let T (j p:ℕ):= {s∈E|(derivs F j).evalEval s.1 s.2=0 ∧ ¬(p:ℤ)∣(derivs F j).derivative.evalEval s.1 s.2}
    have sub : E ⊆ V ∪ (range D).biUnion (fun j=>Q.biUnion (T j)) := by
      intro s he
      have hs: s∈S := (mem_exceptional.mp he).1
      by_cases hF:F.map (evalRingHom s.1)=0
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,hF⟩)
      · obtain ⟨j,hj,z,nz⟩:=good_derivative (hz _ hs) hF
        obtain ⟨p,hp,hn⟩:=pick_prime Q hp nz (bud s hs j (hj.trans_le dY))
        exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr (hj.trans_le dY),mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨he,z,hn⟩⟩⟩)
    change E.card≤_
    apply ((card_le_card sub).trans (card_union_le ..)).trans
    apply Nat.add_le_add (bad_x_count F h0 dX S hx) (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑j∈range D,∑p∈Q,(1+2*D)*D*p := by
        apply sum_le_sum; intro j hj
        apply card_biUnion_le.trans (sum_le_sum ?_)
        intro p hp'
        have subT : T j p⊆E := filter_subset ..
        have subS : E⊆S := fun _ h=>(mem_exceptional.mp h).1
        have d' : ∀i, ((derivs F j).coeff i).natDegree≤D := by
          intro i
          unfold derivs; rw [coeff_iterate_derivative]
          exact (natDegree_smul_le _ _).trans (dX _)
        have dy' : (derivs F j).natDegree≤D := (natDegree_iterate_derivative F j).trans (by omega)
        apply (nonsingular_count (derivs F j) (hp _ hp') (hsz _ hp') d' (T j p) (hx.mono (subT.trans subS))
          (fun s hs=>box s (subS (subT hs))) (fun _ hs=>(mem_filter.mp hs).2.1) (fun _ hs=>(mem_filter.mp hs).2.2) ?_).trans
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) dy')
        · intro s hs l hl
          exact (mem_exceptional.mp (subT hs)).2 l (mem_biUnion.mpr ⟨j,hj,hl⟩)
      _ = _ := by simp [Finset.mul_sum]

private theorem eval_height (f:ℤ[X]) {D C N:ℕ} (hd:f.natDegree≤D)
    (hc:∀i≤D,(f.coeff i).natAbs≤C) {x:ℤ} (hx:x.natAbs≤N) :
    (f.eval x).natAbs ≤ (D+1)*C*(N+1)^D := by
  rw [f.eval_eq_sum_range' (by omega:f.natDegree<D+1)]
  apply (Int.natAbs_sum_le ..).trans
  calc _≤∑_∈range (D+1),C*(N+1)^D := by
         apply sum_le_sum; intro i hi
         have h : i≤D := by simpa using hi
         rw [Int.natAbs_mul,Int.natAbs_pow]
         exact Nat.mul_le_mul (hc _ h) ((Nat.pow_le_pow_left (by omega : x.natAbs≤N+1) _).trans (Nat.pow_le_pow_right (by omega) h))
       _=_ := by simp [mul_assoc]

/-- Bound from coefficient height to the prime product required by `curve_lines`. -/
theorem gradient_bound (F:Bi ℤ) {D N C:ℕ} (dY:F.natDegree≤D) (dX:∀i,(F.coeff i).natDegree≤D)
    (hc:∀i j,((F.coeff i).coeff j).natAbs ≤ C) {x y:ℤ} (hx:x.natAbs≤N) (hy:y.natAbs≤N) {j:ℕ} (hj:j<D) :
    ((derivs F j).derivative.evalEval x y).natAbs ≤ (D+1)^2 * (2*D+1)^D * C * (N+1)^(2*D) := by
  let f := F.map (evalRingHom x)
  have H : (derivs F j).derivative.evalEval x y = (derivative^[j+1] f).eval y := by
    simp [f,derivs,Function.iterate_succ_apply',iterate_derivative_map,derivative_map,map_evalRingHom_eval]
  rw [H]
  let C' := (D+1)*C*(N+1)^D
  calc
    _ ≤ (D+1)*((2*D+1)^D*C')*(N+1)^D := by
      apply eval_height _ ((natDegree_iterate_derivative f _).trans ((Nat.sub_le ..).trans (natDegree_map_le.trans dY))) _ hy
      intro i hi
      rw [coeff_iterate_derivative,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]
      simp only [f,coeff_map,coe_evalRingHom,C']
      apply Nat.mul_le_mul _ (eval_height _ (dX _) (fun t _=>hc _ t) hx)
      exact (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : i+(j+1)≤2*D+1) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = _ := by dsimp [C']; rw [show 2*D=D+D by omega, pow_add]; ring

/-- Rectangular coefficient format used by the evaluation-matrix approach. -/
def grid {D:ℕ} (c:Fin (D+1)×Fin (D+1) → ℤ) : Bi ℤ :=
  ∑ j : Fin (D+1), monomial (j:ℕ) (∑ i : Fin (D+1), monomial (i:ℕ) (c (i,j)))

lemma grid_idx {D:ℕ} (c:Fin (D+1)×Fin (D+1) → ℤ) (i j:Fin (D+1)) :
    (((grid c).coeff (j:ℕ)).coeff (i:ℕ)) = c (i,j) := by
  simp only [grid,finsetSum_coeff,coeff_monomial,←Fin.ext_iff,sum_ite_eq',mem_univ,if_true]

lemma grid_eval {D:ℕ} (c:Fin (D+1)×Fin (D+1) → ℤ) (x y:ℤ) :
    (grid c).evalEval x y = ∑ s, c s * x^(s.1:ℕ) * y^(s.2:ℕ) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp [grid,evalEval,eval_finsetSum,eval_monomial]

private lemma grid_large {D i:ℕ} (c:Fin (D+1)×Fin (D+1) → ℤ) (hi:D < i) : (grid c).coeff i=0 := by
  simp [grid,finsetSum_coeff,coeff_monomial,show ∀k:Fin (D+1),(k:ℕ)≠i by intro k; omega]

private lemma grid_large' {D i:ℕ} (c:Fin (D+1)×Fin (D+1) → ℤ) (hi:D < i) (j:ℕ) : ((grid c).coeff j).coeff i=0 := by
  rcases le_or_gt j D with h|h
  · let k:Fin (D+1) := ⟨j,by omega⟩
    change ((grid c).coeff (k:ℕ)).coeff i=0
    simp only [grid,finsetSum_coeff,coeff_monomial,←Fin.ext_iff,sum_ite_eq',mem_univ,if_true]
    simp [show ∀k:Fin (D+1),(k:ℕ)≠i by intro k; omega]
  · simp [grid_large c h]

/-- The complete nonlinear-residual estimate directly on a finite coefficient vector. -/
theorem grid_lines {D N C:ℕ} (c:Fin (D+1)×Fin (D+1) → ℤ) (cn:c≠0) (ch:∀s,(c s).natAbs≤C)
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt→ℤ) (S:Set Pt))
    (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (hz:∀s∈S, (∑i,c i*s.1^(i.1:ℕ)*s.2^(i.2:ℕ))=0)
    (Q:Finset ℕ) (hp:∀p∈Q,p.Prime) (hsz:∀p∈Q,8*N^2 < p^3)
    (bud:(D+1)^2*(2*D+1)^D*C*(N+1)^(2*D) < ∏p∈Q,p) :
    ∃ L:Finset ℚ[X], L.card≤D^2 ∧ (∀l∈L,l.natDegree≤1) ∧
      (exceptional S L).card ≤ D + D*((1+2*D)*D*(∑p∈Q,p)) := by
  let F := grid c
  have dY : F.natDegree≤D := natDegree_le_iff_coeff_eq_zero.mpr (fun _ hi=>grid_large c hi)
  have dX (i:ℕ) : (F.coeff i).natDegree≤D := natDegree_le_iff_coeff_eq_zero.mpr (fun _ hi=>grid_large' c hi i)
  have hc (i j:ℕ) : ((F.coeff i).coeff j).natAbs ≤ C := by
    by_cases hi:i<D+1
    · by_cases hj:j<D+1
      · simpa only [F,grid_idx c (⟨j,hj⟩:Fin (D+1)) (⟨i,hi⟩:Fin (D+1))] using ch (⟨j,hj⟩,⟨i,hi⟩)
      · simp [F,grid_large' c (by omega:D < j)]
    · simp [F,grid_large c (by omega:D < i)]
  have hn : F≠0 := by
    intro z; apply cn; funext s
    rw [←grid_idx c s.1 s.2,show grid c=0 from z]; simp
  exact ⟨_,curve_lines F hn dY dX S hx box (fun s hs=>by simpa only [F,grid_eval] using hz s hs) Q hp hsz
    (fun s hs j hj=>(gradient_bound F dY dX hc (box s hs).1 (box s hs).2 hj).trans_lt bud)⟩

/-- A dyad-width auxiliary prime supply. The inelegant lower threshold is chosen only to keep
all logarithmic estimates elementary; the endpoint constants never depend on the degree. -/
theorem rich_primes {B:ℕ} (hB:10^9≤B) :
    9*(B+1) ≤ ((16*B^2).primesLE\(2*B^2).primesLE).card := by
  let b:ℝ:=B
  have hb : (10^9:ℝ)≤b := by dsimp [b]; exact_mod_cast hB
  have b0 : 0<b := by linarith
  have b1 : 1≤b := by linarith
  have LB : Real.log b ≤ b/1000 := by
    have h:= Real.log_le_sub_one_of_pos (show (0:ℝ)<b/10000 by positivity)
    rw [Real.log_div b0.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000)]
  have L : Real.log (16*b^2)≤b/100 := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have L' : Real.log (16*b^2+1)≤b/100 := by
    apply (Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (b-1)] : 16*b^2+1≤32*b^2)).trans
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  let Q:=(16*B^2).primesLE\(2*B^2).primesLE
  have hsm:=Chebyshev.theta_le_log4_mul_x (show 0≤2*b^2 by positivity)
  have hlg:=Chebyshev.theta_ge (16*B^2)
  push_cast at hlg
  change 16*b^2*Real.log 2 - Real.log (16*b^2+1) - 2*Real.sqrt (16*b^2)*Real.log (16*b^2) ≤ _ at hlg
  rw [show 16*b^2=(4*b)^2 by ring, Real.sqrt_sq (by positivity), show (4*b)^2=16*b^2 by ring] at hlg
  have hlo : 6*b^2 ≤ Chebyshev.theta (16*b^2) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (sq_nonneg b), mul_le_mul_of_nonneg_left L b0.le, mul_le_mul_of_nonneg_left b1 b0.le]
  have hup : Chebyshev.theta (2*b^2) ≤ 4*b^2 := by
    have l4 : Real.log 4 ≤ 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    exact hsm.trans (by nlinarith [mul_le_mul_of_nonneg_right l4 (sq_nonneg b)])
  have eq : (∑p∈Q,Real.log (p:ℝ)) = Chebyshev.theta (16*b^2) - Chebyshev.theta (2*b^2) := by
    have hsub := Nat.primesLE_mono (show 2*B^2 ≤ 16*B^2 by omega)
    simpa only [Q,b,← Chebyshev.theta_eq_sum_primesLE_log,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (sum_sdiff_eq_sub (f:=fun p:ℕ=>Real.log (p:ℝ)) hsub)
  have hu : (∑p∈Q,Real.log (p:ℝ)) ≤ Q.card*(b/100) := by
    calc _≤∑_∈Q,b/100 := by
           apply sum_le_sum; intro p hp
           have h:=Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
           apply (Real.log_le_log (by exact_mod_cast h.2.pos) ?_).trans L
           dsimp [b]; exact_mod_cast h.1
         _=_ := by simp
  by_contra! h
  have h2 : (Q.card:ℝ) < 9*(b+1) := by dsimp [Q,b]; exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right h2.le b0.le,mul_le_mul_of_nonneg_left b1 b0.le]

/-- Uniform, coefficient-explicit lattice-point count in a box of side `N≤B³`.
With the standard small coefficient vector from interpolation, the conclusion costs only
`O(D⁴ B²)` points and at most `D²` rational lines. -/
theorem box_lines {B D N:ℕ} (hB:10^9≤B) (dB:D≤B) (nB:N≤B^3)
    (c:Fin (D+1)×Fin (D+1) → ℤ) (cn:c≠0) (ch:∀s,(c s).natAbs≤(D+1)^2*N^(2*D))
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt→ℤ) (S:Set Pt))
    (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (hz:∀s∈S,(∑i,c i*s.1^(i.1:ℕ)*s.2^(i.2:ℕ))=0) :
    ∃ L:Finset ℚ[X], L.card≤D^2 ∧ (∀l∈L,l.natDegree≤1) ∧
      (exceptional S L).card ≤ D + 144*D^2*(1+2*D)*(D+1)*B^2 := by
  obtain ⟨Q,hQ,hQcard⟩ := exists_subset_card_eq ((show 9*(D+1)≤9*(B+1) by omega).trans (rich_primes hB))
  have info (p:ℕ) (hp:p∈Q) : (2*B^2<p ∧ p≤16*B^2) ∧ p.Prime := by
    rcases mem_sdiff.mp (hQ hp) with ⟨h1,h2⟩
    have h := Nat.mem_primesLE.mp h1
    exact ⟨⟨lt_of_not_ge (fun hz=>h2 (Nat.mem_primesLE.mpr ⟨hz,h.2⟩)),h.1⟩,h.2⟩
  have s8 (p:ℕ) (hp:p∈Q) : 8*N^2<p^3 := by
    calc _ ≤ 8*(B^3)^2 := by gcongr
         _ = (2*B^2)^3 := by ring
         _ < _ := Nat.pow_lt_pow_left (info p hp).1.1 (by decide)
  have b2 : B+1 ≤ B^2 := by nlinarith
  have d2 : D+1 ≤ B^2 := by omega
  have d3 : 2*D+1≤B^2 := by nlinarith
  have n4 : N+1≤(B^2)^2 := by nlinarith [show B^3*(B-1)≥1 from Nat.mul_pos (by positivity) (by omega), Nat.sub_add_cancel (by omega : 1≤B)]
  have bd1 : (D+1)^2*(2*D+1)^D*((D+1)^2*N^(2*D))*(N+1)^(2*D) ≤ (B^2)^(8*D+4) := by
    calc _ ≤ (B^2)^2*(B^2)^D*((B^2)^2*(B^3)^(2*D))*((B^2)^2)^(2*D) := by gcongr
         _ = _ := by ring
  have bd2 : (B^2)^(8*D+4) < ∏p∈Q,p := by
    apply lt_of_lt_of_le _ (pow_card_le_prod Q id (B^2) (fun p hp=>by dsimp; have:=(info p hp).1.1; omega))
    rw [hQcard]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have sum : (∑p∈Q,p) ≤ (9*(D+1))*(16*B^2) := by
    calc _ ≤ ∑_∈Q,16*B^2 := sum_le_sum (fun p hp=>(info p hp).1.2)
         _=_ := by simp [hQcard]
  obtain ⟨L,h1,h2,h3⟩:=grid_lines c cn ch S hx box hz Q (fun p hp=>(info p hp).2) s8 (bd1.trans_lt bd2)
  refine ⟨L,h1,h2,h3.trans ?_⟩
  calc _ ≤ D+D*((1+2*D)*D*((9*(D+1))*(16*B^2))) := by gcongr
       _ = _ := by ring

end
end Erdos970.Curve17
