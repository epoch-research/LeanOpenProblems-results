import Submission.Proof.PacketPlaneFour

/-! # Equal plane chords are common Euclidean isometric copies
Testing in reverse gives a Möbius coordinate. On the distance-four chart
its denominator cannot have a finite pole. No boundedness hypothesis on a
complex sheet or ordering of a transported field is used. -/
namespace Audit104.PacketPlane
noncomputable section
open ChordDivisor IntermediateField RectangleIncidence Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

private theorem pole_constant {F E : Type*} [Field F] [Field E] [Algebra F E] {s : E} (hs : Transcendental F s)
    (A B C D v m z : F) (hc : C≠0) (hv : v≠0) (hm : m≠0)
    (eq : (frac A B C D s - frac A B C D (s-algebraMap F E v)) * algebraMap F E m = algebraMap F E z) :
    frac A B C D s = algebraMap F E (A/C) := by
  let p := algebraMap F E
  have den {x : E} (hx : Transcendental F x) : p C*x+p D ≠ 0 := by
    intro he; apply hx; have eq' : x = p (-D/C) := by dsimp [p]; rw [map_div₀,map_neg]; apply (eq_div_iff ((map_ne_zero p).mpr hc)).mpr; linear_combination he
    exact eq' ▸ isAlgebraic_algebraMap _
  let g : F[X] := Polynomial.C z*(Polynomial.C C*Polynomial.X+Polynomial.C D)*
    (Polynomial.C C*(Polynomial.X-Polynomial.C v)+Polynomial.C D)-Polynomial.C ((A*D-B*C)*v*m)
  have zg := transcendental_iff.mp hs g (by
    have clear {a b c d w z : E} (b0 : b≠0) (d0 : d≠0) (h : (a/b-c/d)*w=z) : z*b*d=(a*d-c*b)*w := by rw [← h]; field_simp
    have he := clear (den hs) (den (trans_sub_const hs v)) eq
    dsimp only [p] at he
    simp only [g,map_sub,map_mul,map_add,aeval_C,aeval_X]; linear_combination he)
  have zero := congrArg (eval (-D/C)) zg
  have h0 : C*(-D/C)+D = 0 := by field_simp; ring
  have det : A*D=B*C := by simpa [g,h0,hv,hm,sub_eq_zero] using zero
  rw [frac,map_div₀]; apply (div_eq_div_iff (den hs) ((map_ne_zero p).mpr hc)).mpr
  have de := congrArg p det; simp only [map_mul] at de; linear_combination -de

variable {k : Subfield ℂ} [IsAlgClosed k] {P Q : IntermediateField k ℂ}

private theorem direct (ind : PairFree P Q) (stab : ∀ z∈k, conj z∈k)
    (a : Pin P) (b : Pin Q) (x : Pin P) (y : Pin Q) (ap : a.Plane) (bp : b.Plane)
    (na : a.Nonconstant) (nb : b.Nonconstant) (nx : x.Nonconstant) (ab : a.pt≠b.pt) (xy : x.pt≠y.pt)
    (sq : IsSquare (chord a.p a.q b.p b.q / chord x.p x.q y.p y.q))
    (form : RationalPair (a.trans na) (b.trans nb) x.p y.p) (back : a.p ∈ k⟮x.p⟯) :
    ∃ m n : k, ‖(m:ℂ)‖=1 ∧ x.pt=(m:ℂ)*a.pt+n ∧ y.pt=(m:ℂ)*b.pt+n := by
  obtain ⟨q,ex,ey⟩ := form
  obtain ⟨A,B,C,d,cd,xM,yM⟩ := generator_fraction (a.trans na) (b.trans nb) q ex ey back
  obtain ⟨V,rv,hV⟩ := spare_one (a.trans na) (show Transcendental k⟮a.p⟯ a.q from fun e ↦ ap (mem_acl.mpr e))
  obtain ⟨W,wv,hW⟩ := spare_one (b.trans nb) (show Transcendental k⟮b.p⟯ b.q from fun e ↦ bp (mem_acl.mpr e))
  obtain ⟨S,left,right⟩ := slice hV hW ind
  let _ := S.closed
  have am : (a.q:ℂ)∈S.F := left ⟨_,rv⟩; have bm : (b.q:ℂ)∈S.F := right ⟨_,wv⟩
  have new {U : IntermediateField k ℂ} {a x : Pin U} (em : a.q.val ∈ S.F) (eq : x.p=frac A B C d a.p) : (x.q:ℂ)∈S.F := by
    have hm : x.pt∈k⟮a.pt⟯ := by
      have e : x.pt=frac A B C d a.pt := congrArg Subtype.val eq
      rw [e,frac]; apply div_mem <;> apply add_mem <;> first | apply mul_mem _ (mem_adjoin_simple_self k a.pt); exact k⟮a.pt⟯.algebraMap_mem _ | exact k⟮a.pt⟯.algebraMap_mem _
    apply (unary_le_of_mem S.F em); rw [x.dual,a.dual]; exact mem_acl.mpr (isAlgebraic_algebraMap (⟨_,conj_adjoin_public stab hm⟩ : k⟮conj a.pt⟯))
  have xF := new am xM; have yF := new bm yM
  have rw' : (a.q:ℂ) ≠ b.q := by rw [a.dual,b.dual]; exact (starRingEnd ℂ).injective.ne ab
  have XY : (x.q:ℂ) ≠ y.q := by rw [x.dual,y.dual]; exact (starRingEnd ℂ).injective.ne xy
  let v : S.F := 4 / ((⟨_,am⟩ : S.F)-⟨_,bm⟩)
  let e : S.F := (⟨_,xF⟩ : S.F)-⟨_,yF⟩
  have vn : v≠0 := div_ne_zero (by norm_num) (sub_ne_zero.mpr (fun eq ↦ rw' (congrArg Subtype.val eq)))
  have en : e≠0 := sub_ne_zero.mpr (fun eq ↦ XY (congrArg Subtype.val eq))
  have ht := four_test S am bm rw' xF yF yM sq
  let M (z : ℂ) := frac A B C d z
  have em : x.pt=M a.pt := congrArg Subtype.val xM
  have wall : ∃ z : S.F, (z=0 ∨ z=4) ∧ (M a.pt-M (a.pt-v))*(e:ℂ)=(z:ℂ) := by
    rcases ht with h|h
    · exact ⟨0,Or.inl rfl,em ▸ h⟩
    · exact ⟨4,Or.inr rfl,em ▸ h⟩
  obtain ⟨z,hz,test⟩ := wall
  let p := algebraMap k S.F
  have c0 : C=0 := by
    by_contra hc
    have out := pole_constant S.hs (p A) (p B) (p C) (p d) v e z ((map_ne_zero p).mpr hc) vn en test
    apply nx; exact (em.trans (out.trans (by rw [← map_div₀]; rfl : algebraMap S.F ℂ (p A/p C) = ((A/C:k):ℂ)) )) ▸ (A/C).2
  subst C
  let m := A/d; let n := B/d
  have vk (w : k) : algebraMap k ℂ w=(w:ℂ) := rfl
  have lin (s : ℂ) : M s = (m:ℂ)*s+n := by simp [M,frac,m,n,div_eq_mul_inv,vk]; ring
  have xa := em.trans (lin _); have yb : y.pt=(m:ℂ)*b.pt+n := (show y.pt=M b.pt from congrArg Subtype.val yM).trans (lin _)
  have mn : (m:ℂ)≠0 := by intro h; exact nx ((by simpa [h] using xa : x.pt=n) ▸ n.2)
  have bar : (e:ℂ) = conj (m:ℂ)*((a.q:ℂ)-b.q) := by
    change (x.q:ℂ)-y.q= _; rw [x.dual,y.dual,a.dual,b.dual]; change conj x.pt-conj y.pt=_; rw [xa,yb,map_add,map_add,map_mul,map_mul]; ring
  rw [lin,lin,bar] at test
  change _ * (conj (m:ℂ)*((a.q:ℂ)-b.q)) = (z:ℂ) at test
  have fact : (m:ℂ)*conj (m:ℂ)*4=(z:ℂ) := by
    change ((m:ℂ)*a.pt+n-((m:ℂ)*(a.pt-4/((a.q:ℂ)-b.q))+n))*_= _ at test
    field_simp [sub_ne_zero.mpr rw'] at test
    linear_combination test
  have eq : (m:ℂ)*conj (m:ℂ)=1 := by
    rcases hz with rfl|rfl
    · exact False.elim ((mul_ne_zero (mul_ne_zero mn ((map_ne_zero (starRingEnd ℂ)).mpr mn)) (by norm_num)) fact)
    · change _=4 at fact; linear_combination fact / 4
  have norm := congrArg norm eq; rw [Complex.norm_mul,Complex.norm_conj,norm_one] at norm
  exact ⟨m,n,by nlinarith [norm_nonneg (m:ℂ)],xa,yb⟩

/-- Uniform orientation for the two actual endpoints. -/
def orient (rev : Bool) (z : ℂ) := if rev then conj z else z

omit [IsAlgClosed k] in
private theorem Pin.flip_nonconstant (stab : ∀ z∈k, conj z∈k) (a : Pin P) (h : a.Nonconstant) : a.flip.Nonconstant := by
  intro m; have H := stab _ m; change conj (a.q:ℂ)∈k at H; rw [a.dual,RCLike.conj_conj] at H; exact h H

private theorem direct_of_forward [IsAlgClosed P] [IsAlgClosed Q] (ind : PairFree P Q) (stab : ∀ z∈k, conj z∈k)
    (a : Pin P) (b : Pin Q) (x : Pin P) (y : Pin Q) (ap : a.Plane) (bp : b.Plane) (xp : x.Plane) (yp : y.Plane)
    (na : a.Nonconstant) (nb : b.Nonconstant) (nx : x.Nonconstant) (ny : y.Nonconstant) (ab : a.pt≠b.pt) (xy : x.pt≠y.pt)
    (sq : IsSquare (chord a.p a.q b.p b.q / chord x.p x.q y.p y.q))
    (form : RationalPair (a.trans na) (b.trans nb) x.p y.p) :
    ∃ m n : k, ‖(m:ℂ)‖=1 ∧ x.pt=(m:ℂ)*a.pt+n ∧ y.pt=(m:ℂ)*b.pt+n := by
  have rev := rational_fingerprint ind x y a b stab xp yp nx ny na nb (by simpa only [inv_div] using sq.inv)
  apply direct ind stab a b x y ap bp na nb nx ab xy sq form
  obtain ⟨f,ex,_⟩ := form
  have xv : x.p∈k⟮a.p⟯ := ex ▸ (RatFunc.algEquivOfTranscendental a.p (a.trans na) f).2
  rcases rev.1 with ⟨g,r,_⟩|⟨g,r,_⟩
  · exact r ▸ (RatFunc.algEquivOfTranscendental x.p (x.trans nx) g).2
  · have h : a.q∈k⟮x.p⟯ := r ▸ (RatFunc.algEquivOfTranscendental x.p (x.trans nx) g).2
    exact (ap (mem_acl.mpr (isAlgebraic_algebraMap (⟨_,adjoin_simple_le_iff.mpr xv h⟩ : k⟮a.p⟯)))).elim

theorem common_isometry [IsAlgClosed P] [IsAlgClosed Q] (ind : PairFree P Q) (stab : ∀ z∈k, conj z∈k)
    (a : Pin P) (b : Pin Q) (x : Pin P) (y : Pin Q) (ap : a.Plane) (bp : b.Plane)
    (na : a.Nonconstant) (nb : b.Nonconstant) (nx : x.Nonconstant) (ny : y.Nonconstant) (ab : a.pt≠b.pt) (xy : x.pt≠y.pt)
    (sq : IsSquare (chord a.p a.q b.p b.q / chord x.p x.q y.p y.q)) :
    ∃ (rev : Bool) (m n : k), ‖(m:ℂ)‖=1 ∧ x.pt=(m:ℂ)*orient rev a.pt+n ∧ y.pt=(m:ℂ)*orient rev b.pt+n := by
  obtain ⟨h,xp,yp⟩ := rational_fingerprint ind a b x y stab ap bp na nb nx ny sq
  rcases h with h|h
  · obtain ⟨m,n,hm,xa,yb⟩ := direct_of_forward ind stab a b x y ap bp xp yp na nb nx ny ab xy sq h
    exact ⟨false,m,n,hm,xa,yb⟩
  · have sq' : IsSquare (chord a.p a.q b.p b.q / chord x.flip.p x.flip.q y.flip.p y.flip.q) := chord_swap x.p x.q y.p y.q ▸ sq
    have nxf := Pin.flip_nonconstant stab x nx; have nyf := Pin.flip_nonconstant stab y ny
    have both := (rational_fingerprint ind a b x.flip y.flip stab ap bp na nb nxf nyf sq').2
    have ne : x.flip.pt≠y.flip.pt := by change (x.q:ℂ)≠y.q; rw [x.dual,y.dual]; exact (starRingEnd ℂ).injective.ne xy
    obtain ⟨m,n,hm,xa,yb⟩ := direct_of_forward ind stab a b x.flip y.flip ap bp both.1 both.2 na nb nxf nyf ab ne sq' h
    refine ⟨true,⟨_,stab _ m.2⟩,⟨_,stab _ n.2⟩,(Complex.norm_conj _).trans hm,?_,?_⟩
    · change (x.q:ℂ)=_ at xa; rw [x.dual] at xa
      simpa only [orient,if_true,Pin.pt,map_add,map_mul,RCLike.conj_conj] using congrArg (starRingEnd ℂ) xa
    · change (y.q:ℂ)=_ at yb; rw [y.dual] at yb
      simpa only [orient,if_true,Pin.pt,map_add,map_mul,RCLike.conj_conj] using congrArg (starRingEnd ℂ) yb

end
end Audit104.PacketPlane
