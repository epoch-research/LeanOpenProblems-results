import Submission.CartesianCircleFields

/-! Split-coordinate analogues of rational center recovery and reflection;
these require neither order nor reality of the field. -/
namespace Erdos104.SplitCircleFields
open CartesianCircleFields (Pt onPt on_inj)
noncomputable section
variable {k K : Type*} [Field k] [Field K]

def dist (a b:Pt k) := (a.1-b.1)*(a.2-b.2)
def hit (a q:Pt k) := dist a q=1
def disc (a b:Pt k) := dist a b*(dist a b-4)
def signed (q a b:Pt k) := (a.1-q.1)*(b.2-q.2)-(b.1-q.1)*(a.2-q.2)
@[simp] theorem map_dist (f:k→+*K) (a b:Pt k) : f (dist a b)=dist (onPt f a) (onPt f b) := by simp [dist,onPt]
@[simp] theorem map_disc (f:k→+*K) (a b:Pt k) : f (disc a b)=disc (onPt f a) (onPt f b) := by simp [disc,map_ofNat]
@[simp] theorem map_signed (f:k→+*K) (p a b:Pt k) : f (signed p a b) = signed (onPt f p) (onPt f a) (onPt f b) := by
  simp [signed,onPt]
@[simp] theorem map_hit (f:k→+*K) (p a:Pt k) : hit (onPt f p) (onPt f a) ↔ hit p a := by
  change dist (onPt f p) (onPt f a) = 1 ↔ dist p a = 1
  rw [←map_dist,←f.map_one,f.injective.eq_iff]

theorem signed_sq {q a b:Pt k} (ha:hit a q) (hb:hit b q) : (signed q a b)^2=disc a b := by
  let u := (a.1-q.1)*(b.2-q.2)
  let v := (b.1-q.1)*(a.2-q.2)
  have huv : u*v=1 := by
    calc _ = dist a q*dist b q := by dsimp [u,v,dist];ring
         _ = 1 := by rw [show dist a q=1 from ha,show dist b q=1 from hb,one_mul]
  have hD : dist a b=2-u-v := by dsimp [dist,u,v,hit] at *;linear_combination ha+hb
  change (u-v)^2=dist a b*(dist a b-4);rw [hD];linear_combination -4*huv

theorem flip_signed (q a b:Pt k) : signed (a+b-q) a b = -signed q a b := by dsimp [signed];ring

theorem flip_axes {a q:Pt k} (ha:hit a q) : hit a.swap q.swap := by dsimp [dist,hit] at *;linear_combination ha
theorem hit_symm {a q:Pt k} (ha:hit a q) : hit q a := by dsimp [dist,hit] at *;linear_combination ha

theorem neq_x {a b q:Pt k} (ha:hit a q) (hb:hit b q) (hn:a≠b) : a.1≠b.1 := by
  intro he
  dsimp [dist,hit] at ha hb
  have h : b.1-q.1 ≠0 := fun h=>by rw [h,zero_mul] at hb;exact zero_ne_one hb
  rw [he] at ha
  exact hn <| Prod.ext he (sub_left_injective <| mul_left_cancel₀ h (ha.trans hb.symm))

private theorem reflect_x {a b q r:Pt k} (hab:a≠b) (hqr:q≠r)
    (ha:hit a q) (hb:hit b q) (hc:hit a r) (hd:hit b r) : q.1+r.1=a.1+b.1 := by
  have nd : b.2-a.2≠0 := sub_ne_zero.mpr <|
    neq_x (flip_axes hb) (flip_axes ha) (fun h => hab ((congrArg Prod.swap h).symm))
  have nd' : q.1-r.1≠0 := sub_ne_zero.mpr <| neq_x (hit_symm ha) (hit_symm hc) hqr
  have h1 : (b.2-a.2)*(q.1-a.1)*(q.1-b.1)=a.1-b.1 := by
    dsimp [dist,hit] at *;linear_combination (q.1-b.1)*ha-(q.1-a.1)*hb
  have h2 : (b.2-a.2)*(r.1-a.1)*(r.1-b.1)=a.1-b.1 := by
    dsimp [dist,hit] at *;linear_combination (r.1-b.1)*hc-(r.1-a.1)*hd
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (?_ : ((b.2-a.2)*(q.1-r.1))*(q.1+r.1-(a.1+b.1))=0)).resolve_left (mul_ne_zero nd nd')
  linear_combination h1-h2

theorem reflect {a b q r:Pt k} (hab:a≠b) (hqr:q≠r)
    (ha:hit a q) (hb:hit b q) (hc:hit a r) (hd:hit b r) : q+r=a+b :=
  Prod.ext (reflect_x hab hqr ha hb hc hd) (reflect_x (a:=a.swap) (b:=b.swap) (q:=q.swap) (r:=r.swap) (fun h=>hab (congrArg Prod.swap h))
    (fun h=>hqr (congrArg Prod.swap h)) (flip_axes ha) (flip_axes hb) (flip_axes hc) (flip_axes hd))

theorem tri {a b c q:Pt k} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (ha:hit a q) (hb:hit b q) (hc:hit c q) : (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)≠0 := by
  have nz (p:Pt k) (h:hit p q) : p.1-q.1≠0 := by
    intro e; dsimp [hit,dist] at h;rw [e,zero_mul] at h;exact zero_ne_one h
  have coord (p:Pt k) (h:hit p q) : p.2=q.2+(p.1-q.1)⁻¹ := by
    have h' : (p.2-q.2)*(p.1-q.1)=1 := by dsimp [hit,dist] at h;linear_combination h
    have : p.2-q.2=(p.1-q.1)⁻¹ := eq_inv_of_mul_eq_one_left h'
    exact eq_add_of_sub_eq' this
  have N := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (neq_x hb ha hab.symm))
    (sub_ne_zero.mpr (neq_x hc ha hac.symm))) (sub_ne_zero.mpr (neq_x hc hb hbc.symm))
  intro e;apply N;rw [coord b hb,coord a ha,coord c hc] at e
  field_simp [nz a ha,nz b hb,nz c hc] at e
  linear_combination e

/-- The center belongs to the field of any three *distinct* hit sites, even
over complex split charts, without a separate noncollinearity assumption. -/
theorem center_over (f:k→+*K) {a b c:Pt k} {q:Pt K} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (ha:hit (onPt f a) q) (hb:hit (onPt f b) q) (hc:hit (onPt f c) q) : ∃s:Pt k,onPt f s=q := by
  let x := b.1-a.1
  let y := b.2-a.2
  let z := c.1-a.1
  let w := c.2-a.2
  let G := x*w-y*z
  let u := b.1*b.2-a.1*a.2
  let v := c.1*c.2-a.1*a.2
  have hg : f G ≠0 := by
    simpa [x,y,z,w,G,onPt] using tri ((on_inj f).ne hab) ((on_inj f).ne hac) ((on_inj f).ne hbc) ha hb hc
  have H : f u=f x*q.2+f y*q.1 := by
    dsimp [u,x,y,hit,dist,onPt] at *;simp only [map_sub,map_mul];linear_combination hb-ha
  have J : f v=f z*q.2+f w*q.1 := by
    dsimp [v,z,w,hit,dist,onPt] at *;simp only [map_sub,map_mul];linear_combination hc-ha
  refine ⟨((v*x-u*z)/G,(u*w-v*y)/G),Prod.ext ?_ ?_⟩
  · change f ((v*x-u*z)/G)=q.1;rw [map_div₀,div_eq_iff hg];simp only [map_sub,map_mul,H,J,G];ring
  · change f ((u*w-v*y)/G)=q.2;rw [map_div₀,div_eq_iff hg];simp only [map_sub,map_mul,H,J,G];ring

end
end Erdos104.SplitCircleFields
