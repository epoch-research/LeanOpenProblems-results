import Submission.FourLift13
import Submission.HeightCover14

set_option linter.unusedSectionVars false


namespace Erdos101.FourLift
open Set Finset RobustCatalog
namespace Web
variable {F κ ρ V : Type*} [Field F] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
  [AddCommGroup V] [Module F V] {W : Web F κ ρ} {k : ℕ} (C:W.Core k)


structure Actual (p:κ→V) : Prop where
  models : ∀ e (σ:Perm), p (W.x e (σ 0)) = W.a e σ • p (W.x e (σ 1)) + W.b e σ • p (W.x e (σ 2))
  nonzero : ∀ x, p x ≠ 0
  apart : ∀ x y, x ≠ y → ∀ u:F, p x ≠ u • p y
  secant : ∀ e i j, i ≠ j → ∀ x (u v:F), p x = u • p (W.x e i) + v • p (W.x e j) → x ∈ W.ends e

private theorem ends_injective : Function.Injective W.ends := by
  intro e f h
  have hne : W.x e 0 ≠ W.x e 1 := fun hz => (by decide : (0:Fin 4) ≠ 1) (W.distinct e hz)
  have hn {x:κ} (hx:x∈W.ends e) : x∈range (W.x f) := W.mem_ends.mp (h ▸ hx)
  exact W.linear hne (mem_range_self _) (mem_range_self _) (hn (W.x_mem ..)) (hn (W.x_mem ..))

namespace Core

def point (e:C.E) (a:Fin 4) : C.V := ⟨W.x e a,C.endpoints _ e.2 (W.x_mem ..)⟩


theorem admits_projection (p:κ→V) (hm:∀ e (σ:Perm), p (W.x e (σ 0)) =
    W.a e σ • p (W.x e (σ 1)) + W.b e σ • p (W.x e (σ 2))) :
    ∃ L:C.H.Space→ₗ[F]V, ∀ j:C.V, L (C.H.site j) = p j :=
  C.H.factors (q:=fun j => p j) (fun i => hm i.1 i.2)

theorem on_secant (e:C.E) (a b d:Fin 4) (hbd:b≠d) : C.H.site (C.point e a) ∈
    Submodule.span F {C.H.site (C.point e b),C.H.site (C.point e d)} := by
  classical
  by_cases hab:a=b
  · subst a; exact Submodule.subset_span (by simp)
  by_cases had:a=d
  · subst a; exact Submodule.subset_span (by simp)
  have perms : ∀ i j h:Fin 4, i≠j → i≠h → j≠h → ∃ σ:Perm, σ 0=i ∧ σ 1=j ∧ σ 2=h := by decide
  obtain ⟨σ,h₀,h₁,h₂⟩ := perms a b d hab had hbd
  have hr := C.H.site_models (e,σ)
  change C.H.site (C.point e (σ 0)) = W.a e σ • C.H.site (C.point e (σ 1)) + W.b e σ • C.H.site (C.point e (σ 2)) at hr
  rw [h₀,h₁,h₂] at hr
  rw [hr]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))


def cover : HeightCover14.Web κ where
  sites := C.V
  edges := C.E.image W.ends
  supported := by rintro _ he; obtain ⟨e,hem,rfl⟩ := Finset.mem_image.mp he; exact C.endpoints e hem
  four := by
    rintro _ he; obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
    simp [ends,Finset.card_image_of_injective _ (W.distinct e)]
  unique := by
    intro e he f hf u v huv hue hve huf hvf
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf
    exact congrArg W.ends (W.linear huv (W.mem_ends.mp hue) (W.mem_ends.mp hve) (W.mem_ends.mp huf) (W.mem_ends.mp hvf))

@[simp] theorem cover_star (x:κ) : (C.cover.star x).card = (W.star C.E x).card := by
  have eqs : C.cover.star x = (W.star C.E x).image W.ends := by
    ext f
    simp only [HeightCover14.Web.star,cover,Trim.star,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,hf⟩; exact ⟨e,⟨he,hf⟩,rfl⟩
    · rintro ⟨e,⟨he,hf⟩,rfl⟩; exact ⟨⟨e,he,rfl⟩,hf⟩
  rw [eqs,Finset.card_image_of_injective _ ends_injective]

private theorem get_point {e:C.E} {x:κ} (hx:x∈W.ends (e:ρ)) :
    ∃ i, C.point e i=⟨x,C.endpoints _ e.2 hx⟩ := by
  obtain ⟨i,hi⟩ := W.mem_ends.mp hx
  exact ⟨i,Subtype.ext hi⟩


theorem exact_secant {p:κ→V} (geom:Actual (W:=W) p) (e:C.E) (i j:Fin 4) (hij:i≠j) (x:C.V) :
    (x:κ)∈W.ends (e:ρ) ↔ C.H.site x ∈ Submodule.span F {C.H.site (C.point e i),C.H.site (C.point e j)} := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := C.get_point hx
    change C.point e a = x at ha
    rw [←ha]; exact C.on_secant e a i j hij
  · intro h
    obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp h
    obtain ⟨L,hL⟩ := C.admits_projection p geom.models
    apply geom.secant e i j hij x a b
    have hh := congrArg L he
    simp only [map_add,map_smul,hL] at hh
    exact hh.symm

private theorem transform_combo {U Z:Type*} [AddCommGroup U] [Module F U] [AddCommGroup Z] [Module F Z]
    (E:U≃ₗ[F]Z) (x y z:U) (r s t:Fˣ) :
    (∃ a b:F, E ((r:F) • x)=a • E ((s:F) • y) + b • E ((t:F) • z)) ↔ ∃ a b:F, x=a • y+b • z := by
  constructor
  · rintro ⟨a,b,eq⟩
    have h : (r:F) • x=a • ((s:F) • y)+b • ((t:F) • z) := E.injective (by simpa using eq)
    have hh := congrArg (fun v:U => (↑r⁻¹:F) • v) h
    exact ⟨_,_,by simpa only [smul_add, smul_smul, Units.inv_mul,one_smul] using hh⟩
  · rintro ⟨a,b,eq⟩
    refine ⟨(r:F)*a*↑s⁻¹,(r:F)*b*↑t⁻¹,?_⟩
    simp only [eq,map_smul,map_add,smul_add,smul_smul,mul_assoc,Units.inv_mul,mul_one]


theorem restore {I:Type*} {p:κ→V} (geom:Actual (W:=W) p) (A:C.H.Space≃ₗ[F](I→F))
    (sc:C.V→Fˣ) {good:Finset κ} (hg:good⊆C.V) (rare:(C.V\good).card+1<k)
    (h:F→ℝ) (hr:KernelRedraw.HeightRules h) (T:ℝ)
    (low:∀ (x:C.V), (x:κ)∈good → ∀ i, h (A ((sc x:F) • C.H.site x) i) ≤ T) :
    ∀ x:C.V, ∃ u:Fˣ, ∀ i, h (A ((u:F) • C.H.site x) i) ≤ 32*T := by
  classical
  let q (x:κ) := if hx:x∈C.V then A ((sc ⟨x,hx⟩:F) • C.H.site ⟨x,hx⟩) else 0
  have qok (x:C.V) : q x=A ((sc x:F) • C.H.site x) := by simp [q,x.2]
  obtain ⟨L,hL⟩ := C.admits_projection p geom.models
  have undo (x:C.V) : L (A.symm (q x))=(sc x:F) • p x := by rw [qok,A.symm_apply_apply,map_smul,hL]
  have recover := HeightCover14.recover_missing C.cover q (W:=good) (B:=T) (C:=0) h hr.mul_le
    (fun a b => by simpa using hr.sub_le a b)
    (fun x hx => by rw [C.cover_star]; exact rare.trans_le (C.degree x hx))
    (fun x hx i => qok ⟨x,hg hx⟩ ▸ low ⟨x,hg hx⟩ hx i) ?_ ?_ ?_
  · intro x
    obtain ⟨u,hu,hb⟩ := recover x x.2
    refine ⟨(Units.mk0 u hu)*(sc x),fun i => ?_⟩
    have hh := hb i
    rw [qok x] at hh
    simpa [map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc] using hh
  · intro x hx heq
    have hh := undo ⟨x,hx⟩; rw [heq] at hh
    exact geom.nonzero x ((smul_eq_zero.mp (by simpa using hh.symm)).resolve_left (sc ⟨x,hx⟩).ne_zero)
  · intro x hx y hy hxy a heq
    let xx : C.V := ⟨x,hx⟩
    let yy : C.V := ⟨y,hy⟩
    have hh := congrArg (fun v => L (A.symm v)) heq
    change L (A.symm (q xx)) = L (A.symm (a • q yy)) at hh
    rw [undo,map_smul,map_smul,undo] at hh
    have hhh := congrArg (fun v:V => (↑(sc xx)⁻¹:F) • v) hh
    exact geom.apart x y hxy _ (by simpa [smul_smul] using hhh)
  · intro f hf y hy z hz hyz x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    let ee:C.E := ⟨e,he⟩
    let xx:C.V := ⟨x,hx⟩
    obtain ⟨i,hi⟩ := C.get_point (e:=ee) hy
    obtain ⟨j,hj⟩ := C.get_point (e:=ee) hz
    have hy' : y = (C.point ee i:κ) := (congrArg Subtype.val hi).symm
    have hz' : z = (C.point ee j:κ) := (congrArg Subtype.val hj).symm
    have hij : i≠j := by rintro rfl; exact hyz (hy'.trans hz'.symm)
    change (xx:κ)∈W.ends (ee:ρ) ↔ ∃ a b:F, q xx=a • q y+b • q z
    rw [C.exact_secant geom ee i j hij xx,hy',hz',qok,qok,qok,transform_combo,Submodule.mem_span_pair]
    exact exists_congr fun a => exists_congr fun b => eq_comm


noncomputable def vectors (sc:C.V→Fˣ) (x:κ) : C.H.Space :=
  if h:x∈C.V then (sc ⟨x,h⟩:F) • C.H.site ⟨x,h⟩ else 0

@[simp] theorem vectors_at (sc:C.V→Fˣ) (x:C.V) : C.vectors sc x = (sc x:F) • C.H.site x := by simp [vectors,x.2]


def AnchorLaw (h:F→ℕ) (K g d:ℕ) : Prop :=
  ∀ (G:HeightCover14.Web κ) (q:κ→C.H.Space) (s:ℕ),
    (∀ x ∈ G.sites, G.sites.card ≤ K*(G.star x).card) → (∀ i, q i ≠ 0) →
    (∀ x∈G.sites, ∀ y∈G.sites, x ≠ y → ∀ a:F, q x ≠ a • q y) →
    (∀ e∈G.edges, ∀ x∈e, ∀ y∈e, x ≠ y → ∀ z∈e,
      ∃ a b : F, h a ≤ s ∧ h b ≤ s ∧ q z = a • q x + b • q y) →
    ∃ J ⊆ G.sites, J.card ≤ 1920*K^4 ∧ ∀ x∈G.sites, ∃ c:κ→F,
      (∀ j, h (c j) ≤ 72*g+70*s+40*d) ∧ q x=∑ j∈J, c j • q j


def Gains (P:Finset ρ) (s:C.V→Fˣ) (h:F→ℕ) (t:ℕ) : Prop :=
  ∀ r:C.Rows, (r.1:ρ)∉P → h ((C.H.twist s).a r) ≤ t ∧ h ((C.H.twist s).b r) ≤ t

private theorem vectors_models (sc:C.V→Fˣ) (e:C.Rows) :
    C.vectors sc (C.H.u e) = (C.H.twist sc).a e • C.vectors sc (C.H.v e) +
      (C.H.twist sc).b e • C.vectors sc (C.H.w e) := by
  simp only [vectors_at,Ternary.twist]
  rw [C.H.site_models e]
  simp [smul_add,smul_smul,mul_assoc]

private theorem vectors_nonzero {p:κ→V} (geom:Actual (W:=W) p) (sc:C.V→Fˣ) (x:C.V) :
    C.vectors sc x≠0 := by
  obtain ⟨L,hL⟩ := C.admits_projection p geom.models
  rw [C.vectors_at]
  exact smul_ne_zero (sc x).ne_zero (fun h => geom.nonzero x (by rw [←hL x,h,map_zero]))

private theorem vectors_apart {p:κ→V} (geom:Actual (W:=W) p) (sc:C.V→Fˣ) (x y:C.V)
    (hxy : (x:κ)≠(y:κ)) (a:F) : C.vectors sc x ≠ a • C.vectors sc y := by
  intro hh
  rw [C.vectors_at,C.vectors_at] at hh
  obtain ⟨L,hL⟩ := C.admits_projection p geom.models
  have hh' := congrArg L hh
  simp only [map_smul,hL] at hh'
  exact geom.apart _ _ hxy _ (by simpa [smul_smul] using congrArg (fun v:V => (↑(sc x)⁻¹:F) • v) hh')

namespace Cut
variable {C : W.Core k} {K:ℕ} {P:Finset ρ} (B:C.Cut K P)

def lift (x:B.G.V) : C.V := ⟨x,B.subV x.2⟩


theorem rare (hk:2≤k) (budget:16*C.damage P≤k*k) : (C.V\B.G.V).card+1<k := by
  have h₁ : (C.V\B.G.V).card ≤ (Finset.univ\B.G.V).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  have h₂ : (4*(Finset.univ\B.G.V).card)*k ≤ k*k := by
    rw [mul_assoc]
    calc
      _ ≤ 4*(4*C.damage P) := Nat.mul_le_mul_left _ B.lost
      _ = 16*C.damage P := by ring
      _ ≤ _ := budget
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (by omega)
  omega


theorem redraw_of_rep {p:κ→V} (geom:Actual (W:=W) p) (r:B.Rigid)
    (hk:2≤k) (budget:16*C.damage P≤k*k) (sc:C.V→Fˣ) (h:F→ℝ) (hr:KernelRedraw.HeightRules h)
    (s:ℝ) (hs:0 ≤ s) (M:ℕ) (J:Finset κ) (size:J.card ≤ M)
    (cover : ∀ x∈B.G.V, HeightCover14.Rep h (C.vectors sc) J s x)
    (ha : ∀ e, h ((B.G.H.twist (sc ∘ B.lift)).a e) ≤ s)
    (hb : ∀ e, h ((B.G.H.twist (sc ∘ B.lift)).b e) ≤ s) :
    ∃ A:C.H.Space≃ₗ[F](Fin C.dim→F), ∀ x:C.V, ∃ u:Fˣ, ∀ i,
      h (A ((u:F) • C.H.site x) i) ≤ (160*4^M)*s := by
  classical
  have ex (j:B.G.V) := cover j j.2
  choose c hc he using ex
  let L : (J→F)→ₗ[F] C.H.Space := ∑ j:J, (LinearMap.proj j).smulRight (C.vectors sc j)
  have hL (j:B.G.V) : L (fun i:J => c j i) = (sc (B.lift j):F) • C.old B.G B.subV j := by
    simp only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply, ]
    rw [Finset.sum_coe_sort J (fun i => c j i • C.vectors sc i), ← he j]
    exact C.vectors_at sc (B.lift j)
  obtain ⟨A,hA⟩ := B.redraw r (sc ∘ B.lift) h hr L (fun j i => c j i) hL s hs
    (fun j i => hc j i i.2) ha hb
  refine ⟨A,fun x => ?_⟩
  obtain ⟨u,hu⟩ := C.restore geom A sc B.subV (B.rare hk budget) h hr _
    (fun j hj i => hA ⟨j,hj⟩ i) x
  refine ⟨u,fun i => (hu i).trans ?_⟩
  rw [Fintype.card_coe]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) size) hs]

private def row (i:B.G.Rows) : C.Rows := (⟨i.1,(Finset.mem_sdiff.mp (B.subE i.1.2)).1⟩,i.2)

private theorem lowedge (h:F→ℕ) (h0:h 0=0) (h1:h 1=0) (sc:C.V→Fˣ) (s:ℕ) (good:C.Gains P sc h s) :
    ∀ f∈B.G.cover.edges, ∀ x∈f, ∀ y∈f, x≠y → ∀ z∈f, ∃ a b:F, h a ≤ s ∧ h b ≤ s ∧
      C.vectors sc z = a • C.vectors sc x + b • C.vectors sc y := by
  intro f hf x hx y hy hxy z hz
  by_cases hzx:z=x
  · subst z; exact ⟨1,0,by omega,by omega,by simp⟩
  by_cases hzy:z=y
  · subst z; exact ⟨0,1,by omega,by omega,by simp⟩
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨i,hi⟩ := W.mem_ends.mp hx; obtain ⟨j,hj⟩ := W.mem_ends.mp hy; obtain ⟨l,hl⟩ := W.mem_ends.mp hz
  have hli : l≠i := by rintro rfl; exact hzx (hl.symm.trans hi)
  have hlj : l≠j := by rintro rfl; exact hzy (hl.symm.trans hj)
  have hij : i≠j := by rintro rfl; exact hxy (hi.symm.trans hj)
  have perms : ∀ i j l:Fin 4, i≠j → i≠l → j≠l → ∃ σ:Perm, σ 0=i ∧ σ 1=j ∧ σ 2=l := by decide
  obtain ⟨σ,h₀,h₁,h₂⟩ := perms l i j hli hlj hij
  let r:C.Rows := B.row (⟨e,he⟩,σ)
  obtain ⟨ha,hb⟩ := good r (Finset.mem_sdiff.mp (B.subE he)).2
  refine ⟨_,_,ha,hb,?_⟩
  have hh := C.vectors_models sc r
  change C.vectors sc (W.x e (σ 0)) = _ • C.vectors sc (W.x e (σ 1)) + _ • C.vectors sc (W.x e (σ 2)) at hh
  simpa only [h₀,h₁,h₂,hi,hj,hl] using hh


theorem redraw_all {p:κ→V} (geom:Actual (W:=W) p) (r:B.Rigid) (hk:2≤k)
    (budget:16*C.damage P≤k*k) (hn:Fintype.card κ ≤ K*k) (sc:C.V→Fˣ)
    (h:F→ℕ) (hr:KernelRedraw.HeightRules (fun a => (h a:ℝ))) (h0:h 0=0) (h1:h 1=0)
    (g d s:ℕ) (law:C.AnchorLaw h K g d) (good:C.Gains P sc h s) :
    ∃ A:C.H.Space≃ₗ[F](Fin C.dim→F), ∀ x:C.V, ∃ u:Fˣ, ∀ i,
      h (A ((u:F) • C.H.site x) i) ≤ (11520*4^(1920*K^4))*(s+g+d) := by
  classical
  let T := 72*g+70*s+40*d
  let M := 1920*K^4
  let q := C.vectors sc
  have hx : ∃ J:Finset κ, J.card ≤ M ∧ ∀ x∈B.G.V, HeightCover14.Rep (fun a => (h a:ℝ)) q J T x := by
    by_cases hh:B.G.V.Nonempty
    · obtain ⟨y,hy⟩ := hh
      let t := fun x:κ => if x∈B.G.V then x else y
      let q' := q ∘ t
      have qok (x:κ) (hx:x∈B.G.V) : q' x = q x := by simp [q',t,hx]
      have stay (x:κ) : t x ∈ B.G.V := by dsimp [t]; split_ifs with hx; exact hx; exact hy
      have hne (x:κ) : q' x≠0 := C.vectors_nonzero geom sc ⟨t x,B.subV (stay x)⟩
      have sep (x:κ) (hx:x∈B.G.V) (y:κ) (hy:y∈B.G.V) (hxy:x≠y) (a:F) : q' x≠a • q' y := by
        rw [qok x hx,qok y hy]; exact C.vectors_apart geom sc ⟨x,B.subV hx⟩ ⟨y,B.subV hy⟩ hxy a
      have hd (x:κ) (hx:x∈B.G.cover.sites) : B.G.cover.sites.card ≤ K*(B.G.cover.star x).card := by
        rw [B.G.cover_star]
        exact (Finset.card_le_univ B.G.V).trans (hn.trans (Nat.mul_le_mul_left _ (B.G.degree x hx)))
      obtain ⟨J,hJ,sz,expan⟩ := law B.G.cover q' s hd hne sep (by
        intro f hf x hx y hy hxy z hz
        rw [qok _ (B.G.cover.supported f hf hx), qok _ (B.G.cover.supported f hf hy), qok _ (B.G.cover.supported f hf hz)]
        exact B.lowedge h h0 h1 sc s good f hf x hx y hy hxy z hz)
      refine ⟨J,sz,?_⟩; intro x hx
      obtain ⟨c,hc,eq⟩ := expan x hx
      refine ⟨c,fun j _ => by change (h (c j):ℝ) ≤ (T:ℝ); exact_mod_cast (show h (c j) ≤ T from hc j),?_⟩
      rw [← qok _ hx,eq]; apply Finset.sum_congr rfl
      exact fun j hj => congrArg (fun u => c j • u) (qok j (hJ hj))
    · refine ⟨∅,by simp,fun j hj => False.elim (hh ⟨j,hj⟩)⟩
  obtain ⟨J,sz,ex⟩ := hx
  have small (i:B.G.Rows) : h ((B.G.H.twist (sc ∘ B.lift)).a i) ≤ s ∧ h ((B.G.H.twist (sc ∘ B.lift)).b i) ≤ s :=
    good (B.row i) (Finset.mem_sdiff.mp (B.subE i.1.2)).2
  have hsT : s ≤ T := by dsimp [T]; omega
  obtain ⟨A,hA⟩ := B.redraw_of_rep geom r hk budget sc (fun a => (h a:ℝ)) hr T (by positivity) M J sz ex
    (fun e => by exact_mod_cast (small e).1.trans hsT) (fun e => by exact_mod_cast (small e).2.trans hsT)
  refine ⟨A,fun x => ?_⟩; obtain ⟨u,hu⟩ := hA x
  refine ⟨u,fun i => ?_⟩
  have ub : h (A ((u:F) • C.H.site x) i) ≤ (160*4^M)*T := by exact_mod_cast hu i
  refine ub.trans ?_
  have b : T ≤ 72*(s+g+d) := by dsimp [T]; omega
  calc
    _ ≤ (160*4^M)*(72*(s+g+d)) := Nat.mul_le_mul_left _ b
    _ = _ := by dsimp [M]; ring

end Cut


noncomputable def tolerance (δ:ℝ) := min δ (1/32 : ℝ)


noncomputable def lossRate (K:ℕ) (δ:ℝ) := ⌈(K:ℝ)^2/tolerance δ⌉₊+1

theorem lossRate_pos (K:ℕ) (δ:ℝ) : 0<lossRate K δ := Nat.succ_pos _

private theorem lost_bound (K:ℕ) {δ:ℝ} (hδ:0<δ) (hk:2≤k) (hn:Fintype.card κ ≤ K*k)
    (prior:C.loss≤tolerance δ) (P:Finset ρ) (small:lossRate K δ * P.card ≤ C.V.card^2) :
    (P.card:ℝ) ≤ δ*(k:ℝ)^2 ∧ 16*C.damage P ≤ k*k := by
  let η := tolerance δ
  have hη : 0<η := lt_min hδ (by norm_num)
  have hη₁ : η≤δ := min_le_left _ _
  have hη₂ : η ≤ 1/32 := min_le_right _ _
  have h' : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have hp : 0<(k:ℝ)^2 := by positivity
  have rate : (K:ℝ)^2 ≤ (lossRate K δ:ℝ)*η := by
    apply (div_le_iff₀ hη).mp
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
  have old : ((Finset.univ\C.E).card:ℝ) ≤ η*(k:ℝ)^2 := (div_le_iff₀ hp).mp prior
  have pp : (P.card:ℝ) ≤ η*(k:ℝ)^2 := by
    have ub : lossRate K δ * P.card ≤ (K*k)^2 := small.trans (Nat.pow_le_pow_left ((Finset.card_le_univ C.V).trans hn) _)
    have ub' : (lossRate K δ:ℝ)*(P.card:ℝ) ≤ (K:ℝ)^2*(k:ℝ)^2 := by rw [←mul_pow]; exact_mod_cast ub
    apply le_of_mul_le_mul_left (a:= (lossRate K δ:ℝ)) _ (by exact_mod_cast lossRate_pos K δ)
    rw [←mul_assoc]; exact ub'.trans (mul_le_mul_of_nonneg_right rate hp.le)
  have hsum : C.damage P ≤ (Finset.univ\C.E).card+P.card := by
    apply (Finset.card_le_card (t:=(Finset.univ\C.E)∪P) ?_).trans (Finset.card_union_le ..)
    intro e he
    change e∈Finset.univ\(C.E\P) at he
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and] at *
    tauto
  have h' : (C.damage P:ℝ) ≤ ((Finset.univ\C.E).card:ℝ)+(P.card:ℝ) := by exact_mod_cast hsum
  have hs : η * (k:ℝ)^2 ≤ (1/32)*(k:ℝ)^2 := mul_le_mul_of_nonneg_right hη₂ hp.le
  have hsq : 16*(C.damage P:ℝ) ≤ (k:ℝ)*k := by nlinarith
  exact ⟨pp.trans (mul_le_mul_of_nonneg_right hη₁ hp.le),by exact_mod_cast hsq⟩


theorem stable_redraw {p:κ→V} (geom:Actual (W:=W) p) {δ:ℝ} (hδ:0<δ) (K:ℕ) (hk:2≤k)
    (hn:Fintype.card κ ≤ K*k) (prior:C.loss≤tolerance δ)
    (stable:∀ P:Finset ρ, (P.card:ℝ) ≤ δ*(k:ℝ)^2 → ∃ B:C.Cut K P, B.Rigid)
    (h:F→ℕ) (hr:KernelRedraw.HeightRules (fun a => (h a:ℝ))) (h0:h 0=0) (h1:h 1=0)
    (g d:ℕ) (law:C.AnchorLaw h K g d) (sc:C.V→Fˣ) (s:ℕ)
    (P:Finset ρ) (small:lossRate K δ * P.card ≤ C.V.card^2) (good:C.Gains P sc h s) :
    ∃ A:C.H.Space≃ₗ[F](Fin C.dim→F), ∀ x:C.V, ∃ u:Fˣ, ∀ i,
      h (A ((u:F) • C.H.site x) i) ≤ (11520*4^(1920*K^4))*(s+g+d) := by
  obtain ⟨hs,budget⟩ := C.lost_bound K hδ hk hn prior P small
  obtain ⟨B,r⟩ := stable P hs
  exact B.redraw_all geom r hk budget hn sc h hr h0 h1 g d s law good

end Core
end Web
end Erdos101.FourLift
