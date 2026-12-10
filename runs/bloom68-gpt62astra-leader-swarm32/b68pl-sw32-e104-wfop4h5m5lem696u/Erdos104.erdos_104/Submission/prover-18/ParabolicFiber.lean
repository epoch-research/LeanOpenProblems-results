import Submission.ParabolicChart

/-! # Tangent fibers of an actual parabolic chart

The proofs use the true site hits at all marks. They do not assume that
projections of two fibers supply new marked triples. -/
namespace Erdos104.ParabolicFiber
open Finset PolarIntersection StrictSpokes FixedSpokes MacroSlopes ShearWindows ShearDirections
open ParabolicScale ParabolicChart
variable {I A B C F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v:Valuation F Γ)
variable (P:Family I A B C F)

noncomputable def xt (o μ:F) (e:I) := xval v o μ (P.z e)
noncomputable def yt (s γ μ:F) (e:I) := yval v s γ μ (P.q e)
noncomputable def bt (s o μ:F) (e:I) := uval v true s o μ (P.bz e)
noncomputable def ct (s o μ:F) (e:I) := uval v false s o μ (P.cz e)

def Tangent (s o μ:F) (e:I) := bt v P s o μ e+ct v P s o μ e=2*xt v P o μ e

def Same (s o γ μ:F) (e f:I) :=
  xt v P o μ e=xt v P o μ f ∧ yt v P s γ μ e=yt v P s γ μ f ∧ bt v P s o μ e=bt v P s o μ f ∧ ct v P s o μ e=ct v P s o μ f

lemma Same.trans {s o γ μ:F} {e f j:I} (a:Same v P s o γ μ e f) (b:Same v P s o γ μ f j) : Same v P s o γ μ e j :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,a.2.2.2.trans b.2.2.2⟩
lemma Same.symm {s o γ μ:F} {e f:I} (a:Same v P s o γ μ e f) : Same v P s o γ μ f e :=
  ⟨a.1.symm,a.2.1.symm,a.2.2.1.symm,a.2.2.2.symm⟩

noncomputable def cell (s o γ μ:F) (E:Finset I) (t:I) : Finset I := by classical exact E.filter fun e ↦ Same v P s o γ μ e t

lemma mem_cell {s o γ μ:F} {E:Finset I} {t e:I} : e∈cell v P s o γ μ E t ↔ e∈E ∧ Same v P s o γ μ e t := by
  classical
  simp only [cell,mem_filter]

variable {s o γ μ:F} {E:Finset I}
lemma b_same {e f:I} (h:P.b e=P.b f) : bt v P s o μ e=bt v P s o μ f := congrArg (fun i ↦ uval v true s o μ (P.pb i).1) h
lemma c_same {e f:I} (h:P.c e=P.c f) : ct v P s o μ e=ct v P s o μ f := congrArg (fun i ↦ uval v false s o μ (P.pc i).1) h

lemma tline (D:Chart v P E o s γ μ) {e f:I} (he:e∈E) (hf:f∈E) (hb:P.b e=P.b f) (hx:xt v P o μ e=xt v P o μ f) : yt v P s γ μ e=yt v P s γ μ f := by
  dsimp only [yt]; rw [D.line e he,D.line f hf]; dsimp only [Family.bz,xt] at hx ⊢; rw [hb,hx]
lemma tquad (D:Chart v P E o s γ μ) {e f:I} (he:e∈E) (hf:f∈E) (hc:P.c e=P.c f) (hx:xt v P o μ e=xt v P o μ f) : yt v P s γ μ e=yt v P s γ μ f := by
  dsimp only [yt]; rw [D.quad e he,D.quad f hf]; dsimp only [Family.cz,xt] at hx ⊢; rw [hc,hx]

/-- Labels surviving in a tangent child. Projected catalog membership
always carries some genuine witnessing mark in that child. -/
def Persists {T:Type*} (g:I→T) (S:Finset I) (e:I) := ∃j∈S,g e=g j

lemma ab_pin (D:Chart v P E o s γ μ) {e t:I} (he:e∈E) (ht:t∈E)
    (a:Persists P.a (cell v P s o γ μ E t) e) (b:Persists P.b (cell v P s o γ μ E t) e) :
    xt v P o μ e=xt v P o μ t ∧ yt v P s γ μ e=yt v P s γ μ t ∧ bt v P s o μ e=bt v P s o μ t := by
  obtain ⟨j,hj,aj⟩ := a; obtain ⟨u,hu,bu⟩ := b
  obtain ⟨jE,samej⟩ := (mem_cell v P).mp hj; obtain ⟨uE,sameu⟩ := (mem_cell v P).mp hu
  have hx : xt v P o μ e=xt v P o μ t := ((D.owns e he).symm.trans ((congrArg D.ξ aj).trans (D.owns j jE))).trans samej.1
  exact ⟨hx,(tline v P D he uE bu (hx.trans sameu.1.symm)).trans sameu.2.1,(b_same v P bu).trans sameu.2.2.1⟩

lemma ac_pin (D:Chart v P E o s γ μ) {e t:I} (he:e∈E) (ht:t∈E)
    (a:Persists P.a (cell v P s o γ μ E t) e) (c:Persists P.c (cell v P s o γ μ E t) e) :
    xt v P o μ e=xt v P o μ t ∧ yt v P s γ μ e=yt v P s γ μ t ∧ ct v P s o μ e=ct v P s o μ t := by
  obtain ⟨j,hj,aj⟩ := a; obtain ⟨u,hu,cu⟩ := c
  obtain ⟨jE,samej⟩ := (mem_cell v P).mp hj; obtain ⟨uE,sameu⟩ := (mem_cell v P).mp hu
  have hx : xt v P o μ e=xt v P o μ t := ((D.owns e he).symm.trans ((congrArg D.ξ aj).trans (D.owns j jE))).trans samej.1
  exact ⟨hx,(tquad v P D he uE cu (hx.trans sameu.1.symm)).trans sameu.2.1,(c_same v P cu).trans sameu.2.2.2⟩

lemma bz_tag (D:Scale v P E o s μ) {e f:I} (he:e∈E) (hf:f∈E) : bt v P s o μ e=bt v P s o μ f ↔ v (P.bz e-P.bz f)<v μ :=
  close_tag v D.nonzero (D.bbound e he) (D.bbound f hf)
lemma cz_tag (D:Scale v P E o s μ) {e f:I} (he:e∈E) (hf:f∈E) : ct v P s o μ e=ct v P s o μ f ↔ v (P.cz e-P.cz f)<v μ :=
  close_tag v D.nonzero (D.cbound e he) (D.cbound f hf)

/-- A middle-site-only exit is at the full present displacement from ANY
retained pole of that role, even absent a global separation margin. -/
theorem only_b (D:Chart v P E o s γ μ) {e t:I} (he:e∈E) (ht:t∈E)
    (lost:e∉cell v P s o γ μ E t) (a:Persists P.a (cell v P s o γ μ E t) e) (c:Persists P.c (cell v P s o γ μ E t) e) :
    ∀j∈cell v P s o γ μ E t,v (P.bz e-P.bz j)=v μ := by
  obtain ⟨hx,hy,hc⟩ := ac_pin v P D he ht a c
  intro j hj; obtain ⟨hE,same⟩ := (mem_cell v P).mp hj
  refine le_antisymm (in_ball v (D.sz.bbound e he) (D.sz.bbound j hE)) (le_of_not_gt fun h ↦ lost ?_)
  exact (mem_cell v P).mpr ⟨he,hx,hy,((bz_tag v P D.sz he hE).mpr h).trans same.2.2.1,hc⟩

theorem only_c (D:Chart v P E o s γ μ) {e t:I} (he:e∈E) (ht:t∈E)
    (lost:e∉cell v P s o γ μ E t) (a:Persists P.a (cell v P s o γ μ E t) e) (b:Persists P.b (cell v P s o γ μ E t) e) :
    ∀j∈cell v P s o γ μ E t,v (P.cz e-P.cz j)=v μ := by
  obtain ⟨hx,hy,hb⟩ := ab_pin v P D he ht a b
  intro j hj; obtain ⟨hE,same⟩ := (mem_cell v P).mp hj
  refine le_antisymm (in_ball v (D.sz.cbound e he) (D.sz.cbound j hE)) (le_of_not_gt fun h ↦ lost ?_)
  exact (mem_cell v P).mpr ⟨he,hx,hy,hb,((cz_tag v P D.sz he hE).mpr h).trans same.2.2.2⟩

/-- The unique common double root also holds on a crossed pair of
persistent labels: their intercepts are forced from the common child
height. No matching incidence between their actual child witnesses. -/
theorem no_a_exit [NeZero (2:Residue v)] (D:Chart v P E o s γ μ) {e t:I} (he:e∈E) (ht:t∈E) (tan:Tangent v P s o μ t)
    (b:Persists P.b (cell v P s o γ μ E t) e) (c:Persists P.c (cell v P s o γ μ E t) e) : e∈cell v P s o γ μ E t := by
  obtain ⟨i,hi,hb⟩ := b; obtain ⟨j,hj,hc⟩ := c
  obtain ⟨iE,si⟩ := (mem_cell v P).mp hi; obtain ⟨jE,sj⟩ := (mem_cell v P).mp hj
  let b := bt v P s o μ; let c := ct v P s o μ; let x := xt v P o μ; let y := yt v P s γ μ
  let r := red v (s-o)
  have hr : r≠0 := fun hz ↦ ((red_zero_iff v D.sz.unit.le).mp hz).ne D.sz.unit
  let L e := PolarSecant.score true (D.hb (P.b e)) r (b e)
  let Q e := PolarSecant.score false (D.hc (P.c e)) r (c e)
  have eqb : L e=L i := by dsimp only [L,b,bt,Family.bz]; rw [hb]
  have eqc : Q e=Q j := by dsimp only [Q,c,ct,Family.cz]; rw [hc]
  have b₀ : b e=b t := (b_same v P hb).trans si.2.2.1
  have c₀ : c e=c t := (c_same v P hc).trans sj.2.2.2
  have hL f (hf:f∈E) : y f=L f (x f) := D.line f hf
  have hQ f (hf:f∈E) : y f=Q f (x f) := D.quad f hf
  have hxt : L e (x t)=Q e (x t) := by
    rw [eqb,eqc]; exact (congrArg (L i) si.1.symm).trans ((hL i iE).symm.trans (si.2.1.trans (sj.2.1.symm.trans ((hQ j jE).trans (congrArg (Q j) sj.1)))))
  have tag' : b e+c e=2*x t := by rw [b₀,c₀]; exact tan
  have hx : x e=x t := PolarSecant.unique_tangent_hit hr ((PolarSecant.tangent_tags hr).mpr tag') hxt ((hL e he).symm.trans (hQ e he))
  exact (mem_cell v P).mpr ⟨he,hx,(tline v P D he iE hb (hx.trans si.1.symm)).trans si.2.1,b₀,c₀⟩

end Erdos104.ParabolicFiber
