import FormalConjecturesUtil

/-!
# Finite affine prefix charts of coalescent centers

One vertical slot and two finite-slope slots have unary leading directions.
At the largest scale of *any* nonsingleton restricted mark set, each site
becomes an exact affine residue line (or a vertical line). Marked centers
give the genuine position partition. Neither discrete values, a uniformizer,
an Archimedean comparison, nor a bound on the number of prefix levels is used.
-/

noncomputable section
open Finset
namespace Erdos104.PrefixGeometry
variable {F G E : Type*} [Field F] [LinearOrderedCommGroupWithZero G]

abbrev O (v : Valuation F G) := ↥v.valuationSubring
abbrev K (v : Valuation F G) := IsLocalRing.ResidueField (O v)
abbrev red (v : Valuation F G) : O v →+* K v := IsLocalRing.residue (O v)

lemma red_eq {v : Valuation F G} {x y : O v} : red v x=red v y ↔ v ((x:F)-y)<1 := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  rfl

/-- A translated isotropic chart measured in an *actual field element* `scale`. -/
structure Box (v : Valuation F G) (M : Finset E) (z w : E → F) where
  origin : E
  origin_mem : origin ∈ M
  scale : F
  scale_ne : scale ≠ 0
  x : E → O v
  y : E → O v
  hx : ∀ e ∈ M, (x e : F) = (z e-z origin)/scale
  hy : ∀ e ∈ M, (y e : F) = (w e-w origin)/scale

namespace Box
variable {v : Valuation F G} {M : Finset E} {z w : E → F} (B : Box v M z w)

def pos (e : E) : K v × K v := (red v (B.x e),red v (B.y e))

private lemma scalediff {s : F} {x : E → O v} {f : E → F} {i : E}
    (h : ∀ e ∈ M, (x e : F) = (f e-f i)/s) {e e' : E} (he : e ∈ M) (hf : e' ∈ M) :
    (x e : F)-(x e' : F)=(f e-f e')/s := by rw [h e he,h e' hf,← sub_div]; ring

lemma fst_eq {e e' : E} (he : e ∈ M) (hf : e' ∈ M) :
    (B.pos e).1 = (B.pos e').1 ↔ v (z e-z e')<v B.scale := by
  rw [pos, pos, red_eq,scalediff B.hx he hf,v.map_div,div_lt_one₀ (v.pos_iff.mpr B.scale_ne)]

lemma snd_eq {e e' : E} (he : e ∈ M) (hf : e' ∈ M) :
    (B.pos e).2 = (B.pos e').2 ↔ v (w e-w e')<v B.scale := by
  rw [pos, pos, red_eq,scalediff B.hy he hf,v.map_div,div_lt_one₀ (v.pos_iff.mpr B.scale_ne)]

lemma gap_bound {e e' : E} (he : e ∈ M) (hf : e' ∈ M) :
    max (v (z e-z e')) (v (w e-w e')) ≤ v B.scale := by
  have bound {x : E → O v} {f : E → F} (hx : ∀ e ∈ M, (x e : F) = (f e-f B.origin)/B.scale) :
      v (f e-f e') ≤ v B.scale := by
    rw [← div_le_one₀ (v.pos_iff.mpr B.scale_ne),← v.map_div,← scalediff hx he hf]
    exact (v.map_sub ..).trans (max_le (x e).2 (x e').2)
  exact max_le (bound B.hx) (bound B.hy)

lemma affine_iff (s : O v) {e e' : E} (he : e ∈ M) (hf : e' ∈ M) :
    (B.pos e).2 - red v s*(B.pos e).1 = (B.pos e').2-red v s*(B.pos e').1 ↔
      v ((w e-w e')-(s:F)*(z e-z e'))<v B.scale := by
  change red v (B.y e) - red v s*red v (B.x e) = red v (B.y e') - red v s*red v (B.x e') ↔ _
  rw [← map_mul,← map_mul,← map_sub,← map_sub,red_eq]
  change v (((B.y e :F)-(s:F)* B.x e)-((B.y e' :F)-(s:F)*B.x e')) <1 ↔ _
  rw [B.hy e he,B.hx e he,B.hy e' hf,B.hx e' hf]
  have eq : ((w e - w B.origin)/B.scale - (s:F)*((z e-z B.origin)/B.scale)) -
      ((w e'-w B.origin)/B.scale - (s:F)*((z e'-z B.origin)/B.scale)) =
      ((w e-w e')-(s:F)*(z e-z e'))/B.scale := by ring
  rw [eq,v.map_div,div_lt_one₀ (v.pos_iff.mpr B.scale_ne)]

end Box

/-- Every finite nonsingleton configuration of distinct centers admits a
nontrivial first-difference chart. All smaller-scale positions are actual
residue classes; collapsing a field unit would not pass this assertion. -/
theorem nontrivial_box (v : Valuation F G) (M : Finset E) (z w : E → F)
    (hs : 1<M.card) (hinj : Set.InjOn (fun e ↦ (z e,w e)) (M:Set E)) :
    ∃ B : Box v M z w, ∃ e ∈ M, B.pos e ≠ B.pos B.origin := by
  classical
  obtain ⟨o,ho,t,ht,hot⟩ := one_lt_card.mp hs
  let pool := (M.image (fun e ↦ z e-z o)) ∪ (M.image (fun e ↦ w e-w o))
  have hz e (he : e ∈ M) : z e-z o ∈ pool := mem_union_left _ (mem_image_of_mem _ he)
  have hw e (he : e ∈ M) : w e-w o ∈ pool := mem_union_right _ (mem_image_of_mem _ he)
  obtain ⟨s,hs',hmax⟩ := pool.exists_max_image v ⟨_, hz o ho⟩
  have sn : s ≠ 0 := by
    rintro rfl
    have bad₁ := hmax _ (hz t ht); have bad₂ := hmax _ (hw t ht)
    simp only [v.map_zero, nonpos_iff_eq_zero, v.zero_iff, sub_eq_zero] at bad₁ bad₂
    exact hot (hinj ho ht (Prod.ext bad₁.symm bad₂.symm))
  let sc (x : F) : O v := if h : v (x/s) ≤ 1 then ⟨x/s,h⟩ else 0
  have spec x (hx : x ∈ pool) : (sc x:F)=x/s := by
    have h : v (x/s) ≤ 1 := by rw [v.map_div,div_le_one₀ (v.pos_iff.mpr sn)]; exact hmax x hx
    simp only [sc,dif_pos h]
  let B : Box v M z w := ⟨o,ho,s,sn, (fun e ↦ sc (z e-z o)),(fun e ↦ sc (w e-w o)),
    fun e he ↦ spec _ (hz _ he),fun e he ↦ spec _ (hw _ he)⟩
  refine ⟨B,?_⟩
  rcases mem_union.mp hs' with h | h
  · obtain ⟨e,he,eq⟩ := mem_image.mp h
    refine ⟨e,he,fun h ↦ ?_⟩
    have hk : v (z e-z o)<v s := (B.fst_eq he ho).mp (congrArg Prod.fst h)
    exact (congrArg v eq).not_lt hk
  · obtain ⟨e,he,eq⟩ := mem_image.mp h
    refine ⟨e,he,fun h ↦ ?_⟩
    have hk : v (w e-w o)<v s := (B.snd_eq he ho).mp (congrArg Prod.snd h)
    exact (congrArg v eq).not_lt hk

/-- Global site labels and finite-valued slope representatives. Geometric
secant accuracy may be asserted on a subset only. -/
structure Data (v : Valuation F G) (E A B C : Type*) where
  z : E → F
  w : E → F
  a : E → A
  b : E → B
  c : E → C
  sA : A → O v
  sB : B → O v

namespace Data
variable {v : Valuation F G} {A B C : Type*} (D : Data v E A B C)

/-- Radius of the smallest isotropic valuation ball containing two centers. -/
def gap (e f : E) : G := max (v (D.z e-D.z f)) (v (D.w e-D.w f))

/-- First-jet secant hypothesis at every pair of distinct marked centers on
the same site. The error is compared to THAT pair's gap, not to a single
ambient radius; hence all restrictions preserve it, regardless of depth. -/
structure Secants (M : Finset E) : Prop where
  a : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → D.a e=D.a f →
    v ((D.w e-D.w f)-(D.sA (D.a e):F)*(D.z e-D.z f)) < D.gap e f
  b : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → D.b e=D.b f →
    v ((D.w e-D.w f)-(D.sB (D.b e):F)*(D.z e-D.z f)) < D.gap e f
  c : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → D.c e=D.c f → v (D.z e-D.z f) < D.gap e f

lemma Secants.mono {M N : Finset E} (h : D.Secants M) (hN : N ⊆ M) : D.Secants N :=
  ⟨fun _ he _ hf ↦ h.a _ (hN he) _ (hN hf),fun _ he _ hf ↦ h.b _ (hN he) _ (hN hf),
    fun _ he _ hf ↦ h.c _ (hN he) _ (hN hf)⟩

/-- An exact chart of original marks, with unary affine/vertical scores. -/
structure Atlas (M : Finset E) where
  box : Box v M D.z D.w
  different : ∃ e ∈ M, box.pos e ≠ box.pos box.origin
  iA : A → K v
  iB : B → K v
  absc : C → K v
  chartA : ∀ e ∈ M, (box.pos e).2 = red v (D.sA (D.a e))*(box.pos e).1 + iA (D.a e)
  chartB : ∀ e ∈ M, (box.pos e).2 = red v (D.sB (D.b e))*(box.pos e).1 + iB (D.b e)
  chartC : ∀ e ∈ M, (box.pos e).1 = absc (D.c e)

private lemma unary {L T : Type*} [Zero T] (M : Finset E) (role : E → L) (val : E → T)
    (h : ∀ e ∈ M, ∀ f ∈ M, role e=role f → val e=val f) :
    ∃ c : L → T, ∀ e ∈ M, val e=c (role e) := by
  classical
  let C : L → T := fun i ↦ if h : ∃ e ∈ M, role e=i then val h.choose else 0
  refine ⟨C,fun e he ↦ ?_⟩
  have hh : ∃ f ∈ M, role f=role e := ⟨e,he,rfl⟩
  rw [show C (role e)=val hh.choose by simp only [C,dif_pos hh]]
  exact h e he _ hh.choose_spec.1 hh.choose_spec.2.symm

private theorem affine_offset {S : Type*} {z w : E → F} {M : Finset E} (box : Box v M z w) (u : E → S) (m : S → O v)
      (hu : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → u e=u f →
        v ((w e-w f)-(m (u e):F)*(z e-z f)) < max (v (z e-z f)) (v (w e-w f))) :
      ∃ off : S → K v, ∀ e ∈ M, (box.pos e).2 = red v (m (u e))*(box.pos e).1+off (u e) := by
    obtain ⟨off,hoff⟩ := unary M u (fun e ↦ (box.pos e).2-red v (m (u e))*(box.pos e).1) (by
      intro e he f hf eq
      by_cases ee : e=f
      · rw [ee]
      rw [← eq]; exact (box.affine_iff _ he hf).mpr ((hu e he f hf ee eq).trans_le (box.gap_bound he hf)))
    exact ⟨off,fun e he ↦ by linear_combination hoff _ he⟩

/-- Creates the actual next residue split at any nonsingleton node with
injectively placed centers. Offsets, but NOT slope classes, depend on the node. -/
theorem split {M : Finset E} (hM : 1<M.card) (hi : Set.InjOn (fun e ↦ (D.z e,D.w e)) (M:Set E))
    (hs : D.Secants M) : Nonempty (D.Atlas M) := by
  obtain ⟨box,hneq⟩ := nontrivial_box v M D.z D.w hM hi
  obtain ⟨ia,ha⟩ := affine_offset box D.a D.sA hs.a
  obtain ⟨ib,hb⟩ := affine_offset box D.b D.sB hs.b
  obtain ⟨ic,hc⟩ := unary M D.c (fun e ↦ (box.pos e).1) (by
    intro e he f hf eq
    by_cases hh : e=f
    · rw [hh]
    exact (box.fst_eq he hf).mpr ((hs.c e he f hf hh eq).trans_le (box.gap_bound he hf)))
  exact ⟨box,hneq,ia,ib,ic,ha,hb,hc⟩

namespace Atlas
variable {D : Data v E A B C} {M : Finset E} (L : D.Atlas M)

open Classical in
def child (p : K v × K v) : Finset E := M.filter (fun e ↦ L.box.pos e = p)

lemma mem_child {e : E} {p : K v × K v} : e ∈ L.child p ↔ e ∈ M ∧ L.box.pos e = p := by classical exact mem_filter

lemma child_ssubset (p : K v × K v) : L.child p ⊂ M := by
  classical
  obtain ⟨e,he,hp⟩ := L.different
  apply filter_ssubset.mpr
  by_cases h : L.box.pos L.box.origin=p
  · exact ⟨e,he,fun eq ↦ hp (eq.trans h.symm)⟩
  · exact ⟨_,L.box.origin_mem,h⟩

private lemma aff_unique {T : Type*} [Field T] {a b x x' y y' c d : T} (hab : a ≠ b)
    (hy : y=a*x+c) (hy' : y'=a*x'+c) (hw : y=b*x+d) (hw' : y'=b*x'+d) :
    (x,y)=(x',y') := by
  have eq : (a-b)*(x-x')=0 := by linear_combination -hy+hy'+hw-hw'
  have h := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hab))
  exact Prod.ext h (by rw [hy,hy',h])

/-- If at least two of the three labels already occur at the position child,
the true center itself belongs to that child. Only the slopes of the actual
marked A,B pair need be transverse. -/
theorem two_persistent (p : K v × K v) {e : E} (he : e ∈ M)
    (htrans : red v (D.sA (D.a e)) ≠ red v (D.sB (D.b e)))
    (h : ((∃ i ∈ L.child p, D.a i=D.a e) ∧ (∃ j ∈ L.child p, D.b j=D.b e)) ∨
      ((∃ i ∈ L.child p, D.a i=D.a e) ∧ (∃ j ∈ L.child p, D.c j=D.c e)) ∨
      ((∃ i ∈ L.child p, D.b i=D.b e) ∧ (∃ j ∈ L.child p, D.c j=D.c e))) : e ∈ L.child p := by
  apply L.mem_child.mpr; refine ⟨he,?_⟩
  have ha (h : ∃ i ∈ L.child p, D.a i=D.a e) : p.2 = red v (D.sA (D.a e))*p.1+L.iA (D.a e) := by
    obtain ⟨i,hi,eq⟩ := h; obtain ⟨hi,hp⟩ := L.mem_child.mp hi
    simpa only [eq,hp] using L.chartA i hi
  have hb (h : ∃ i ∈ L.child p, D.b i=D.b e) : p.2 = red v (D.sB (D.b e))*p.1+L.iB (D.b e) := by
    obtain ⟨i,hi,eq⟩ := h; obtain ⟨hi,hp⟩ := L.mem_child.mp hi
    simpa only [eq,hp] using L.chartB i hi
  have hc (h : ∃ i ∈ L.child p, D.c i=D.c e) : (L.box.pos e).1=p.1 := by
    obtain ⟨i,hi,eq⟩ := h; obtain ⟨hi,hp⟩ := L.mem_child.mp hi
    rw [← hp, L.chartC e he,L.chartC i hi,eq]
  rcases h with hh|hh|hh
  · exact aff_unique htrans (L.chartA e he) (ha hh.1) (L.chartB e he) (hb hh.2)
  · exact Prod.ext (hc hh.2) (by rw [L.chartA e he, ha hh.1,hc hh.2])
  · exact Prod.ext (hc hh.2) (by rw [L.chartB e he, hb hh.1,hc hh.2])

/-- In a three-fixed-direction chart the node split is exactly an additive
score relation on the three unary offsets. Two of its offsets determine the
position (the third is their sum). -/
theorem three_fixed {a b : K v} (hab : a≠b)
    (ha : ∀ e ∈ M, red v (D.sA (D.a e))=a) (hb : ∀ e ∈ M, red v (D.sB (D.b e))=b) :
    (∀ e ∈ M, L.iA (D.a e) + (-L.iB (D.b e)) = (b-a)*L.absc (D.c e)) ∧
    (∀ e ∈ M, ∀ f ∈ M, L.box.pos e = L.box.pos f ↔ L.iA (D.a e)=L.iA (D.a f) ∧ L.iB (D.b e)=L.iB (D.b f)) := by
  have ha' e (he : e ∈ M) := ha e he ▸ L.chartA e he
  have hb' e (he : e ∈ M) := hb e he ▸ L.chartB e he
  constructor
  · intro e he; rw [← L.chartC e he]; linear_combination -ha' e he+hb' e he
  intro e he f hf
  constructor
  · intro h; have ha₁ := ha' e he; have hb₁ := hb' e he; rw [h] at ha₁ hb₁
    exact ⟨add_left_cancel (ha₁.symm.trans (ha' f hf)),add_left_cancel (hb₁.symm.trans (hb' f hf))⟩
  · rintro ⟨h₁,h₂⟩
    exact aff_unique hab (ha' e he) (h₁ ▸ ha' f hf) (hb' e he) (h₂ ▸ hb' f hf)

end Atlas
end Data

end Erdos104.PrefixGeometry
end
