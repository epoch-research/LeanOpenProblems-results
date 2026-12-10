import Submission.SeedCoords12

/-! Honest affine and ternary homogeneous catalogs on any selected
incidence piece, over any subfield carrying the physical coordinates.
All pair-span caps, not just old marked-line caps, are retained. -/
namespace Erdos101.AffineSource12
open PrimaryGeo12 SeedCoords12
variable {E L F : Type*} [Field F]

structure Source (p:L→F×F) (u:E→Fin 4→L) : Prop where
  injective : Function.Injective p
  distinct (e) : Function.Injective (u e)
  linear {e f : E} {l k : L} : l≠k → l∈Set.range (u e) → k∈Set.range (u e) →
    l∈Set.range (u f) → k∈Set.range (u f) → e=f
  trace (e) {i j : Fin 4} : i≠j → ∀l, l∈Set.range (u e) ↔ p l∈line[F,p (u e i),p (u e j)]
  cap {a b : L} : a≠b → ∀B:Finset L,(∀l∈B,p l∈line[F,p a,p b]) → B.card≤4

/-- Instantiation from the actual ordered-field finite-patch realization;
uses all marked slots simultaneously and no Archimedean assumption. -/
theorem named [LinearOrder F] [IsStrictOrderedRing F] {w:E×Fin 4→F×F} (Z : FinitelyDrawn w)
    {I:L→E→Prop} (N:Names w I) : Source (fun l=>w (N.repr l)) (fun e i=>N.id (e,i)) := by
  let p (l:L) := w (N.repr l)
  have hp : Function.Injective p := fun l k h => by simpa only [N.id_repr] using (N.same _ _).2 h
  have hi (e:E) : Function.Injective (fun i=>w (e,i)) := by
    intro i j h; rcases lt_trichotomy i j with g|g|g
    · exact ((Z.ordered e e g).ne (congrArg Prod.fst h)).elim
    · exact g
    · exact ((Z.ordered e e g).ne (congrArg Prod.fst h.symm)).elim
  let u (e:E) (i:Fin 4) := N.id (e,i)
  have eval (e:E) (i:Fin 4) : p (u e i)=w (e,i) := N.repr_point _
  have inc (e:E) (l:L) : l∈Set.range (u e) ↔ p l∈line[F,w (e,0),w (e,1)] := by
    constructor
    · rintro ⟨i,rfl⟩; rw [eval]; exact (Z.trace e e i).2 rfl
    · intro h; have hh := (Z.exact_trace e).le ⟨h,Set.mem_range_self _⟩
      obtain ⟨i,he⟩ := hh; exact ⟨i,hp ((eval _ _).trans he)⟩
  refine ⟨hp,fun e i j h=>hi e ((N.same _ _).mp h),?_,?_,?_⟩
  · intro e f l k h lhe khe lhf khf
    apply Z.line_injective
    have hpl := hp.ne h
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ((inc _ _).mp lhe) ((inc _ _).mp khe) hpl).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne ((inc _ _).mp lhf) ((inc _ _).mp khf) hpl)
  · intro e i j h l
    change l∈Set.range (u e) ↔ p l∈line[F,p (u e i),p (u e j)]
    rw [eval,eval,affineSpan_pair_eq_of_mem_of_mem_of_ne ((Z.trace e e i).mpr rfl) ((Z.trace e e j).mpr rfl) ((hi e).ne h)]
    exact inc e l
  · intro a b _ B lineB
    classical
    have hch (z) (hz:z∈B.image p) : z∈line[F,p a,p b] := by
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hz; exact lineB _ hl
    have col : Collinear F (↑(B.image p):Set (F×F)) := by
      refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p a,p b-p a,?_⟩
      intro z hz; obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hch z hz)
      refine ⟨t,?_⟩; rw [AffineMap.lineMap_apply_module,sub_smul,one_smul,smul_sub,vadd_eq_add]; abel
    simpa only [Finset.card_image_of_injective _ hp] using Z.cap (B.image p) (fun z hz=>by
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz; exact Set.mem_range_self _) col

variable {J L' G : Type*} [Field G]

def map2 (f : G→+*F) (z:G×G) : F×F := (f z.1,f z.2)

theorem map_mem_iff (f : G→+*F) {p q z:G×G} (hp:p≠q) :
    z∈line[G,p,q] ↔ map2 f z∈line[F,map2 f p,map2 f q] := by
  have inj : Function.Injective (map2 f) := fun _ _ h=>Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  rw [←orient_zero_iff hp,←orient_zero_iff (inj.ne hp)]
  rw [←map_eq_zero_iff f f.injective (x:=orient p q z)]
  simp [map2,orient]

/-- Restrict from all retained rows to a closed component and to its own
raw-coordinate subfield. `f` is the evaluation of that subfield in the
original ordered primary field. Neither order nor real faithfulness of any
other embedding of the whole ordered field is required. -/
theorem restrict {p:L→F×F} {u:E→Fin 4→L} (Z:Source p u) (f:G→+*F)
    (a:J↪E) (b:L'↪L) (p':L'→G×G) (u':J→Fin 4→L')
    (point : ∀l,map2 f (p' l)=p (b l)) (tag : ∀e i,b (u' e i)=u (a e) i) : Source p' u' := by
  have inj : Function.Injective p' := fun l k h=>b.injective (Z.injective ((point _).symm.trans ((congrArg _ h).trans (point _))))
  have sl (e:J) : Function.Injective (u' e) := fun i j h=> Z.distinct _ ((tag _ _).symm.trans ((congrArg _ h).trans (tag _ _)))
  have mem (e:J) (x:L') : x∈Set.range (u' e) ↔ b x∈Set.range (u (a e)) := by
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i,(tag e i).symm⟩
    · rintro ⟨i,he⟩; exact ⟨i,b.injective ((tag _ _).trans he)⟩
  have line (x y z:L') (h:x≠y) : p' z∈line[G,p' x,p' y] ↔ p (b z)∈line[F,p (b x),p (b y)] := by
    simpa only [point] using map_mem_iff f (z:=p' z) (inj.ne h)
  refine ⟨inj,sl,fun h h1 h2 h3 h4=>a.injective (Z.linear (b.injective.ne h) ((mem _ _).mp h1)
    ((mem _ _).mp h2) ((mem _ _).mp h3) ((mem _ _).mp h4)),?_,?_⟩
  · intro e i j h l
    rw [line _ _ _ ((sl _).ne h),tag,tag,mem]; exact Z.trace _ h _
  · intro x y h B hc
    have hh := Z.cap (b.injective.ne h) (B.map b) (by
      intro l hl; obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hl; exact (line x y _ h).mp (hc _ hv))
    simpa only [Finset.card_map] using hh

/-- Standard affine representatives, independent of choices of lifts. -/
def hom (p:F×F) : Fin 3→F := ![p.1,p.2,1]
@[simp] theorem hom_last (p:F×F) : hom p 2=1 := rfl

theorem hom_apart {p q : F×F} (h:p≠q) (c:F) : hom p ≠ c • hom q := by
  intro hh
  have c1 : 1=c*(1:F) := congrFun hh 2
  simp only [mul_one] at c1
  subst c
  simp only [one_smul] at hh
  exact h (Prod.ext (congrFun hh 0) (congrFun hh 1))

theorem in_hom (p q z:F×F) : z∈line[F,p,q] ↔ ∃a b:F,hom z=a • hom p + b • hom q := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩; refine ⟨1-t,t,?_⟩
    ext j; fin_cases j <;> simp [hom,AffineMap.lineMap_apply_module]
  · rintro ⟨a,b,hh⟩
    have sum : (1:F)=a+b := by simpa [hom] using congrFun hh 2
    have h0 : z.1=a*p.1+b*q.1 := congrFun hh 0
    have h1 : z.2=a*p.2+b*q.2 := congrFun hh 1
    refine ⟨b,Prod.ext ?_ ?_⟩ <;> simp [AffineMap.lineMap_apply_module] <;>
        first | linear_combination -h0+sum*p.1 | linear_combination -h1+sum*p.2

end Erdos101.AffineSource12
