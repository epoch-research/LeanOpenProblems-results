import Submission.RealMarkQuota

/-! # Additive quota in four independent label universes

The common role type used for the tile is the type of actual physical sites,
not a sum of the three original label types. All lifts are performed only on
true active images. This lets subcharts use unrelated types for A, B, C, E.
-/
noncomputable section
open Finset
namespace Erdos104.RealMark
open AdditiveStatic
universe g e a b c

variable {G:Type g} [AddCommGroup G]

private def liftTag {I:Type*} (S:Finset I) (p:I→ℂ) (f:I→G) : ℂ→G :=
  Function.extend (fun i:S => p i.val) (fun i:S => f i.val) (fun _ => 0)

private lemma liftTag_eq {I:Type*} {S:Finset I} {p:I→ℂ} (hp:Set.InjOn p S) (f:I→G) {j} (hj:j∈S) :
    liftTag S p f (p j)= f j := by
  have hi : Function.Injective (fun i:S => p i.val) := fun i k h => Subtype.ext (hp i.prop k.prop h)
  exact hi.extend_apply _ _ ⟨j,hj⟩

open scoped Classical in
private lemma liftTag_inj {I:Type*} {S:Finset I} {p:I→ℂ} (hp:Set.InjOn p S) {f:I→G} (hf:Set.InjOn f S) :
    Set.InjOn (liftTag S p f) (S.image p) := by
  intro x hx y hy eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [liftTag_eq hp _ hi,liftTag_eq hp _ hj] at eq; exact congrArg p (hf hi hj eq)

variable {E:Type e} {A:Type a} {B:Type b} {C:Type c}

open scoped Classical in
/-- Usual three-role ambient assumptions compatible with the scalar-score
adapter. The disjointness guard is only tested on ACTUAL marked flags. -/
structure Placed (M:Finset E) (a:E→A) (b:E→B) (c:E→C) (q:E→ℂ) (pa:A→ℂ) (pb:B→ℂ) (pc:C→ℂ) : Prop where
  qinj : Set.InjOn q M
  ainj : Set.InjOn pa (M.image a)
  binj : Set.InjOn pb (M.image b)
  cinj : Set.InjOn pc (M.image c)
  colors : ∀e∈M, ∀f∈M, pa (a e)≠pb (b f) ∧ pa (a e)≠pc (c f) ∧ pb (b e)≠pc (c f)
  hits : ∀e∈M, dist (pa (a e)) (q e)=1 ∧ dist (pb (b e)) (q e)=1 ∧ dist (pc (c e)) (q e)=1

abbrev names (pa:A→ℂ) (pb:B→ℂ) (pc:C→ℂ) (a:E→A) (b:E→B) (c:E→C) (e:E) : Fin 3→ℂ :=
  ![pa (a e),pb (b e),pc (c e)]

variable {M:Finset E} {a:E→A} {b:E→B} {c:E→C} {pa:A→ℂ} {pb:B→ℂ} {pc:C→ℂ} {q:E→ℂ}

lemma Placed.proper (P : Placed M a b c q pa pb pc) : Proper M (names pa pb pc a b c) (fun _ z => z) q where
  center := P.qinj
  site _ := fun _ _ _ _ h => h
  dist e he r := by fin_cases r <;> first | exact (P.hits e he).1 | exact (P.hits e he).2.1 | exact (P.hits e he).2.2
  sep r s _ hr _ hs h := by
    classical
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr; obtain ⟨f,hf,rfl⟩ := mem_image.mp hs
    rcases P.colors e he f hf with ⟨h1,h2,h3⟩; rcases P.colors f hf e he with ⟨h4,h5,h6⟩
    fin_cases r <;> fin_cases s <;> simp_all [names,Matrix.cons_val_two]

open scoped Classical in
def TriBound (G:Type g) [AddCommGroup G] (N d:ℕ) : Prop :=
  ∀n≥N,∀{E:Type e}{A:Type a}{B:Type b}{C:Type c},∀(M:Finset E)(a:E→A)(b:E→B)(c:E→C)
    (q:E→ℂ)(pa:A→ℂ)(pb:B→ℂ)(pc:C→ℂ), Placed M a b c q pa pb pc →
    (M.image a).card≤n → (M.image b).card≤n → (M.image c).card≤n → ∀x:A→G,∀y:B→G,∀z:C→G,
    Set.InjOn x (M.image a) → Set.InjOn z (M.image c) → (∀e∈M,x (a e)+y (b e)=z (c e)) → d*M.card<n^2

lemma triBound_of_bound {N d:ℕ} (H:Bound.{g,e,0} G N d) : TriBound.{g,e,a,b,c} G N d := by
  classical
  intro n hn E A B C M a b c q pa pb pc P wA wB wC x y z hx hz h
  let f := names pa pb pc a b c
  have a0 : active M f 0 = (M.image a).image pa := by simp only [image_image,active]; rfl
  have a1 : active M f 1 = (M.image b).image pb := by simp only [image_image,active]; rfl
  have a2 : active M f 2 = (M.image c).image pc := by simp only [image_image,active]; rfl
  refine H n hn M f (fun _ z => z) q P.proper ?_ (liftTag (M.image a) pa x) (liftTag (M.image b) pb y) (liftTag (M.image c) pc z) ?_ ?_ ?_
  · intro r
    fin_cases r
    · change (active M f 0).card≤n
      rw [a0]; exact card_image_le.trans wA
    · change (active M f 1).card≤n
      rw [a1]; exact card_image_le.trans wB
    · change (active M f 2).card≤n
      rw [a2]; exact card_image_le.trans wC
  · rw [a0]; exact liftTag_inj P.ainj hx
  · rw [a2]; exact liftTag_inj P.cinj hz
  · intro e he; change liftTag _ _ _ (pa (a e))+liftTag _ _ _ (pb (b e))=liftTag _ _ _ (pc (c e))
    rw [liftTag_eq P.ainj _ (mem_image_of_mem _ he),liftTag_eq P.binj _ (mem_image_of_mem _ he),
      liftTag_eq P.cinj _ (mem_image_of_mem _ he),h _ he]

theorem ordered3 (HQ:StaticQuota ℝ) (d:ℕ) : ∃N,∀ (G:Type g) [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G],TriBound.{g,e,a,b,c} G N d := by
  obtain ⟨N,H⟩ := ordered.{g,e,0} HQ d
  exact ⟨N,fun G _ _ _ => triBound_of_bound (H G)⟩

theorem rational3 (HQ:StaticQuota ℝ) (d:ℕ) : ∃N,∀ (G:Type g) [AddCommGroup G] [Module ℚ G],
    TriBound.{g,e,a,b,c} G N d := by
  obtain ⟨N,H⟩ := rational.{g,e,0} HQ d
  exact ⟨N,fun G _ _ => triBound_of_bound (H G)⟩

end Erdos104.RealMark
