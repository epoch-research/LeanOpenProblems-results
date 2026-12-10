import Submission.Light.PLGeometry

/-! # Cut-frame compiler: one or two shortened peripheral positions

Given a structural certificate and a backed core, all key-fibre bounds, port
adjacencies, side tests, root and port separation follow in the actual host.
-/
namespace PP.PL
open Finset
noncomputable section
open Classical
local instance frameFinDecEq (n : ℕ) : DecidableEq (Fin n) := fun _ _ => propDecidable _
local instance frameProdDecEq {V : Type} : DecidableEq (V×V) := fun _ _ => propDecidable _
local instance frameFunDecEq {V Y : Type} : DecidableEq (V→Y) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} {W : Foot T P} {D : Middle T} {K : ℕ} {w : Host K} {S : Finset (Restr W w)}

/-- One actual connector, with its adjacent port in Q. -/
theorem state_one (A : Backed W w S) (L : FixedQ W D) {r a t : ℕ} (F : Fringe W L.Q Unit r)
    (z : L.Q) (hz : ∀ x : D.X, z≠L.rep x) (adj : Touch T z.val.val (F.key ()).val)
    (countQ : (S.image L.restrict).card ≤ w.n*(K*w.d)^a)
    (countPin : ∀ v, (slice S (fun x => x z.val) v).card ≤ (K*w.d)^(a+r+1))
    (re : ∀ x∈S, D.Restores w.G t (fun _ => x (F.key ())) (L.values (L.restrict x))) :
    Nonempty (OneState D W t a r w S) := by
  refine ⟨{ Q := (L.Q → Fin w.n), π := L.restrict, key := fun x => x (F.key ()), port := fun q => q z, xs := L.values,
            side := flipN (depth T z.val.val) w.b, hQ := countQ, mult := ?_, hat := countPin,
            adj := fun x hx => A.edge x hx _ _ adj, shade := ?_, geom := ?_, restore := re }⟩
  · intro j _ v _
    apply le_trans _ (fringe_bound F A j (fun _ => v))
    apply card_le_card; intro x hx; obtain ⟨h,h'⟩ := mem_slice.mp hx
    exact mem_slice.mpr ⟨h,funext fun i => i.rec h'⟩
  · intro j hj; obtain ⟨x,hx,rfl⟩ := mem_image.mp hj; exact A.shade x hx _
  · intro j hj; have h := L.geom A hj; exact ⟨h.1,h.2.1,by simpa only [mem_image] using h.2.2 z hz⟩

/-- Two actual keys indexed by false=left and true=right. For r=2 both
peripheral leaves can vary; none is wrongly identified with a true cut hub. -/
theorem state_two (A : Backed W w S) (L : FixedQ W D) {r a t u : ℕ} (F : Fringe W L.Q Bool r)
    (z y : L.Q) (hz : ∀ x : D.X, z≠L.rep x) (hy : ∀ x : D.X, y≠L.rep x) (hzy : z≠y)
    (adjL : Touch T z.val.val (F.key false).val) (adjR : Touch T y.val.val (F.key true).val)
    (countQ : (S.image L.restrict).card ≤ w.n*(K*w.d)^a)
    (pinL : ∀ v, (slice S (fun x => x z.val) v).card ≤ (K*w.d)^(a+r+2))
    (pinR : ∀ v, (slice S (fun x => x y.val) v).card ≤ (K*w.d)^(a+r+2))
    (re : ∀ x∈S, D.Restores w.G t (fun p => if p=.hub u then x (F.key false) else x (F.key true)) (L.values (L.restrict x))) :
    Nonempty (TwoState D W u t a r w S) := by
  refine ⟨{ Q := (L.Q → Fin w.n), π := L.restrict, key := fun x => (x (F.key false),x (F.key true)),
            z := fun q => q z, y := fun q => q y, xs := L.values,
            leftSide := flipN (depth T z.val.val) w.b, rightSide := flipN (depth T y.val.val) w.b,
            hQ := countQ, mult := ?_, hatL := pinL, hatR := pinR,
            adj := fun x hx => ⟨A.edge x hx _ _ adjL,A.edge x hx _ _ adjR⟩,
            shade := ?_, geom := ?_, restore := re }⟩
  · intro j _ v _
    apply le_trans _ (fringe_bound F A j (fun i => if i then v.2 else v.1))
    apply card_le_card; intro x hx; obtain ⟨h,h'⟩ := mem_slice.mp hx
    apply mem_slice.mpr; refine ⟨h,funext ?_⟩
    intro i; cases i
    · exact congrArg Prod.fst h'
    · exact congrArg Prod.snd h'
  · intro j hj; obtain ⟨x,hx,rfl⟩ := mem_image.mp hj; exact ⟨A.shade x hx _,A.shade x hx _⟩
  · intro j hj; have h := L.geom A hj
    refine ⟨h.1,h.2.1,by simpa only [mem_image] using h.2.2 z hz,by simpa only [mem_image] using h.2.2 y hy,?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact fun eq => hzy (Subtype.ext (A.inj x hx eq))

end
end PP.PL
