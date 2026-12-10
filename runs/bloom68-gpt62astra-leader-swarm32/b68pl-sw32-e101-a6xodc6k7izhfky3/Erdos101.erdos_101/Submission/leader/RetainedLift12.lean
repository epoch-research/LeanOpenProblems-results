import Submission.ScaleInput12
import Submission.SceneData12

/-! End-to-end deterministic window extraction on one actual decoded
world. The finitely generated coefficient field is the raw coordinate
field of precisely the selected incidence component. -/
namespace Erdos101.WindowScene12
open Board12 PrimaryGeo12 RankRows12 SeedCoords12 Exhaust12
open scoped Classical
variable {E L A D K F Y J : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Nonempty Y]

private theorem core_any {X Y : Type*} [d:DecidableEq Y] {A:X→Finset Y} {O:ℝ→Finset X} {V:ℝ→Finset Y} {a b C:ℝ} {m:ℕ}
    (h:Seed.Ordinal.ScaleInputs A O V a b C m) : ∃ W:DenseWindows A,∀R,W.sites R⊆V R ∧ W.marks R=induced A (O R) (W.sites R) := by
  have eq : d=(fun a b:Y=>Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d; exact h.core

/-- The last deterministic constructor needed by the function-field
route. `scl` is the literal joint finite-window estimate on the selected
component (`Web.scale_inputs`), and `raw` says those selected raw windows
have no mark outside the component. Points are equal, coordinate by
coordinate in the original signed primary field, to each named retained
occurrence. The returned scene produces an actual `LiftData12` by
`Scene.liftData`, with uniform 3*k min true degree, k→∞, and exhaustion
of *every* original chosen site on later subsequences. -/
theorem raw_family (ax:Fin 4→Fin 2→K) (go back:Fin 4→D) (ω:World A D K)
    {t:Fin 4→Rank→ℤ} (leg:Codes.Legal t (rowCode ax go back ω) Y J)
    (cov:Codes.Covered (rowCode ax go back ω)) (atSite:E↪Occ ax go back ω)
    (v:Rank×K→F) (sv:Agrees (sig ω) v) (ad:Admits {x | hot ω x=1} ax v)
    (rows:E→Finset L) (label:E×Fin 4→L) (onto:Function.Surjective label)
    (same:∀a b,label a=label b ↔ idOf (Codes.coherent_decode leg cov) atSite a=idOf (Codes.coherent_decode leg cov) atSite b)
    (listed:∀l e,l∈rows e ↔ ∃i,label (e,i)=l)
    (T : Seed.Telescope (fun l e=>l∈rows e)) (Q:Set E)
    (closed : ∀a b,label a=label b → (a.1∈Q ↔ b.1∈Q))
    (keep:L→Prop) (supp:∀l,keep l ↔ ∃e∈Q,l∈rows e)
    (O:ℝ→Finset E) (V:ℝ→Finset (Subtype keep)) {a b C:ℝ}
    (raw:∀R,∀e∈O R,e∈Q)
    (scl:Seed.Ordinal.ScaleInputs (fun e=>(rows e).subtype keep) O V a b C 4) :
    let loc (e:E) := (atSite e).val
    let M := mask loc ax Q
    let B := IntermediateField.adjoin ℚ (v '' M)
    Algebra.EssFiniteType ℚ B ∧
    (∃seed:Finset (Rank×K),(seed:Set _)⊆M ∧ IntermediateField.adjoin ℚ (v '' (seed:Set _))=B) ∧
    ∃ (W:DenseWindows (fun e=>(rows e).subtype keep)) (S:Sample W) (scene:Scene S B),
      (∀R,W.sites R⊆V R ∧ W.marks R=induced (fun e=>(rows e).subtype keep) (O R) (W.sites R)) ∧
      ∀e∈Q,∀i,∀l:Subtype keep,label (e,i)=l.val → AffineSource12.map2 (algebraMap B F) (scene.xy l) = point ax v loc (e,i) := by
  intro loc M B
  obtain ⟨seed,hi,hv⟩ := array_seed ax go back ω leg cov atSite v sv ad label onto same listed T Q closed
  have gen : IntermediateField.adjoin ℚ (v '' (seed:Set _))=B := le_antisymm
    (IntermediateField.adjoin_le_iff.mpr (fun _ hx=> IntermediateField.subset_adjoin ℚ _ (Set.image_mono hi hx)))
    (IntermediateField.adjoin_le_iff.mpr <| by rintro _ ⟨x,hx,rfl⟩; exact hv x hx)
  refine ⟨IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_def.mpr ⟨_,seed.finite_toSet.image v,gen⟩),⟨seed,hi,gen⟩,?_⟩
  let site := atSite.trans (Function.Embedding.subtype (Codes.hot (rowCode ax go back ω)))
  have Z : FinitelyDrawn (point ax v loc) := drawn_at ax v ad site (fun e=>by simpa [site,Codes.hot,rowCode] using (atSite e).2)
  let N : Names (point ax v loc) (fun l e=>l∈rows e) := Names.from_orbits (Codes.coherent_decode leg cov) atSite Z label onto same
    (fun e f i => same_raw ax go back ω v sv (atSite e) (atSite f) i) listed
  have mem (e:E) (he:e∈Q) (i:Fin 4) (j:Fin 2) : v (loc e,ax i j)∈B :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_image_of_mem v ⟨e,he,i,j,rfl⟩)
  obtain ⟨y,hy⟩ := subfield_xy N Q keep (fun l=>(supp _).1 l.2) B (fun e he i=>⟨mem _ he i 0,mem _ he i 1⟩)
  obtain ⟨W,hW⟩ := core_any scl
  obtain ⟨S⟩ := W.sample
  let scene := from_named Z N Q keep (fun e he l hl => (supp _).2 ⟨e,he,hl⟩) W S
    (fun n e h=>raw _ _ (by rw [(hW _).2] at h; exact (Finset.mem_filter.mp h).1)) (algebraMap B F) y hy
  refine ⟨W,S,scene,hW,?_⟩; intro e he i l hh
  change AffineSource12.map2 (algebraMap B F) (y l)=_
  have h : l.val=N.id (e,i) := hh.symm
  rw [hy,h,N.repr_point]

end Erdos101.WindowScene12
