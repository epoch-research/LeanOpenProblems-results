import Submission.Pencil9Call
import Submission.Pencil9Diagram

/-!
# Incompatibility of an all-slow captured tower with ordinary one-role sparsity

Both readouts of the pencil use genuine finite Cartesian drawings of the same stars in the
same real ultrapower. Their site (and center) labels are never identified between levels.
-/

open Filter Finset MvPolynomial Erdos104 Erdos104.Pencil Erdos104.CapturedReal Erdos104.StarSupport
open scoped Erdos104.Gaussian

namespace Erdos104.TowerTerminal

open Classical in
/-- Reindex a filtered drawing by the supported marks; `OneRole` is needed only on its
ordinary designated role zero, and gives a bound on the cardinality of these marks. -/
lemma cart_hits {R V E : Type*} [CommRing R] [Fintype V] {D m : ℕ} {s : E → Fin 3 → V}
    (h : OneRole R D (Fintype.card V) m) (d : Drawing R V E s) (es : Finset E)
    (j : Fin 3) (f : Cartesian.P R) (hf : f ≠ 0) (hd : f.totalDegree ≤ D) :
    (es.filter fun e => let xy := d.site (s e j); eval ![xy.1,xy.2] f = 0).card ≤ m := by
  classical
  let T := es.filter fun e => let xy := d.site (s e j); eval ![xy.1,xy.2] f = 0
  let v := Fintype.equivFin V
  let g := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let a := SupportAvoid.select d g j
  let slots := fun t l => v (s (g t) ((Equiv.swap 0 j) l))
  let b : Drawing R _ _ slots := {
    site := d.site ∘ v.symm
    center := d.center ∘ g
    injSite := d.injSite.comp v.symm.injective
    injCenter := a.injCenter
    diffSlots i := v.injective.comp (a.diffSlots i)
    unit i l := by simpa only [slots, Function.comp_apply, Equiv.symm_apply_apply] using d.unit (g i) ((Equiv.swap 0 j) l) }
  apply h T.card slots b f hf hd
  intro i
  have hg : g i ∈ T := (T.equivFin.symm i).2
  simpa [slots,b] using (mem_filter.mp hg).2

variable {ι : Type*} (u : Ultrafilter ι)
local notation "U" => Germ (u : Filter ι) ℝ
variable {F : IntermediateField ℚ (Germ (u : Filter ι) ℝ)} (p : CommonLine F)

open Classical in
/-- Finite support witness *in the original diagram*, with two distinct slow roles on each
named mark. The fields, snapshots and height ball are fixed before `D,M` and the diagrams. -/
theorem marked (H K : ℕ) : ∃ D M : ℕ, ∀ (d : CapturedDiagram F) (E : Finset d.centers)
      (j l : Fin 3), j ≠ l → d.sites.card^2 ≤ K * E.card →
      (∀ e ∈ E, FFPool.bounded p.C H (p.site (d.slot e j)) ∧ FFPool.bounded p.C H (p.site (d.slot e l))) →
      ∃ s : Fin 4, ∃ f : Cartesian.P U, f ≠ 0 ∧ f.totalDegree ≤ D ∧
        d.sites.card^2 ≤ M * (E.filter fun e => let xy := Pencil9Readings.physical p (d.slot e j) (d.slot e l) s
          eval ![xy.1,xy.2] f = 0).card := by
  classical
  obtain ⟨D,M,h⟩ := Pencil9Readings.exists_physical u p H K 2
  refine ⟨D,M,?_⟩
  intro d E j l hjl hdens hslow
  let val := Function.Embedding.subtype (· ∈ d.centers)
  let sl : F×F → Fin 3 → F×F := fun z => if h : z ∈ d.centers then d.slot ⟨z,h⟩ else 0
  have read (e : d.centers) : sl (val e) = d.slot e := by simp [sl,val,e.property]
  let A := d.sites.image p.site
  have inA (e : d.centers) (j : Fin 3) : p.site (d.slot e j) ∈ A := mem_image_of_mem _ (d.site_mem ..)
  have hA : A.card ≤ d.sites.card := card_image_le
  have hinj : Function.Injective p.site := fun _ _ h => p.splitSite_injective (congrArg Prod.fst h)
  obtain ⟨s,f,hf,hdeg,hhits⟩ := h d.sites.card A A (E.map val) sl j l hA hA (by simpa using hdens) (by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hz
    rw [filter_map,card_map]
    apply (card_le_card ?_).trans (d.pair_cap (fun hh => hjl (d.distinct z hh)))
    intro t ht
    have he := (mem_filter.mp ht).2
    change (p.site (sl (val t) j),p.site (sl (val t) l)) = (p.site (sl (val z) j),p.site (sl (val z) l)) at he
    rw [read,read] at he
    exact mem_inter.mpr ⟨d.mem_starsAt.mpr ⟨j,hinj (congrArg Prod.fst he)⟩,
      d.mem_starsAt.mpr ⟨l,hinj (congrArg Prod.snd he)⟩⟩) (by
    intro z hz
    obtain ⟨z,hT,rfl⟩ := mem_map.mp hz
    dsimp only
    simp only [read]
    obtain ⟨hj,hl⟩ := hslow z hT
    exact ⟨inA z j,inA z l,hj,hl,Pencil9Readings.square_delta p _ _ z.val (d.bars z j) (d.bars z l),
      d.mobile z j l hjl⟩)
  refine ⟨s,f,hf,hdeg,?_⟩
  rw [filter_map,card_map] at hhits
  simpa only [Function.comp_apply, read] using hhits


open Classical in
/-- A witness on any of the four observed planes caps the original number of marked
centers, using an ordinary-real one-role estimate on a genuine finite drawing. -/
lemma physical_hits (d : CapturedDiagram F) (E : Finset d.centers)
    (j l : Fin 3) (s : Fin 4) (f : Cartesian.P U) {D m : ℕ}
    (hf : f ≠ 0) (hd : f.totalDegree ≤ D) (h : OneRole ℝ D d.sites.card m) :
    (E.filter fun e => let xy := Pencil9Readings.physical p (d.slot e j) (d.slot e l) s
      eval ![xy.1,xy.2] f = 0).card ≤ m := by
  classical
  have hs : OneRole U D (Fintype.card d.sites) m := by
    simpa only [Fintype.card_coe] using oneRole_germ u h
  let old := Pencil9Diagram.mapDrawing u d F.val.toRingHom
  let new := Pencil9Diagram.mapDrawing u d (p.view.toRingHom.comp p.realIn)
  fin_cases s
  · exact cart_hits hs old E j f hf hd
  · exact cart_hits hs old E l f hf hd
  · exact cart_hits hs new E j f hf hd
  · exact cart_hits hs new E l f hf hd

/-- A version allowing the two distinct slow roles to vary by level. The roles may not
vary *inside* the chosen marks without first passing to one of the six choices. -/
theorem no_two_slow {κ L a : ℝ} {b N : ℕ} (S : RawTower F κ L a b N) (ha : 0 < a)
    (sparse : ∀ d C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, C*m ≤ n^2 ∧ OneRole ℝ d n m)
    (H K : ℕ) : ¬ ∃ᶠ t : ℕ in atTop, let d := S.diagram t
      ∃ E : Finset d.centers, ∃ j l : Fin 3, j ≠ l ∧ d.sites.card^2 ≤ K * E.card ∧
        ∀ e ∈ E, FFPool.bounded p.C H (p.site (d.slot e j)) ∧ FFPool.bounded p.C H (p.site (d.slot e l)) := by
  classical
  obtain ⟨D,M,hh⟩ := marked u p H K
  have grow := S.sites_unbounded ha
  have hs := grow.eventually (sparse D (M+1))
  have hn := grow.eventually (eventually_ge_atTop (1 : ℕ))
  intro h
  obtain ⟨t,⟨E,j,l,hjl,hdens,hmk⟩,⟨m,hcost,hcap⟩,hn⟩ := (h.and_eventually (hs.and hn)).exists
  obtain ⟨s,f,hf,hdeg,hlower⟩ := hh (S.diagram t) E j l hjl hdens hmk
  have hbound := physical_hits u p (S.diagram t) E j l s f hf hdeg hcap
  have hup := hlower.trans (Nat.mul_le_mul_left M hbound)
  have hm : m ≠ 0 := by rintro rfl; simpa only [Nat.mul_zero,Nat.le_zero_eq,Nat.pow_eq_zero] using hup |>.not_gt (by positivity)
  have contra := hcost.trans hup
  rw [Nat.add_mul, Nat.one_mul] at contra
  omega

open Classical in
/-- The terminal contradiction on a literal captured tower. The only cap invoked here is
the ordinary one-role support law; in particular no quantitative height estimate or
uniformity in the pencil is needed once it and `H` have been fixed. -/
theorem no_all_slow {κ L a : ℝ} {b N : ℕ} (S : RawTower F κ L a b N) (ha : 0 < a)
    (sparse : ∀ d C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, C*m ≤ n^2 ∧ OneRole ℝ d n m)
    (H K : ℕ) : ¬ ∃ᶠ t : ℕ in atTop, let d := S.diagram t
      d.sites.card^2 ≤ K * (univ.filter fun e : d.centers => ∀ j,
        FFPool.bounded p.C H (p.site (d.slot e j))).card := by
  classical
  intro h
  apply no_two_slow u p S ha sparse H K
  exact h.mono (fun t ht => ⟨_,0,1,by decide,ht,fun e he =>
    ⟨(mem_filter.mp he).2 0,(mem_filter.mp he).2 1⟩⟩)

end Erdos104.TowerTerminal
