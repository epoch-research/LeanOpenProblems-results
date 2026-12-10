import Submission.ActiveChart8
import Submission.Seed21
/-! An actual finite seed of switched lifts on a selected active component,
using the same primaries and gauge as in the measurable arithmetic chart. -/
namespace Erdos101.ActiveChart8
open Stencil8 PrimaryType8 Set Submodule
open scoped Classical
noncomputable section
variable {Ω ι Γ L Z : Type*} [MeasurableSpace Ω] [Countable ι] [Countable Γ] [AddCommGroup Γ]
  {A : FieldFamily Ω ι} (C : Coordinates A Γ)

private local instance algA (w : Ω) : Algebra ℚ (F (A:=A) w) := OreLocalization.instAlgebra

/-- The word field uses only the active named scalar coordinates. -/
theorem subordinate (w : Ω) (S : IntermediateField ℚ (F (A:=A) w))
    (hS : ∀z, w ∈ C.marked z → ∀i c, C.point (z,i) w c ∈ S) : C.system.K w ≤ S := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨k,z,hv,rfl⟩
  change (∏ i, (C.point (z+(k.2 i).off,(k.2 i).src) w 0-C.point (z+(k.2 i).off,(k.2 i).tag) w 0)/
    (C.point (z+(k.2 i).off,(k.2 i).dst) w 0-C.point (z+(k.2 i).off,(k.2 i).tag) w 0)) ∈ S
  exact S.prod_mem fun i _ => S.div_mem (S.sub_mem (hS _ (hv i).1 ..) (hS _ (hv i).1 ..)) (S.sub_mem (hS _ (hv i).1 ..) (hS _ (hv i).1 ..))

private theorem live_eq {w : Ω} {u v : Row Γ} (hu : w ∈ C.marked u.1) (hv : w ∈ C.marked v.1) (h : C.point u w = C.point v w) :
    live C w u = live C w v := by simp only [live,if_pos hu,if_pos hv,Coordinates.ray,C.gauge_same h,h]

/-- Work on the whole original telescope, while coordinate/gain hypotheses
are needed only for actual retained events. A discarded component cannot
introduce spurious active basis vectors (or require measurably choosing one). -/
theorem seed_from_telescope {I : L → Z → Prop} (T : Seed.Telescope I) (pair : Seed.PairLinear I) (w : Ω)
    (pos : Z → Γ) (id : Z → Fin 4 → L) (occ : ∀l e, I l e ↔ ∃i,id e i=l)
    (kept : L → Prop) (sat : ∀l e,I l e → (kept l ↔ w ∈ C.marked (pos e)))
    (cover : ∀z,w ∈ C.marked z → ∃e,pos e=z)
    (same : ∀e i f j,w ∈ C.marked (pos e) → w ∈ C.marked (pos f) → id e i=id f j → C.point (pos e,i) w=C.point (pos f,j) w)
    (sep : ∀e,w ∈ C.marked (pos e) → Function.Injective (fun i => C.point (pos e,i) w 0))
    (line : ∀e,w ∈ C.marked (pos e) → ∀ i j k,
      (C.point (pos e,i) w 1-C.point (pos e,k) w 1)*(C.point (pos e,j) w 0-C.point (pos e,k) w 0) =
      (C.point (pos e,i) w 0-C.point (pos e,k) w 0)*(C.point (pos e,j) w 1-C.point (pos e,k) w 1)) : HasSeed C w := by
  classical
  have ex (l) (hl : kept l) : ∃ e, ∃ i, w ∈ C.marked (pos e) ∧ id e i = l := by
    obtain ⟨j,hcat,hne⟩ := T.covers l
    have h := T.rich j l hcat hne
    have ne : (T.window j l).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e,he⟩ := ne
    obtain ⟨i,hi⟩ := (occ l e).mp (T.on_line j l e he)
    exact ⟨e,i,(sat l e (T.on_line j l e he)).mp hl,hi⟩
  let z0 (l : L) (h : kept l) := (ex l h).choose
  let i0 (l : L) (h : kept l) := (ex l h).choose_spec.choose
  let r (l : L) : Row Γ := if h : kept l then (pos (z0 l h), i0 l h) else (0,0)
  have rep (e : Z) (i : Fin 4) (he : w ∈ C.marked (pos e)) : live C w (r (id e i)) = live C w (pos e,i) := by
    have hk := (sat _ _ ((occ _ _).mpr ⟨i,rfl⟩)).mpr he
    have hh := (ex _ hk).choose_spec.choose_spec
    simp only [r,dif_pos hk]; exact live_eq C hh.1 he (same _ _ _ _ hh.1 he hh.2)
  let s := ((T.catalog 0).filter kept).image r
  let b : Fin s.card → Row Γ := fun i => (s.equivFin.symm i).val
  let W := Submodule.span (E C w) (Set.range (live C w ∘ b))
  let known (l : L) := kept l → live C w (r l) ∈ W
  have cl : Seed.JoinClosed I known := by
    intro l e _ _ hle _ hm _ hl
    have he := (sat l e hle).mp hl
    obtain ⟨u,v,hu,hv,hne,hue,hve⟩ := hm
    obtain ⟨i,hi⟩ := (occ l e).mp hle
    obtain ⟨j,hj⟩ := (occ u e).mp hue
    obtain ⟨k,hk⟩ := (occ v e).mp hve
    have hu' := hu ((sat u e hue).mpr he)
    have hv' := hv ((sat v e hve).mpr he)
    by_cases hij : i = j
    · rw [←hi,hij,hj]; exact hu'
    by_cases hik : i = k
    · rw [←hi,hik,hk]; exact hv'
    have hjk : j ≠ k := fun h => hne (hj.symm.trans ((congrArg (id e) h).trans hk))
    let a : Arrow Γ := ⟨pos e,i,j,k⟩
    have ha : C.good a w := ⟨he,hij,fun h => hik (sep e he h),fun h => hjk (sep e he h)⟩
    obtain ⟨x,y,_,_,_,hxy⟩ := C.ternary ha (fun h => hij (sep e he h)) (line e he i j k)
    rw [←hi,rep _ _ he,live,if_pos he]
    change C.ray a.left w ∈ W
    rw [hxy]; apply W.add_mem
    · rw [←hj,rep _ j he,live,if_pos he] at hu'; exact W.smul_mem x hu'
    · rw [←hk,rep _ k he,live,if_pos he] at hv'; exact W.smul_mem y hv'
  have all := T.propagate pair cl (fun l hl hk => by
    have hmem : r l ∈ s := Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,hk⟩,rfl⟩
    apply Submodule.subset_span; exact ⟨s.equivFin ⟨r l,hmem⟩,by simp only [Function.comp_apply,b,Equiv.symm_apply_apply]⟩)
  refine ⟨s.card,b,fun u => ?_⟩
  have mem : live C w u ∈ W := by
    by_cases h : w ∈ C.marked u.1
    · obtain ⟨e,he⟩ := cover _ h
      have he' : w ∈ C.marked (pos e) := he.symm ▸ h
      have hu := all _ ((sat _ _ ((occ _ _).mpr ⟨u.2,rfl⟩)).mpr he')
      rw [rep e u.2 he',he] at hu; exact hu
    · rw [live,if_neg h]; exact W.zero_mem
  exact (Submodule.mem_span_range_iff_exists_fun (E C w)).mp mem

end
end Erdos101.ActiveChart8
