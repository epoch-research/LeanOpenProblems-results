import Submission.AssemblyBounds
import Submission.Cleanup
import Submission.RichComponents
import Submission.Trim
import Submission.RichRoute
import Submission.ShortPaths
import Submission.SparseGroups
import Submission.RouteBatches
import Submission.Bipartite
import Submission.Potential
import Submission.SparseRoute
/-! # Local retirement of the high-degree vertices

First cover the dense payload in the rich components using chains through the
reserve. Batch the sparse remainder into short paths and use two-edge links
in the same reserve, avoiding all previously used edges. Finally the exterior
edges are covered by two bipartite cuts and a graph on the small reserve. -/
namespace EG.Route
open Filter
universe u

abbrev LargeRetire (n : ℕ) := ∀ {V : Type u} [DecidableEq V] (U : Finset V) (E : ES V) (X : Finset V),
  U.card = n → Good U E → X ⊆ U → (∀ v ∈ X, (n : ℝ)^(0.999 : ℝ) ≤ deg E v) →
  ∃ F ⊆ E, EG.Part F (225*n) ∧ ∀ a b : V, s(a,b) ∈ E \ F → a ∉ X ∧ b ∉ X

theorem large_retirement : ∀ᶠ n : ℕ in atTop, LargeRetire.{u} n := by
  obtain ⟨n₀, pre⟩ := local_preprocessing.{u}
  filter_upwards [eventually_ge_atTop n₀, rawStage.{u}, trimStage.{u}, richOracle.{u}, shortStage.{u},
    groupStage.{u}, sparseOracle.{u}, eventually_assemblyRoom] with n hn raw tr rich short group spr room
  intro V inst U E X hu hg hx hd
  obtain ⟨P, R, p, r⟩ := pre n hn U E X hu hx hg hd
  let W := X \ R
  let I := inside E W
  have wx : W ⊆ X := Finset.sdiff_subset
  have wr : Disjoint W R := Finset.sdiff_disjoint
  have ie : I ⊆ E := Potential.inside_subset ..
  have gi : Good W I := Potential.good_inside hg W
  obtain ⟨T, ti, bs, valid, comp, count, rods, widths, error₁⟩ :=
    raw bipartiteSolver U E X R P hu hg hx p
  obtain ⟨B, bt, cs, pack, ccount, crods, cwidth, cload, error₂⟩ :=
    tr U W T _ bs hu (wx.trans hx) (Potential.good_subset hg (ti.trans ie)) valid comp rods
  have bi : B ⊆ I := bt.trans ti
  have hc : (∅ : ES V).card + cs.flatten.length * (3*P.card+2) ≤ scale n 1.031 := by
    simpa using (Nat.mul_le_mul_right _ (crods.trans rods)).trans (room.edge_budget p.count_le)
  have hw : ∀ b ∈ cs, b.length * (3*P.card+2) ≤ scale n 0.04 := fun b hb =>
    (Nat.mul_le_mul_right _ (cwidth _ widths b hb)).trans (room.width_budget p.count_le)
  obtain ⟨Q, q, _, qload⟩ := closing wr (Finset.empty_subset E) bi pack hc hw
    (by simpa only [deg, Finset.filter_empty, Finset.card_empty, Nat.zero_add] using cload)
    (rich U E X R P hu hg hx p r)
  have qe : Q ⊆ E := q.sub.trans Finset.sdiff_subset
  let S := I \ B
  have si : S ⊆ I := Finset.sdiff_subset
  have gs : Good W S := Potential.good_sdiff gi B
  have sum : S.card = (I \ T).card + (T \ B).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card ti
    have h2 := Finset.card_sdiff_add_card_eq_card bt
    have h3 := Finset.card_sdiff_add_card_eq_card bi
    change (I \ B).card = _
    change (I \ T).card + T.card = I.card at h1
    omega
  have sm : (S.card : ℝ) ≤ (n : ℝ)^(1.56 : ℝ) := by
    rw [sum, Nat.cast_add]
    exact (add_le_add error₁ error₂).trans room.error_sum
  obtain ⟨ps, hp⟩ := short U W X S P hu wx hx gs p.toIsPartitionOf p.count_le sm
  obtain ⟨T', ts, ds, vp, dcount, _, dwidth, dload, losses⟩ :=
    group U W X S P ps hu wx hx gs p.toIsPartitionOf p.count_le sm hp
  let m := Q.card + ds.flatten.length * 2
  obtain ⟨Q', q', _, _⟩ := closing wr qe (ts.trans si) vp (le_refl m)
    (fun b hb => by simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_right 2 (dwidth b hb))
    (fun v hv => Nat.add_le_add ((qload v hv).trans (cload v hv)) (dload v hv))
    (spr U E X R P m hu hg hx p r)
  let Z := S \ T'
  have zs : Z ⊆ S := Finset.sdiff_subset
  have bz : Disjoint B Z := Finset.disjoint_sdiff.mono_right zs
  have dt : Disjoint (B ∪ Q) (T' ∪ Q') := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff.mono_right ts, q'.outside.symm.mono_left bi⟩,
     Finset.disjoint_union_right.mpr ⟨q.outside.mono_right (ts.trans si), Finset.disjoint_sdiff.mono_right q'.sub⟩⟩
  have dz : Disjoint ((B ∪ Q) ∪ (T' ∪ Q')) Z := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨bz, q.outside.mono_right (zs.trans si)⟩,
     Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff, q'.outside.mono_right (zs.trans si)⟩⟩
  have totalpart := Part.union dz (Part.union dt q.part q'.part) (Potential.part_singles (Potential.good_sdiff gs T'))
  let total := (B ∪ Q) ∪ (T' ∪ Q') ∪ Z
  have te : total ⊆ E := Finset.union_subset (Finset.union_subset (Finset.union_subset (bi.trans ie) qe)
    (Finset.union_subset (ts.trans (si.trans ie)) (q'.sub.trans Finset.sdiff_subset))) (zs.trans (si.trans ie))
  have covered : I ⊆ total := by
    intro e he
    simp only [total, Finset.mem_union]
    by_cases hb : e ∈ B
    · exact .inl (.inl (.inl hb))
    · by_cases ht : e ∈ T'
      · exact .inl (.inr (.inl ht))
      · exact .inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hb⟩,ht⟩)
  obtain ⟨F,fe,pF,ret⟩ := cleanup bipartiteSolver U X R E total _ hg hx r.subset te covered totalpart
  refine ⟨F, fe, pF.weaken ?_, ret⟩
  have cost := room.cleanup r.count_le
  change Z.card ≤ 100*n at losses
  rw [hu]
  omega

private theorem interval_edges {V : Type*} [DecidableEq V] {U : Finset V} {E : ES V} (hg : Good U E) :
    E.card ≤ U.card * U.card := by
  let f (p : V × V) := s(p.1,p.2)
  have inc : E ⊆ (U ×ˢ U).image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b => exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr (hg a b he).2,rfl⟩
  exact (Finset.card_le_card inc).trans (Finset.card_image_le.trans (Finset.card_product ..).le)

theorem localRetirement : ∃ K : ℕ, ∀ {V : Type u} [DecidableEq V], LocalRetirement K V := by
  obtain ⟨n₀, good⟩ := eventually_atTop.mp large_retirement.{u}
  refine ⟨max n₀ 225, ?_⟩
  intro V _ U E X hg hx hd
  by_cases hn : n₀ ≤ U.card
  · obtain ⟨F, fe, pf, hr⟩ := good U.card hn U E X rfl hg hx (by norm_num at hd ⊢; exact hd)
    exact ⟨F,fe,pf.weaken (Nat.mul_le_mul_right _ (le_max_right ..)), hr⟩
  · refine ⟨E, Finset.Subset.refl _, (Potential.part_singles hg).weaken ?_, by simp⟩
    exact (interval_edges hg).trans (Nat.mul_le_mul_right _ (show U.card ≤ max n₀ 225 from (le_of_lt (lt_of_not_ge hn)).trans (le_max_left ..)))

end EG.Route
