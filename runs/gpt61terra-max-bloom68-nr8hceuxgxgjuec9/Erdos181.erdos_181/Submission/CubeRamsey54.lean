import Submission.CubeTen

/-!
# A common-neighborhood obstruction and a 54-vertex Ramsey bound

In a two-coloring with no monochromatic 3-cube, a triple has at most six
common neighbors in either color (provided the ambient graph has at least 13
vertices). Indeed, a 3-by-7 monochromatic biclique would force all vertices
outside its triple-side to have at most two neighbors on the seven-side;
otherwise those edges form a monochromatic cube. Restricting to the seven-side
and three additional vertices then contradicts `seven_sparse_forces_cube`.

We double-count monochromatic 3-stars on 54 vertices. Each vertex supports at
least `choose 26 3 + choose 27 3 = 5525` such stars, while each color/triple
pair supports at most six. This is impossible because
`54 * 5525 = 298350 > 297648 = 12 * choose 54 3`.

These are ordinary, non-induced, injective copies. The bound 54 is not the
sharp 13 reported by Lidický and Pfender, arXiv:1704.03592, and this finite
result is not the uniform conjecture.
-/
namespace Erdos181Partial
open SimpleGraph Finset

set_option maxRecDepth 16384
set_option maxHeartbeats 0

open Classical in
/-- A 3-by-7 red biclique, together with a 3-star outside its three-side,
already contains a red cube. The center of the star may lie on the seven-side. -/
private theorem no_three_extra_neighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ¬ (hypercube 3).IsContained G)
    (S B : Finset V) (hS : S.card = 3) (hB : B.card = 7)
    (hSB : ∀ s ∈ S, ∀ b ∈ B, G.Adj s b)
    (v a b c : V) (hv : v ∉ S) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) : False := by
  classical
  let T : Finset V := {a, b, c, v}
  have hT : T.card ≤ 4 := by
    have h1 := Finset.card_insert_le a ({b, c, v} : Finset V)
    have h2 := Finset.card_insert_le b ({c, v} : Finset V)
    have h3 := Finset.card_insert_le c ({v} : Finset V)
    simp only [Finset.card_singleton] at h3
    dsimp [T]
    omega
  have hnot : ¬ B ⊆ T := by
    intro hsub
    have hc := Finset.card_le_card hsub
    omega
  obtain ⟨d, hd, hdn⟩ := Finset.not_subset.mp hnot
  have hda : d ≠ a := by intro e; apply hdn; simp [T, e]
  have hdb : d ≠ b := by intro e; apply hdn; simp [T, e]
  have hdc : d ≠ c := by intro e; apply hdn; simp [T, e]
  have hdv : d ≠ v := by intro e; apply hdn; simp [T, e]
  let es : Fin 3 ≃ S := (S.equivFinOfCardEq hS).symm
  let s : Fin 3 → V := fun i => es i
  have sinj : Function.Injective s := Subtype.val_injective.comp es.injective
  have smem (i : Fin 3) : s i ∈ S := (es i).property
  have outside (z : V) (hz : z ∈ B) : z ∉ S := by
    intro hzS
    exact (G.ne_of_adj (hSB z hzS z hz)) rfl
  have hvs (i : Fin 3) : v ≠ s i := by
    intro e
    exact hv (e ▸ smem i)
  have has (i : Fin 3) : a ≠ s i := by
    intro e
    exact outside a ha (e ▸ smem i)
  have hbs (i : Fin 3) : b ≠ s i := by
    intro e
    exact outside b hb (e ▸ smem i)
  have hcs (i : Fin 3) : c ≠ s i := by
    intro e
    exact outside c hc (e ▸ smem i)
  have hds (i : Fin 3) : d ≠ s i := by
    intro e
    exact outside d hd (e ▸ smem i)
  have hs01 : s 0 ≠ s 1 := sinj.ne (by decide)
  have hs02 : s 0 ≠ s 2 := sinj.ne (by decide)
  have hs12 : s 1 ≠ s 2 := sinj.ne (by decide)
  have nva : v ≠ a := G.ne_of_adj hva
  have nvb : v ≠ b := G.ne_of_adj hvb
  have nvc : v ≠ c := G.ne_of_adj hvc
  have hinj : Function.Injective ![v, a, b, c, s 0, s 1, s 2, d] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hcopy := cube_at_of_shell G v a b c (s 0) (s 1) (s 2) d hinj hva hvb hvc
    ((hSB (s 0) (smem 0) a ha).symm) ((hSB (s 1) (smem 1) a ha).symm)
    ((hSB (s 0) (smem 0) b hb).symm) ((hSB (s 2) (smem 2) b hb).symm)
    ((hSB (s 1) (smem 1) c hc).symm) ((hSB (s 2) (smem 2) c hc).symm)
    ((hSB (s 0) (smem 0) d hd).symm) ((hSB (s 1) (smem 1) d hd).symm)
    ((hSB (s 2) (smem 2) d hd).symm)
  exact hG ⟨hcopy.choose⟩

open Classical in
/-- If neither color has a cube, each triple has at most six neighbors in either color. -/
theorem three_common_neighbors_le_six
    {V : Type*} [Fintype V]
    (hV : 13 ≤ Fintype.card V)
    (G : SimpleGraph V) (hG : ¬ (hypercube 3).IsContained G)
    (hGc : ¬ (hypercube 3).IsContained Gᶜ)
    (S : Finset V) (hS : S.card = 3) :
    (Finset.univ.filter fun v => S ⊆ G.neighborFinset v).card ≤ 6 := by
  classical
  by_contra hn
  have hc : 7 ≤ (Finset.univ.filter fun v => S ⊆ G.neighborFinset v).card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hc
  have hSB (s : V) (hs : s ∈ S) (b : V) (hb : b ∈ B) : G.Adj s b := by
    have hm : s ∈ G.neighborFinset b := (Finset.mem_filter.mp (hBsub hb)).2 hs
    exact ((G.mem_neighborFinset b s).mp hm).symm
  have outsideB (x : V) (hx : x ∈ B) : x ∉ S := by
    intro hxS
    exact (G.ne_of_adj (hSB x hxS x hx)) rfl
  let P : Finset V := Finset.univ \ (S ∪ B)
  have hUnion : (S ∪ B).card ≤ 10 := by
    calc
      (S ∪ B).card ≤ S.card + B.card := Finset.card_union_le _ _
      _ = 10 := by omega
  have hP : 3 ≤ P.card := by
    have hcard : P.card = Fintype.card V - (S ∪ B).card := by
      simp only [P, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hP
  have outsideC (x : V) (hx : x ∈ C) : x ∉ S ∧ x ∉ B := by
    have hm := (Finset.mem_sdiff.mp (hCsub hx)).2
    simpa only [Finset.mem_union, not_or] using hm
  let eb : Fin 7 ≃ B := (B.equivFinOfCardEq hBcard).symm
  let ec : Fin 3 ≃ C := (C.equivFinOfCardEq hCcard).symm
  let b : Fin 7 → V := fun i => eb i
  let c : Fin 3 → V := fun i => ec i
  have binj : Function.Injective b := Subtype.val_injective.comp eb.injective
  have cinj : Function.Injective c := Subtype.val_injective.comp ec.injective
  have bmem (i : Fin 7) : b i ∈ B := (eb i).property
  have cmem (i : Fin 3) : c i ∈ C := (ec i).property
  have bcross (i : Fin 7) (j : Fin 3) : b i ≠ c j := by
    intro heq
    exact (outsideC (c j) (cmem j)).2 (heq ▸ bmem i)
  let f : Fin 10 → V := Fin.append b c
  have finj : Function.Injective f := Fin.append_injective_iff.mpr ⟨binj, cinj, bcross⟩
  have fS (i : Fin 10) : f i ∉ S := by
    refine Fin.addCases (m := 7) (n := 3) ?_ ?_ i
    · intro j
      simpa only [f, Fin.append_left] using outsideB (b j) (bmem j)
    · intro j
      simpa only [f, Fin.append_right] using (outsideC (c j) (cmem j)).1
  have fB (i : Fin 10) (hi : i.val < 7) : f i ∈ B := by
    let j : Fin 7 := ⟨i.val, hi⟩
    have heq : Fin.castAdd 3 j = i := by apply Fin.ext; rfl
    rw [← heq]
    simpa only [f, Fin.append_left] using bmem j
  have hsp : SevenSparse (G.comap f) := by
    intro v a b c ha hb hc hab hac hbc hva hvb hvc
    exact no_three_extra_neighbors G hG S B hS hBcard hSB (f v) (f a) (f b) (f c)
      (fS v) (fB a ha) (fB b hb) (fB c hc)
      (finj.ne hab) (finj.ne hac) (finj.ne hbc) hva hvb hvc
  obtain ⟨q⟩ := seven_sparse_forces_cube (G.comap f) hsp
  have hcopy : (hypercube 3).Copy Gᶜ :=
    { toHom :=
        { toFun := fun x => f (q x)
          map_rel' := by
            intro x y hxy
            have hq := q.toHom.map_adj hxy
            rw [SimpleGraph.compl_adj] at hq ⊢
            exact ⟨finj.ne hq.1, hq.2⟩ }
      injective' := finj.comp q.injective }
  exact hGc ⟨hcopy⟩

open Classical in
/-- A monochromatic K₃,₇ in a two-coloring of at least thirteen vertices
forces a monochromatic cube. -/
theorem triple_seven_forces_cube
    {V : Type*} [Fintype V] (hV : 13 ≤ Fintype.card V)
    (G : SimpleGraph V) (S : Finset V) (hS : S.card = 3)
    (hseven : 7 ≤ (Finset.univ.filter fun v => S ⊆ G.neighborFinset v).card) :
    (hypercube 3).IsContained G ∨ (hypercube 3).IsContained Gᶜ := by
  classical
  by_contra hn
  have havoid : ¬ (hypercube 3).IsContained G ∧ ¬ (hypercube 3).IsContained Gᶜ := by
    simpa only [not_or] using hn
  have hbound := three_common_neighbors_le_six hV G havoid.1 havoid.2 S hS
  omega

private theorem choose_minimum54 : ∀ d : Fin 54,
    5525 ≤ Nat.choose d.val 3 + Nat.choose (53 - d.val) 3 := by
  decide +kernel

private def threesets : Finset (Finset (Fin 54)) :=
  (Finset.univ : Finset (Fin 54)).powersetCard 3

private def colorThreesets : Finset (Bool × Finset (Fin 54)) :=
  (Finset.univ : Finset Bool).product threesets

private noncomputable def tripleStarRelation (G : SimpleGraph (Fin 54))
    (v : Fin 54) (p : Bool × Finset (Fin 54)) : Prop := by
  classical
  exact p.2 ⊆ (if p.1 then G else Gᶜ).neighborFinset v

open Classical in
private theorem triple_star_count (G : SimpleGraph (Fin 54)) (v : Fin 54) :
    (colorThreesets.bipartiteAbove (tripleStarRelation G) v).card =
      Nat.choose (Gᶜ.degree v) 3 + Nat.choose (G.degree v) 3 := by
  classical
  let A0 : Finset (Bool × Finset (Fin 54)) :=
    ((Gᶜ.neighborFinset v).powersetCard 3).image (fun S => (false, S))
  let A1 : Finset (Bool × Finset (Fin 54)) :=
    ((G.neighborFinset v).powersetCard 3).image (fun S => (true, S))
  have heq : colorThreesets.bipartiteAbove (tripleStarRelation G) v = A0 ∪ A1 := by
    ext ⟨col, S⟩
    cases col <;> simp [colorThreesets, threesets, tripleStarRelation, A0, A1,
      Finset.subset_iff, SimpleGraph.mem_neighborFinset, and_comm]
  have hdis : Disjoint A0 A1 := by
    simp [A0, A1, Finset.disjoint_left]
  have hinj0 : Function.Injective (fun S : Finset (Fin 54) => (false, S)) := by
    intro a b h
    exact congrArg Prod.snd h
  have hinj1 : Function.Injective (fun S : Finset (Fin 54) => (true, S)) := by
    intro a b h
    exact congrArg Prod.snd h
  rw [heq, Finset.card_union_of_disjoint hdis]
  simp only [A0, A1, Finset.card_image_of_injective _ hinj0,
    Finset.card_image_of_injective _ hinj1, Finset.card_powersetCard,
    SimpleGraph.card_neighborFinset_eq_degree]

open Classical in
private theorem triple_star_multiplicity
    (G : SimpleGraph (Fin 54))
    (hG : ¬ (hypercube 3).IsContained G) (hGc : ¬ (hypercube 3).IsContained Gᶜ)
    (p : Bool × Finset (Fin 54)) (hp : p ∈ colorThreesets) :
    ((Finset.univ : Finset (Fin 54)).bipartiteBelow (tripleStarRelation G) p).card ≤ 6 := by
  classical
  have hs : p.2.card = 3 := by
    have hp' : p.2 ∈ threesets := (Finset.mem_product.mp hp).2
    exact (Finset.mem_powersetCard.mp hp').2
  have hcol : ¬ (hypercube 3).IsContained (if p.1 then G else Gᶜ) := by
    cases hc : p.1 with
    | false => simpa [hc] using hGc
    | true => simpa [hc] using hG
  have hcolc : ¬ (hypercube 3).IsContained (if p.1 then G else Gᶜ)ᶜ := by
    cases hc : p.1 with
    | false => simpa [hc] using hG
    | true => simpa [hc] using hGc
  have hbound := three_common_neighbors_le_six (V := Fin 54) (by simp)
    (if p.1 then G else Gᶜ) hcol hcolc p.2 hs
  convert hbound using 1
  apply congrArg Finset.card
  ext v
  simp [tripleStarRelation, Finset.subset_iff, SimpleGraph.mem_neighborFinset]

/-- Every two-coloring on 54 vertices has a monochromatic 3-cube. -/
theorem cube_three_ramsey_property_fifty_four
    : RamseyProperty (hypercube 3) 54 := by
  classical
  intro G
  by_contra hbad
  have havoids : ¬ (hypercube 3).IsContained G ∧ ¬ (hypercube 3).IsContained Gᶜ := by
    simpa only [not_or] using hbad
  have hlower : ∀ v ∈ (Finset.univ : Finset (Fin 54)),
      5525 ≤ (colorThreesets.bipartiteAbove (tripleStarRelation G) v).card := by
    intro v _
    have hd : G.degree v < 54 := by simpa using G.degree_lt_card_verts v
    have hcomp : Gᶜ.degree v = 53 - G.degree v := by
      simpa using G.degree_compl v
    rw [triple_star_count, hcomp]
    have hm := choose_minimum54 ⟨G.degree v, hd⟩
    simpa [Nat.add_comm] using hm
  have hupper : ∀ p ∈ colorThreesets,
      ((Finset.univ : Finset (Fin 54)).bipartiteBelow (tripleStarRelation G) p).card ≤ 6 := by
    intro p hp
    exact triple_star_multiplicity G havoids.1 havoids.2 p hp
  have hcount := Finset.card_nsmul_le_card_nsmul (R := ℕ)
    (s := (Finset.univ : Finset (Fin 54))) (t := colorThreesets)
    (m := 5525) (n := 6) (tripleStarRelation G) hlower hupper
  simp only [nsmul_eq_mul] at hcount
  have hchoose : Nat.choose 54 3 = 24804 := by decide +kernel
  norm_num [colorThreesets, threesets, Finset.card_product, Finset.card_powersetCard,
    hchoose] at hcount

/-- A kernel-checked upper bound for the diagonal 3-cube Ramsey number. -/
theorem cube_three_ramsey_le_fifty_four : diagonalGraphRamsey (hypercube 3) ≤ 54 :=
  (diag_le_iff_property _ _).mpr cube_three_ramsey_property_fifty_four

/-- The best bounds established here, including the independent 12-vertex coloring. -/
theorem cube_three_ramsey_bounds_fifty_four :
    13 ≤ diagonalGraphRamsey (hypercube 3) ∧ diagonalGraphRamsey (hypercube 3) ≤ 54 :=
  ⟨cube_three_ramsey_ge_thirteen, cube_three_ramsey_le_fifty_four⟩

#print axioms three_common_neighbors_le_six
#print axioms triple_seven_forces_cube
#print axioms cube_three_ramsey_property_fifty_four
#print axioms cube_three_ramsey_le_fifty_four
#print axioms cube_three_ramsey_bounds_fifty_four

end Erdos181Partial
