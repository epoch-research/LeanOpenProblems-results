import Submission.ThetaFamilyDegrees
import Submission.ThetaFamilyThreeUpper

/-!
# Embedding from a heavy common-neighborhood clique

A bipartite graph in which one side has degree at most two, apart from at
most one exceptional vertex, embeds in a host with a sufficiently large
common-neighborhood clique inside the neighborhood of an apex.  The proof
uses distinct representatives so that the resulting copy is injective,
not induced.  It applies in particular to every theta graph.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamilyApex

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (F : SimpleGraph W) [DecidableRel F.Adj]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An apex and a set of branches whose every pair has many common
neighbors contain any bounded-degree-two bipartite pattern, with one
possible exceptional vertex on its second side. -/
theorem contained_of_heavy_branches
    (L : Finset W) (a : W)
    (hcross : ∀ ⦃x y⦄, F.Adj x y → (x ∈ L ↔ y ∉ L))
    (hdegree : ∀ x, x ∉ L → x ≠ a → F.degree x ≤ 2)
    (r q : ℕ) (hr : Fintype.card W + 2 ≤ r)
    (hq : r + 1 + Fintype.card W ≤ q)
    (z : V) (b : Fin r → V) (hb : Function.Injective b)
    (hza : ∀ i, G.Adj z (b i))
    (hheavy : ∀ i j, i ≠ j → q ≤ #(E571ThetaFamilyThreeUpper.common G (b i) (b j))) :
    F.IsContained G := by
  classical
  let e : W ↪ Fin r := (Fintype.equivFin W).toEmbedding.trans
    ⟨Fin.castLE (by omega), Fin.castLE_injective (by omega)⟩
  let branches : Finset V := univ.image b
  let forbidden : Finset V := insert z branches
  have hbranches : branches.card = r := by
    simp [branches, Finset.card_image_of_injective _ hb]
  have hforbidden : forbidden.card ≤ r+1 := by
    exact (Finset.card_insert_le _ _).trans (by rw [hbranches])
  let R := {x : W // x ∉ L ∧ x ≠ a}
  let S (x : R) : Finset V := univ.filter fun v =>
    v ∉ forbidden ∧ ∀ y, F.Adj x.val y → G.Adj (b (e y)) v
  have hS (x : R) : Fintype.card W ≤ (S x).card := by
    let neighbors : Finset (Fin r) := (F.neighborFinset x.val).image e
    have hsmall : neighbors.card ≤ 2 := by
      calc
        _ ≤ (F.neighborFinset x.val).card := Finset.card_image_le
        _ = F.degree x.val := F.card_neighborFinset_eq_degree _
        _ ≤ 2 := hdegree x.val x.property.1 x.property.2
    obtain ⟨two, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ neighbors) hsmall (show 2 ≤ (univ : Finset (Fin r)).card by simp; omega)
    obtain ⟨i, j, hij, htwo⟩ := Finset.card_eq_two.mp hcard
    have hcomp : E571ThetaFamilyThreeUpper.common G (b i) (b j) \ forbidden ⊆ S x := by
      intro v hv
      obtain ⟨hcommon, hvforbid⟩ := Finset.mem_sdiff.mp hv
      have hvadj := (E571ThetaFamilyThreeUpper.mem_common G).mp hcommon
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hvforbid, ?_⟩
      intro y hxy
      have he : e y ∈ neighbors := Finset.mem_image.mpr
        ⟨y, (F.mem_neighborFinset x.val y).mpr hxy, rfl⟩
      have he' := hsub he
      rw [htwo] at he'
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with h | h
      · simpa only [h] using hvadj.1
      · simpa only [h] using hvadj.2
    have hq' := hheavy i j hij
    have hd := Finset.card_le_card_sdiff_add_card
      (s := E571ThetaFamilyThreeUpper.common G (b i) (b j)) (t := forbidden)
    have hscard := Finset.card_le_card hcomp
    omega
  have hR : Fintype.card R ≤ Fintype.card W := Fintype.card_subtype_le _
  let eR : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  obtain ⟨f, hfinj, hfmem⟩ := E571ThetaFamilyThreeUpper.distinct_representatives_of_large_fibers
    (Fintype.card R) (fun i => S (eR i)) (fun i => hR.trans (hS (eR i)))
  let rep : R → V := fun x => f (eR.symm x)
  have hrepinj : Function.Injective rep := by
    intro x y hxy
    apply eR.symm.injective
    exact hfinj hxy
  have hrepprop (x : R) : rep x ∉ forbidden ∧
      ∀ y, F.Adj x.val y → G.Adj (b (e y)) (rep x) := by
    have h := hfmem (eR.symm x)
    simpa only [Equiv.apply_symm_apply, S, Finset.mem_filter, Finset.mem_univ, true_and, rep] using h
  let copy (x : W) : V := if hx : x ∈ L then b (e x)
    else if ha : x = a then z else rep ⟨x, hx, ha⟩
  have copy_left (x : W) (hx : x ∈ L) : copy x = b (e x) := by
    simp only [copy, dif_pos hx]
  have copy_apex (x : W) (hx : x ∉ L) (ha : x = a) : copy x = z := by
    simp only [copy, dif_neg hx, dif_pos ha]
  have copy_rep (x : W) (hx : x ∉ L) (ha : x ≠ a) :
      copy x = rep ⟨x, hx, ha⟩ := by
    simp only [copy, dif_neg hx, dif_neg ha]
  have hbranchforbid (x : W) : b (e x) ∈ forbidden := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨e x, Finset.mem_univ _, rfl⟩
  have hzforbid : z ∈ forbidden := Finset.mem_insert_self _ _
  have hcopyinj : Function.Injective copy := by
    intro x y hxy
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · rw [copy_left x hx, copy_left y hy] at hxy
      exact e.injective (hb hxy)
    · by_cases hya : y = a
      · rw [copy_left x hx, copy_apex y hy hya] at hxy
        exact False.elim ((hza (e x)).ne hxy.symm)
      · rw [copy_left x hx, copy_rep y hy hya] at hxy
        exact False.elim ((hrepprop ⟨y, hy, hya⟩).1 (hxy ▸ hbranchforbid x))
    · by_cases hxa : x = a
      · rw [copy_apex x hx hxa, copy_left y hy] at hxy
        exact False.elim ((hza (e y)).ne hxy)
      · rw [copy_rep x hx hxa, copy_left y hy] at hxy
        exact False.elim ((hrepprop ⟨x, hx, hxa⟩).1 (hxy.symm ▸ hbranchforbid y))
    · by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hxa.trans hya.symm
      · rw [copy_apex x hx hxa, copy_rep y hy hya] at hxy
        exact False.elim ((hrepprop ⟨y, hy, hya⟩).1 (hxy ▸ hzforbid))
      · rw [copy_rep x hx hxa, copy_apex y hy hya] at hxy
        exact False.elim ((hrepprop ⟨x, hx, hxa⟩).1 (hxy.symm ▸ hzforbid))
      · rw [copy_rep x hx hxa, copy_rep y hy hya] at hxy
        exact congrArg Subtype.val (hrepinj hxy)
  have hbridge : ∀ x y, x ∈ L → F.Adj x y → G.Adj (copy x) (copy y) := by
    intro x y hx hxy
    have hy : y ∉ L := (hcross hxy).mp hx
    by_cases hya : y = a
    · rw [copy_left x hx, copy_apex y hy hya]
      exact (hza (e x)).symm
    · rw [copy_left x hx, copy_rep y hy hya]
      exact (hrepprop ⟨y, hy, hya⟩).2 x hxy.symm
  refine ⟨⟨⟨copy, ?_⟩, hcopyinj⟩⟩
  intro x y hxy
  by_cases hx : x ∈ L
  · exact hbridge x y hx hxy
  · have hy : y ∈ L := by
      by_contra hy
      exact hx ((hcross hxy).mpr hy)
    exact (hbridge y x hy hxy.symm).symm

/-- In particular every positive theta graph appears in such a configuration.
The degree-two and bipartition statements refer to the actual rooted power. -/
theorem theta_contained_of_heavy_branches
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (r q : ℕ) (hr : (2+p*(k-1)) + 2 ≤ r)
    (hq : r + 1 + (2+p*(k-1)) ≤ q)
    (z : V) (b : Fin r → V) (hb : Function.Injective b)
    (hza : ∀ i, G.Adj z (b i))
    (hheavy : ∀ i j, i ≠ j → q ≤ #(E571ThetaFamilyThreeUpper.common G (b i) (b j))) :
    (E571ThetaFamily.theta k hk p).IsContained G := by
  classical
  refine contained_of_heavy_branches (E571ThetaFamily.theta k hk p) G
    (E571ThetaFamily.evenVertices k hk p) (E571ThetaFamily.lastTerminal k hk p hp)
    ?_ ?_ r q ?_ ?_ z b hb hza hheavy
  · intro x y hxy
    exact E571ThetaFamily.evenVertices_cross k hk p hxy
  · exact E571ThetaFamily.odd_degree_le_two_except_last k hk p hp
  · rw [E571ThetaFamily.theta_vertex_count k hk p]
    exact hr
  · rw [E571ThetaFamily.theta_vertex_count k hk p]
    exact hq

end E571ThetaFamilyApex
