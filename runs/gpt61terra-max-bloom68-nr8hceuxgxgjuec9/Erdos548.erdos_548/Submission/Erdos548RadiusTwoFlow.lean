import Submission.Erdos548UniformDischarge
import Submission.Erdos548RadiusTwoRichRoot

/-! Degree flow for radius-at-most-two trees, without a host minimum-degree
assumption. This is a restricted-target theorem, not an unrestricted proof. -/
open Finset SimpleGraph Erdos548DegreeFlowReduction Erdos548UniformDischarge
open Erdos548RadiusTwoRichRoot Erdos548RadiusTwoClassification
open Erdos548StarMajorization Erdos548StarIncidence
open scoped Classical BigOperators
namespace Erdos548RadiusTwoFlow
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- Each element whose degree is at most `ell` contributes at least `w`
of deficit when the threshold is `ell+w`. -/
theorem poor_neighbors_supply_deficit {V : Type} [DecidableEq V]
    (S : Finset V) (d : V → ℕ) (ell w r : ℕ) (h : ell + w = r) :
    w * (S.card - (S.filter (fun y => ell < d y)).card) ≤
      ∑ y ∈ S, (r - d y) := by
  classical
  let R := S.filter (fun y => ell < d y)
  let P := S \ R
  have hR : R ⊆ S := Finset.filter_subset _ _
  have hP : P ⊆ S := Finset.sdiff_subset
  have hcard : P.card + R.card = S.card := by
    have hh := Finset.card_sdiff_add_card S R
    rw [Finset.union_eq_left.mpr hR] at hh
    exact hh
  have hPbound (y : V) (hy : y ∈ P) : w ≤ r - d y := by
    have hyS := (Finset.mem_sdiff.mp hy).1
    have hyR := (Finset.mem_sdiff.mp hy).2
    have hydeg : d y ≤ ell := by
      by_contra hn
      apply hyR
      exact Finset.mem_filter.mpr ⟨hyS,by omega⟩
    omega
  calc
    w * (S.card - (S.filter (fun y => ell < d y)).card) = w * P.card := by
      change w * (S.card - R.card) = w * P.card
      have hPeq : S.card - R.card = P.card := by omega
      rw [hPeq]
    _ = ∑ _y ∈ P, w := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ P, (r - d y) := by
      apply Finset.sum_le_sum
      exact hPbound
    _ ≤ ∑ y ∈ S, (r - d y) := Finset.sum_le_sum_of_subset hP

/-- Every star-of-stars-free graph satisfies degree flow at one less than
its number of edges. There is no minimum-degree hypothesis. -/
theorem star_of_stars_free_degree_flow {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (p : ℕ) (b : ℕ → ℕ)
    (hk : 1 ≤ p + branchPrefix b p)
    (hfree : ¬ (target p b).IsContained G) :
    DegreeFlow G (p + branchPrefix b p - 1) := by
  classical
  let ell := branchPrefix b p
  let k := p + ell
  have hk' : 1 ≤ k := hk
  by_cases hp : 2 ≤ p
  · have hw : 0 < p - 1 := by omega
    have hhigh (y : W) : ((highSet G (k-1)).filter (G.Adj y)).card ≤ p-1 := by
      by_contra hn
      let R := (highSet G (k-1)).filter (G.Adj y)
      have hR : p ≤ R.card := by dsimp [R]; omega
      have hAdj : ∀ z ∈ R, G.Adj y z := by
        intro z hz
        exact (Finset.mem_filter.mp hz).2
      have hdeg : ∀ z ∈ R, p + branchPrefix b p ≤ G.degree z := by
        intro z hz
        have hh := (Finset.mem_filter.mp hz).1
        have hd : k-1 < G.degree z := by simpa [highSet] using hh
        change k ≤ G.degree z
        omega
      obtain ⟨f,_⟩ := high_stems_star_of_stars G p b y R hR hAdj hdeg
      exact hfree ⟨f⟩
    have hlocal (x : W) (_hx : k-1 < G.degree x) :
        (p-1) * (G.degree x - (k-1)) ≤
          ∑ y ∈ G.neighborFinset x, ((k-1) - G.degree y) := by
      let R := (G.neighborFinset x).filter (fun y => ell < G.degree y)
      have hRcard : R.card ≤ k-1 := by
        by_contra hn
        have hR : p + branchPrefix b p ≤ R.card := by
          change k ≤ R.card
          omega
        have hAdj : ∀ y ∈ R, G.Adj x y := by
          intro y hy
          exact (G.mem_neighborFinset x y).mp (Finset.mem_filter.mp hy).1
        have hdeg : ∀ y ∈ R, branchPrefix b p + 1 ≤ G.degree y := by
          intro y hy
          have hh := (Finset.mem_filter.mp hy).2
          change ell + 1 ≤ G.degree y
          omega
        obtain ⟨f,_⟩ := rich_root_star_of_stars G p b x R hR hAdj hdeg
        exact hfree ⟨f⟩
      have harith : ell + (p-1) = k-1 := by dsimp [k]; omega
      have hpoor := poor_neighbors_supply_deficit (G.neighborFinset x) (fun y => G.degree y)
        ell (p-1) (k-1) harith
      have hd : (G.neighborFinset x).card = G.degree x := G.card_neighborFinset_eq_degree x
      change (p-1) * ((G.neighborFinset x).card - R.card) ≤ _ at hpoor
      rw [hd] at hpoor
      exact (Nat.mul_le_mul_left (p-1) (Nat.sub_le_sub_left hRcard _)).trans hpoor
    change DegreeFlow G (k-1)
    exact uniform_discharge_degree_flow G (k-1) (p-1) hw hhigh hlocal
  · have hpone : p = 1 := by
      have hp0 : p ≠ 0 := by
        intro he
        subst p
        simp [k,ell,branchPrefix] at hk'
      omega
    have hnohigh (x : W) : G.degree x ≤ k-1 := by
      by_contra hn
      have hx : k ≤ G.degree x := by omega
      have hpos : 0 < G.degree x := by omega
      obtain ⟨y,hxy⟩ := (G.degree_pos_iff_exists_adj x).mp hpos
      let R : Finset W := {x}
      have hR : p ≤ R.card := by simp [R,hpone]
      have hAdj : ∀ z ∈ R, G.Adj y z := by
        intro z hz
        have he : z = x := by simpa [R] using hz
        subst z
        exact hxy.symm
      have hdeg : ∀ z ∈ R, p + branchPrefix b p ≤ G.degree z := by
        intro z hz
        have he : z = x := by simpa [R] using hz
        subst z
        exact hx
      obtain ⟨f,_⟩ := high_stems_star_of_stars G p b y R hR hAdj hdeg
      exact hfree ⟨f⟩
    change DegreeFlow G (k-1)
    intro X hX
    have hempty : X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := hX hx
      have hd : k-1 < G.degree x := by simpa [highSet] using hh
      have hn := hnohigh x
      omega
    subst X
    simp

/-- Every tree admitting a root of eccentricity at most two has the same
no-minimum-degree tree-free flow property. -/
theorem radius_two_tree_free_degree_flow
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (T : SimpleGraph V) (G : SimpleGraph W)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = k+1) (hT : T.IsTree)
    (root : V) (hradius : ∀ v, T.dist root v ≤ 2)
    (hfree : ¬ T.IsContained G) : DegreeFlow G (k-1) := by
  obtain ⟨p,b,⟨iso⟩,hcard'⟩ := radius_two_tree_is_star_of_stars T hT root hradius
  have heq : p + branchPrefix b p = k := by omega
  have htf : ¬ (target p b).IsContained G := by
    intro hc
    exact hfree (iso.isContained.trans hc)
  have hh := star_of_stars_free_degree_flow G p b (by omega) htf
  simpa [heq] using hh

#print axioms poor_neighbors_supply_deficit
#print axioms star_of_stars_free_degree_flow
#print axioms radius_two_tree_free_degree_flow
end Erdos548RadiusTwoFlow
