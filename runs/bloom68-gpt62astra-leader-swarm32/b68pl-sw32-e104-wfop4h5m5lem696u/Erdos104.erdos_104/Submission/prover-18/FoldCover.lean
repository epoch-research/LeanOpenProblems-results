import Submission.HamOracle
import Submission.FoldedSignVisit
import Submission.PointIntersections

/-! # A uniform product-block partition for folded circular stars

For two finite planar rosters with distinct locations in each roster, choose K-point
blocks in each only once. Every folded owner+ghost star then visits O(n/K+1) block
pairs, without algebraic assumptions on the owner, the labels, or their positions.
Repeated marks with the same two partners incur only a multiplicity factor. -/

namespace Erdos104.FoldCover
open Finset MvPolynomial FoldPartition FoldRoster FoldVisits
open scoped BigOperators

theorem norm {ι : Type*} {E : Finset ι} {U V : ι→Point} {a g : Point} {t : ℕ}
    (ht : 188≤t) (hag : a≠g) (hf : ∀ e∈E,FoldGeometry.Fold a g (U e) (V e))
    (hb : ∀ e∈E,a≠U e ∧ g≠U e) : NormTest E U V t := by
  intro p hp
  exact ⟨FoldedPolys.elim a g p,FoldedTests.elim_nonzero hag hp,
    (FoldedPolys.elim_degree a g p).trans (Nat.mul_le_mul_right _ ht),
    fun e he hz => FoldedTests.transfer_zero (hf e he) (hb e he).1 (hb e he).2 p hz⟩

open Classical in
theorem fiber {ι α β : Type*} (E : Finset ι) (x : ι→α) (y : ι→β) (u : α→Point) (v : β→Point)
    (Q : Finset β) (hu : Set.InjOn v (Q : Set β)) (hy : ∀z∈E,y z∈Q) (a g : Point)
    (hf : ∀z∈E,FoldGeometry.Fold a g (u (x z)) (v (y z)))
    (hb : ∀z∈E,a≠u (x z) ∧ g≠u (x z)) (d : ℕ)
    (hd : ∀i j,(E.filter (fun z => x z=i ∧ y z=j)).card ≤ d) (i : α) :
    (E.filter (fun z => x z=i)).card ≤ 4*d := by
  classical
  let F := E.filter (fun z => x z=i)
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with hz | ⟨z,hz⟩
  · simp [hz]
  obtain ⟨h0,h1⟩ := mem_filter.mp hz
  have hv := hb z h0; rw [h1] at hv
  have hsub : F.image y ⊆ Q := by
    intro t ht; obtain ⟨w,hw,rfl⟩ := mem_image.mp ht; exact hy w (mem_filter.mp hw).1
  have hm : Set.MapsTo v (F.image y : Set β) {c | FoldGeometry.Fold a g (u i) c} := by
    rintro k hk; rcases mem_image.mp hk with ⟨w,hw,rfl⟩
    obtain ⟨hw0,hw1⟩ := mem_filter.mp hw
    exact hw1 ▸ hf w hw0
  have hcard := (Set.encard_le_encard_of_injOn hm (hu.mono hsub)).trans (FoldedTests.fiber_encard hv.1 hv.2)
  have hnum : (F.image y).card ≤ 4 := by
    exact_mod_cast (show ((F.image y).card : ℕ∞) ≤ 4 from by simpa only [Set.encard_coe_eq_coe_finsetCard] using hcard)
  refine (charge F F (Subset.refl _) y (F.image y) d (fun _ h => mem_image_of_mem y h) ?_).trans
    (Nat.mul_le_mul_right _ hnum)
  intro c
  refine (card_le_card ?_).trans (hd i c)
  intro w hw; obtain ⟨w0,w1⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨(mem_filter.mp w0).1,(mem_filter.mp w0).2,w1⟩

theorem raise_signs {ι : Type*} {E : Finset ι} {u v : ι→Point} {t t' : ℕ} (h : t≤t')
    (S : Signs E u v t) : Signs E u v t' where
  plane M hM A B := (S.plane M hM A B).trans (by gcongr)
  left M hM f hf hz A B := (S.left M hM f hf hz A B).trans (by gcongr)
  right M hM f hf hz A B := (S.right M hM f hf hz A B).trans (by gcongr)

/-- A fixed complexity bound with only the true pair multiplicity as parameter. -/
def bound (d : ℕ) := 160000*(PairedReach.visitBound+4*d+1)^3

universe u₁ u₂ u₃
open Classical in
/-- The same two labeled partitions work for all owner--ghost choices and for
every finite subfamily of their actual folded pairs. No oracle for geometry, Bézout,
partitioning, or sign patterns occurs among the hypotheses. -/
theorem uniform {α : Type u₁} {β : Type u₂} (P : Finset α) (Q : Finset β)
    (u : α→Point) (v : β→Point) (hu : Set.InjOn u (P : Set α)) (hv : Set.InjOn v (Q : Set β))
    (K n : ℕ) (hK : 0<K) (hP : P.card≤n) (hQ : Q.card≤n) :
    ∃ (D : Data α) (G : Data β),
      (∀ i,(P.filter (fun a=>D.label u a=i)).card≤K) ∧
      (∀ j,(Q.filter (fun b=>G.label v b=j)).card≤K) ∧
      (P.image (D.label u)).card≤4000*(n/K+1) ∧
      (Q.image (G.label v)).card≤4000*(n/K+1) ∧
      ∀ {ι : Type u₃} (E : Finset ι) (x : ι→α) (y : ι→β) (a g : Point), a≠g →
        (∀z∈E,x z∈P) → (∀z∈E,y z∈Q) → (∀z∈E,FoldGeometry.Fold a g (u (x z)) (v (y z))) →
        (∀z∈E,a≠u (x z) ∧ g≠u (x z)) → (∀z∈E,a≠v (y z) ∧ g≠v (y z)) →
        ∀d : ℕ,(∀i j,(E.filter (fun z=> x z=i ∧ y z=j)).card≤d) →
        visits E x y u v D G ≤ bound d*(n/K+1) := by
  classical
  obtain ⟨D,G,hD,hG,hDi,hGi,h⟩ := uniform_partition P Q u v (hamOracle α) (hamOracle β)
    (intersections P u hu) (intersections Q v hv) K n hK hP hQ
  refine ⟨D,G,hD,hG,hDi,hGi,fun E x y a g hag hx hy hf hb hc d hd => ?_⟩
  apply h E x y hx hy (PairedReach.visitBound+4*d)
  have h188 : 188≤PairedReach.visitBound+4*d := by unfold PairedReach.visitBound; omega
  refine ⟨fun i => (fiber E x y u v Q hv hy a g hf hb d hd i).trans (Nat.le_add_left ..),
    fun j => ?_,norm h188 hag hf hb,norm h188 hag (fun e he => (hf e he).swap) hc,
    raise_signs (Nat.le_add_right ..) (PairedReach.actual E (u ∘ x) (v ∘ y) a g hf hb hc)⟩
  apply (fiber E y x v u P hu hx a g (fun e he => (hf e he).swap) hc d _ j).trans (Nat.le_add_left ..)
  intro j i
  simpa [and_comm] using hd i j

end Erdos104.FoldCover
