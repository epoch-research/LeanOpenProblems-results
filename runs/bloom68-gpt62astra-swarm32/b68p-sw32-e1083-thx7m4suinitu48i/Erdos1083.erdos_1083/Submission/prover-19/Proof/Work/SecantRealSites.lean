import Submission.Proof.Work.SecantRealRank

/-! # Real tuples in a prescribed fiber

No field of definition, definability, or irreducibility of the fiber is needed
for this lower bound. The only geometric input is a coordinate image containing
a nonempty open set. All the points are real points of the given fiber, not
points of a closure or a scalar extension.
-/

namespace Erdos1083.SecantRealData

open RealRank SecantField SecantBlocks

noncomputable section

variable {N K J ι : Type*} [Field K] [Algebra K ℝ] [Countable K]


theorem exists_point_of_open [Finite N] [Fintype J] {B : Set (N → ℝ)} (f : J → N)
    (ho : (interior (project f B)).Nonempty) :
    ∃ x ∈ B, Fintype.card J ≤ coordinateDim K x := by
  obtain ⟨x,hx,hr⟩ := rank_point_of_open (K := K) f ho
  exact ⟨x,hx,by exact_mod_cast hr.trans_eq (cast_coordinateDim (K := K) x).symm⟩



theorem exists_blocks_of_open [Finite N] [Fintype J] {B : Set (N → ℝ)} (f : J → N)
    (ho : (interior (project f B)).Nonempty) (S : Finset ι) :
    ∃ z : ι → N → ℝ, (∀ i ∈ S, z i ∈ B) ∧ S.card * Fintype.card J ≤ blockRank K z S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz,hd⟩ := ih
    let F := coordinateField K (tuple z S)
    have : Countable F := countable_pointField (tuple z S)
    obtain ⟨x,hx,hr⟩ := exists_point_of_open (K := F) f ho
    let w := Function.update z i x
    have old (k : ι) (hk : k ∈ S) : w k = z k := Function.update_of_ne (fun (e : k = i) => hi (e ▸ hk)) _ _
    have keep : tuple w S = tuple z S := funext fun a => congrFun (old a.1 a.1.property) a.2
    have newSite : w i = x := Function.update_self ..
    refine ⟨w, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact newSite ▸ hx
      · exact old k hk ▸ hz k hk
    · rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, blockRank_insert, blockRank, keep, newSite]
      exact Nat.add_le_add hd hr


theorem exists_sites_of_open [Finite N] [Fintype J] (ι : Type*) [Fintype ι]
    {B : Set (N → ℝ)} (f : J → N) (ho : (interior (project f B)).Nonempty) :
    ∃ z : ι → N → ℝ, (∀ i, z i ∈ B) ∧
      Fintype.card ι * Fintype.card J ≤ coordinateDim K (Function.uncurry z) := by
  simpa only [Finset.mem_univ, forall_true_left, Finset.card_univ, blockRank_univ] using
    exists_blocks_of_open (K := K) f ho (Finset.univ : Finset ι)

variable [Fintype N]



theorem exists_openProjection_dim {B : Set (N → ℝ)} (hB : B.Nonempty) :
    ∃ J : Finset N, OpenProjection B J ∧ J.card = dim B := by
  classical
  obtain ⟨x,hx⟩ := hB
  have he : project ((↑) : (∅ : Finset N) → N) B = Set.univ :=
    Set.eq_univ_of_forall (fun y => ⟨x,hx,Subsingleton.elim _ _⟩)
  have ha : ∅ ∈ active B := by simpa only [mem_active, OpenProjection, he, interior_univ] using
    (Set.univ_nonempty : (Set.univ : Set ((∅ : Finset N) → ℝ)).Nonempty)
  obtain ⟨J,hJ,hd⟩ := (active B).exists_mem_eq_sup ⟨_,ha⟩ Finset.card
  exact ⟨J,mem_active.mp hJ,hd.symm⟩



theorem exists_sites_of_dim (ι : Type*) [Fintype ι] {B : Set (N → ℝ)}
    (hB : B.Nonempty) {k : ℕ} (hd : k ≤ dim B) :
    ∃ z : ι → N → ℝ, (∀ i, z i ∈ B) ∧
      Fintype.card ι * k ≤ coordinateDim K (Function.uncurry z) := by
  obtain ⟨J,hJ,hc⟩ := exists_openProjection_dim hB
  obtain ⟨z,hz,hr⟩ := exists_sites_of_open (K := K) ι ((↑) : J → N) hJ
  rw [Fintype.card_coe, hc] at hr
  exact ⟨z,hz,(Nat.mul_le_mul_left _ hd).trans hr⟩



theorem exists_fiber_tuple {P : Type*} [Countable P] (p : P → ℝ) (m : ℕ)
    {B : Set (N → ℝ)} (hB : B.Nonempty) {k : ℕ} (hd : k ≤ dim B) :
    ∃ z : Fin m → N → ℝ, (∀ i, z i ∈ B) ∧
      m * k ≤ coordinateDim (coordinateField K p) (Function.uncurry z) := by
  have : Countable (coordinateField K p) := countable_pointField p
  simpa only [Fintype.card_fin] using (exists_sites_of_dim (K := coordinateField K p) (Fin m) hB hd)

end
end Erdos1083.SecantRealData
