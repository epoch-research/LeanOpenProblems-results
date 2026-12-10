import Submission.SceneData14
import Submission.SceneEuclidEnd4
import Submission.AffineMotion22

/-! # The nonvisiting terminal on the actual finite frames -/

namespace Erdos101.SceneData14
open Filter Finset EuclideanGeometry
noncomputable section

/-- Keep exactly `G` in copy `t`, with moving slots `u,v` and the original static tag. -/
def Frame.primary (B : Frame) (G : Finset B.E) (t : ℕ) (u v : Fin 3) (hne : u ≠ v) :
    ForkSpec22.Primary B.R B.R B.E where
  edges := G
  l := B.row u
  r := B.row v
  a := B.static ∘ B.pin
  u := B.point t
  v := B.point t
  pairs := (B.pair u v hne).injOn
  true_line := by
    intro e _
    apply (B.collin t e).subset
    refine Set.insert_subset ?_ (Set.insert_subset ?_ (Set.singleton_subset_iff.mpr ?_))
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self u)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self v)
  true_ne := by
    intro e _
    obtain ⟨_, hp, hs⟩ := Sum.elim_injective.mp (B.inject t)
    exact ⟨(hs _ _).symm, (hs _ _).symm, hp.ne ((B.distinct e).ne hne)⟩

private abbrev R3 := (ℝ × ℝ) × ℝ
open Classical in
private def cap (S : Finset R3) :=
  ∀ p v : R3, (S.filter fun x ↦ ∃ t : ℝ, x = p + t • v).card ≤ 4
open Classical in
private def dircap (S : Finset R3) :=
  ∀ l : R3 →ₗ[ℝ] ℝ, l ≠ 0 → (S.filter fun d ↦ l d = 0).card ≤ 4
private def adj (D : Finset R3) (x y : R3) := ∃ d ∈ D, ∃ t : ℝ, d ≠ 0 ∧ t ≠ 0 ∧ x-y = t • d

open Classical in
/-- The spatial estimate used by `SceneEuclidEnd4.nonvisit_false`. -/
abbrev Spatial := ∀ K : ℕ, 0 < K → ∃ N, ∀ n ≥ N, ∀ X Y D : Finset R3,
  X.card ≤ n → Y.card ≤ n → D.card ≤ n → cap X → cap Y → dircap D →
  K * ((X ×ˢ Y).filter fun e ↦ adj D e.1 e.2).card < n^2

open Classical in
/-- The literal flat-switch output of `Seeded.nonvisiting_flat` is impossible on
these primary drawings when the retained edges are dense on the hyperfilter. -/
theorem Family.primary_end (D : Family) (keep : ∀ i, Finset (D.scene i).E)
    (t : ℕ) (u v : Fin 3) (hne : u ≠ v) (sparse : Spatial) {K : ℕ} (hK : 0 < K)
    (hd : ∀ᶠ i in hyperfilter ℕ,
      (Fintype.card ((D.scene i).A ⊕ (D.scene i).R))^2 ≤ K * (keep i).card) :
    (∀ᶠ i in hyperfilter ℕ,
      let P := (D.scene i).primary (keep i) t u v hne
      ∃ (a b : (D.scene i).R → ℝˣ) (T : Finset (D.scene i).E), T ⊆ P.edges ∧
        P.edges.card^2 ≤ 3 * (P.edges.image P.l).card * (P.edges.image P.r).card * T.card ∧
        ∀ e ∈ T, P.gain e = a (P.l e) * b (P.r e)) → False := by
  intro flat
  let P (i : ℕ) := (D.scene i).primary (keep i) t u v hne
  refine SceneEuclidEnd4.nonvisit_false sparse hK (fun i ↦ Fintype.card (D.scene i).Sites)
    (fun m ↦ (D.large m).frequently) (fun i ↦ (P i).edges) (fun i ↦ (P i).l) (fun i ↦ (P i).r)
    (fun i ↦ (P i).u) (fun i ↦ (P i).v) (fun i ↦ (P i).a) (fun i ↦ (D.scene i).host)
    (fun i ↦ (P i).gain) ?_ flat
  filter_upwards [hd] with i hi
  let B := D.scene i
  have hp : Function.Injective (B.point t) := (Sum.elim_injective.mp (B.inject t)).2.1
  have hR : Fintype.card B.R ≤ Fintype.card B.Sites :=
    Fintype.card_le_of_injective Sum.inr Sum.inr_injective
  have hA : Fintype.card B.A ≤ Fintype.card B.Sites :=
    Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  refine ⟨(P i).pairs, B.cap, hp.injOn, hp.injOn, fun _ _ ↦ B.memR t _, fun _ _ ↦ B.memR t _,
    fun e _ ↦ B.memA (B.pin e), (card_le_univ _).trans hR, (card_le_univ _).trans hR,
    (SceneEuclidEnd4.tag_card_le (keep i) B.pin B.static).trans hA, hi, ?_⟩
  intro e he
  have hg := (P i).gain_spec he
  exact ⟨hg.1, hg.2.1⟩

end
end Erdos101.SceneData14
