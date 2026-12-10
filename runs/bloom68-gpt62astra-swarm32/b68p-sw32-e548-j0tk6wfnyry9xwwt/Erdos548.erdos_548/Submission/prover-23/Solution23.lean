import Submission.MaskInd
import Submission.Fits
import Submission.Rank23

/-! # The rooted failure-count bound and its leaf application -/

open Finset SimpleGraph
open scoped BigOperators
namespace Erdos548.Rank23
open Rooted
variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]

theorem mass_realizes (T : SimpleGraph V) (hT : T.IsAcyclic) (G : SimpleGraph W)
    (M : Finset V) (r : V) (hr : r ∈ M) :
    mass G (Realizes T G M r) ≤ (M.card-1) * (Fintype.card W * Fintype.card (Rank W)) := by
  classical
  let C := Fintype.card W * Fintype.card (Rank W)
  apply MaskInd.forest_induction T hT (fun M r => mass G (Realizes T G M r) ≤ (M.card-1)*C) _ _ _ M r hr
  · intro r; simp [mass, failAt]
  · intro B r s hr hs hc ih
    have hg : Grafts G (Realizes T G B s) (Realizes T G (insert r B) r) := by
      intro u x S D ha hu hx hxd hsub
      exact (Realizes.addRoot hr hs hc ha hu hx).mono (insert_subset hxd hsub)
    have hpos := card_pos.mpr (show B.Nonempty from ⟨s,hs⟩)
    calc
      _ ≤ C + mass G (Realizes T G B s) := mass_graft _ _ _ hg
      _ ≤ C + (B.card-1)*C := Nat.add_le_add_left ih _
      _ = _ := by rw [Nat.add_comm C, ← Nat.succ_mul, card_insert_of_notMem hr]; congr 1; omega
  · intro A B r hrA hrB hcap hxy hA hB
    have hg : Glues (Realizes T G A r) (Realizes T G B r) (Realizes T G (A∪B) r) := by
      intro u S S₁ S₂ h₁ h₂ hd hf₁ hf₂
      exact (Realizes.merge hrA hrB hcap hxy hd hf₁ hf₂).mono (union_subset h₁ h₂)
    have he := card_union_add_card_inter A B
    have hnA := card_pos.mpr (show A.Nonempty from ⟨r,hrA⟩)
    have hnB := card_pos.mpr (show B.Nonempty from ⟨r,hrB⟩)
    rw [hcap, card_singleton] at he
    calc
      _ ≤ _ := mass_glue _ _ _ _ hg
      _ ≤ _ := Nat.add_le_add hA hB
      _ = _ := by rw [← Nat.add_mul]; congr 1; omega

private lemma mass_eq {G : SimpleGraph W} {P : W → Finset W → Prop}
    (hbad : ∀ (π : Rank W) u v, G.Adj u v → ¬P u (before π u v)) :
    mass G P = (2 * G.edgeSet.ncard) * Fintype.card (Rank W) := by
  classical
  have hsum (π : Rank W) (u : W) : (∑ v, failAt G P π u v) = G.degree u := by
    calc
      _ = ∑ v, if G.Adj u v then 1 else 0 := by
        apply sum_congr rfl
        intro v _; by_cases ha : G.Adj u v <;> simp [failAt, ha, hbad]
      _ = _ := by rw [sum_boole, ← neighborFinset_eq_filter]; rfl
  have he : G.edgeSet.ncard = G.edgeFinset.card := by rw [← coe_edgeFinset, Set.ncard_coe_finset]
  simp only [mass, hsum, G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, nsmul_eq_mul, he]
  exact Nat.mul_comm ..

theorem solve (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let y : Fin n := ⟨0, by omega⟩
    have : Subsingleton (Fin (0+1)) := (inferInstance : Subsingleton (Fin 1))
    exact ⟨⟨⟨fun _ ↦ y, fun {u v} huv ↦ (huv.ne (Subsingleton.elim ..)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim ..⟩⟩
  | succ k =>
    by_contra h
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨r, hlr, hun⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let B := univ.erase l
    have hrB : r ∈ B := by simp [B, hlr.ne.symm]
    have hbad (π : Rank (Fin n)) (u v : Fin n) (ha : G.Adj u v) :
        ¬Realizes T G B r u (before π u v) := by
      intro hf
      have had := Realizes.addRoot (by simp [B] : l ∉ B) hrB (fun i _ hi => hun i hi) ha.symm
        (by simp) hf
      have he : insert l B = univ := by simp [B]
      exact h ((he ▸ had : Realizes _ _ univ _ _ _).of_univ)
    have hb := mass_realizes T hT.isAcyclic G B r hrB
    rw [mass_eq hbad] at hb
    have bc : B.card = k+1 := by simp [B]
    rw [bc, Nat.add_sub_cancel, ← Nat.mul_assoc] at hb
    have hpos : 0 < Fintype.card (Rank (Fin n)) := Fintype.card_pos_iff.mpr ⟨Fintype.equivFin _⟩
    have hN := Nat.le_of_mul_le_mul_right hb hpos
    rw [Fintype.card_fin] at hN
    have hq : (2 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ (k : ℚ) * n := by exact_mod_cast hN
    push_cast at H
    linarith

end Erdos548.Rank23
