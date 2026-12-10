import Submission.HRTerminals
import Submission.HRPacking
import Submission.HRAssembly

/-! High-path routing for a two-capped subdivision from a reservoir. -/
namespace E571
open SimpleGraph Finset Function HR

/-- One private connector per indexed edge, with only its prescribed ends shared. -/
theorem highRouting : HighRouting := by
  classical
  intro P m j _hj hjm
  let h := max 1 P.l
  let t := m+1-j
  let M := h + P.r + 2 + P.e*m + t
  have hh : 0 < h := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hl : P.l ≤ h := le_max_right ..
  have ht : j+t = m+1 := Nat.add_sub_of_le hjm
  refine ⟨h, M, hh, by dsimp [M]; omega, ?_⟩
  intro V G R
  obtain ⟨T⟩ := terminals P R hl t (by dsimp [M]; omega)
  let S := univ.map T.emb
  have memS (a : Bool ⊕ P.Vert) : T.emb a ∈ S := mem_map_of_mem _ (mem_univ _)
  have hcS : S.card = 2 + (P.l + P.r) := by simp [S, Pat.Vert]
  let W (e : Fin P.e) := Interior (m := m) G (T.emb (.inr (.inl (P.left e))))
    (T.emb (.inr (.inr (P.right e))))
  have get (e : Fin P.e) (B : Finset V) (hs : S ⊆ B) (hcB : B.card ≤ S.card + P.e*m) :
      ∃ f : Fin m ↪ V, W e f ∧ ∀ k, f k ∉ B := by
    let i := (P.left e).castLE hl
    have ha : R.x i ∈ B := by
      rw [← T.left_eq (P.left e)]
      exact hs (memS _)
    have hxu : R.x i ≠ T.emb (.inr (.inr (P.right e))) := by
      rw [← T.left_eq (P.left e)]
      exact T.emb.injective.ne (by simp)
    have cn := connector R i t (T.right_mem (P.right e)) B ha (hs (memS _)) hxu
      (by dsimp [M]; omega)
    rw [ht, ← T.left_eq (P.left e)] at cn
    exact interior_of_clean cn
  obtain ⟨f, hw, hdis⟩ := pack P.e m S W get
  refine assemble P T.emb f (fun a i eq ↦ hdis i (eq ▸ memS a)) ?_ T.right_adj hw
  intro i
  rw [T.first_eq, T.left_eq]
  exact R.adjx _

end E571
