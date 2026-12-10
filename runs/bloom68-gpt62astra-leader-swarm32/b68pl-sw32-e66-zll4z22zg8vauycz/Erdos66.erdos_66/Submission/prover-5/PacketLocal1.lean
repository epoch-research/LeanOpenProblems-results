import Submission.PacketSwap1
import Submission.LocalField16
import Submission.Signed3

/-! The signed field contract supplies every hypothesis of the sparse packet equivalences. -/
namespace Erdos66.Roll.Packet
open Finset
variable {M : Model} {c t s q : ℕ}

theorem decodes_of_nz {i : ℕ} (hnz : (M.slope c i : ZMod (M.p c)) ≠ 0) : Decodes M c i :=
  fun x y _ hy ↦ (M.eq_decCoord_iff c i x y hy hnz).symm

/-- Pointwise packet chart validity; exact common-wall semantics in either orientation. -/
structure Ready (M : Model) (c t s q : ℕ) : Prop where
  small : ∀ n, Small M c n t s q
  left_dec : ∀ r : Fin q, Decodes M c (iLabel M t r)
  right_dec : ∀ n (r : Fin q), Decodes M c (jLabel M s q n r)

theorem ready_of_localFact {K H C pmin : ℕ} {sg : ℕ→Bool}
    (hf : Signed3.LocalFact M c K H C pmin sg) (ht : M.k t ≤ K) (hs : M.k s ≤ K) :
    Ready M c t s q := by
  have hi (r : Fin q) : iLabel M t r < K := (Nat.mod_lt _ (M.k_pos t)).trans_le ht
  have hj (n : ℕ) (r : Fin q) : jLabel M s q n r < K := (Nat.mod_lt _ (M.k_pos s)).trans_le hs
  refine ⟨?_, fun r ↦ decodes_of_nz (hf.nz (hi r)), fun n r ↦ decodes_of_nz (hf.nz (hj n r))⟩
  intro n r d e
  apply M.card_rootFinset_le_two <;> [exact hf.nz (hi r); exact hf.nz (hj n r); exact hf.sum_nz (hi r) (hj n r)]

theorem ready_kern_congr {n n' : ℕ} (H : Ready M c t s q)
    (h : cellSig M c t s q n = cellSig M c t s q n') (r : Fin q)
    (u v : Tag) {I O : ℕ} (hI : I < 2) :
    M.kern23 c n (iLabel M t r) (jLabel M s q n r) u v I O =
    M.kern23 c n' (iLabel M t r) (jLabel M s q n' r) u v I O :=
  kern23_eq M h (H.small _) (H.small _) r u v hI (H.left_dec _) (H.right_dec n r) (H.right_dec n' r)

theorem kern_congr_same_labels {n n' : ℕ} (H : Ready M c t s q)
    (h : cellSig M c t s q n = cellSig M c t s q n') (hres : n%q = n'%q) (r : Fin q)
    (u v : Tag) {I O : ℕ} (hI : I < 2) :
    M.kern23 c n (iLabel M t r) (jLabel M s q n r) u v I O =
    M.kern23 c n' (iLabel M t r) (jLabel M s q n r) u v I O := by
  have := ready_kern_congr H h r u v (O:=O) hI
  simpa only [jLabel, hres] using this

theorem wall_kern23 {n n' : ℕ} {D : Finset ℕ} (H : ∀ c ∈ D, Ready M c t s q)
    (h : wallSig M t s q n D = wallSig M t s q n' D) (hres : n%q = n'%q)
    (r : Fin q) (c : ℕ) (hc : c ∈ D) (u v : Tag) {I O : ℕ} (hI : I < 2) :
    M.kern23 c n (iLabel M t r) (jLabel M s q n r) u v I O =
    M.kern23 c n' (iLabel M t r) (jLabel M s q n r) u v I O :=
  kern_congr_same_labels (H _ hc) (congrFun h ⟨c,hc⟩) hres r u v hI

theorem wall_bad {n n' : ℕ} {D : Finset ℕ} (H : ∀ c ∈ D, Ready M c t s q)
    (h : wallSig M t s q n D = wallSig M t s q n' D) (hres : n%q = n'%q)
    (r : Fin q) :
    (Bad M D n (iLabel M t r) (jLabel M s q n r) ↔ Bad M D n' (iLabel M t r) (jLabel M s q n r)) ∧
    (Bad M D n (jLabel M s q n r) (iLabel M t r) ↔ Bad M D n' (jLabel M s q n r) (iLabel M t r)) := by
  have := bad_congr M h (fun c hc ↦ (H c hc).small n) (fun c hc ↦ (H c hc).small n') r
  simpa only [jLabel, hres] using this

end Erdos66.Roll.Packet
