import Submission.PacketLocal1
import Submission.PacketData23

/-! Common signed-field metadata and wall codes give the exact transducer/kernel
agreement contract used by the near-frame decoder, including both bad orientations. -/
namespace Erdos66.Roll.Packet

variable {M : Model} {t s q n n' : ℕ}

theorem packetEq23_of_wallSig (H : ∀ c ∈ M.shared23 t s, Ready M c t s q)
    (hn : n%q=n'%q) (hw : wallSig M t s q n (M.shared23 t s) = wallSig M t s q n' (M.shared23 t s)) :
    M.packetEq23 n n' t s q := by
  intro r c hc
  refine ⟨fun u v d hd e _ ↦ wall_kern23 H hw hn r c hc u v (O:=e) hd, fun d e ↦ ?_⟩
  let he := congrFun hw ⟨c,hc⟩
  have ha := collision_iff M he ((H c hc).small n) ((H c hc).small n') r d e
  have hb := collision_swap_iff M he ((H c hc).small n) ((H c hc).small n') r d e
  simpa only [jLabel, iLabel, targetX, targetY, hn] using And.intro ha hb

theorem packetEq23_of_facts (cap depth bound pmin : ℕ → ℕ) (sgn : ℕ → ℕ → Bool)
    (F : ∀ c ∈ M.shared23 t s, Signed3.LocalFact M c (cap c) (depth c) (bound c) (pmin c) (sgn c))
    (hcap : ∀ c ∈ M.shared23 t s, M.k t ≤ cap c ∧ M.k s ≤ cap c)
    (hn : n%q=n'%q) (hw : wallSig M t s q n (M.shared23 t s) = wallSig M t s q n' (M.shared23 t s)) :
    M.packetEq23 n n' t s q :=
  packetEq23_of_wallSig (fun c hc ↦ ready_of_localFact (F c hc) (hcap c hc).1 (hcap c hc).2) hn hw

end Erdos66.Roll.Packet
