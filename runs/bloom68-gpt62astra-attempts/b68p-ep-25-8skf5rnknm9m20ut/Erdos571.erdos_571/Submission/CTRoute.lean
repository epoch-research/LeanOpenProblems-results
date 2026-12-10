import Submission.CTAddress

/-! In a properly colored host, the full route aligns all its port colors
using one swap. One indexed edge relates the two caps by its parity. Thus no
connectedness (nor even the absence of isolates) is needed. -/
namespace E571.CT
open SimpleGraph Function
noncomputable section
variable {W : Type} {G : SimpleGraph W} {P : Pat} {m : ℕ}

structure Routing (P : Pat) (m : ℕ) (G : SimpleGraph W) where
  z : CapV P m ↪ W
  spoke : ∀ v : P.Vert, G.Adj (z (cap (Layout.side v))) (z (port v))
  path : ∀ (e : Fin P.e) (i : Fin (m+1)), G.Adj (z (track P m e i.castSucc)) (z (track P m e i.succ))

theorem routing_of_route (h : Route P m G) : Nonempty (Routing P m G) := by
  obtain ⟨z,hL,hR,hp⟩ := h
  exact ⟨⟨z, Sum.rec hL hR, hp⟩⟩

def paint (P : Pat) (m : ℕ) : CapV P m → Bool
  | .inl b => !(bit (lastLevel m b))
  | .inr (.inl v) => bit (lastLevel m (Layout.side v))
  | .inr (.inr (_,k)) => bit (k.val+1)

private theorem walk_color {c : W → Bool} (hc : Proper G c) {n : ℕ} (p : Seq W n)
    (h : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) (a : Fin (n+1)) :
    c (p a) = (c (p 0) ^^ bit a.val) := by
  induction a using Fin.induction with
  | zero => simp [bit]
  | succ i ih => rw [Bool.eq_not_of_ne (hc (h i)).symm, ih, Fin.val_succ, bit, Bool.xor_not]; rfl

private theorem track_last (e : Fin P.e) : track P m e (.last (m+1)) = port (.inr (P.right e)) := by
  rw [← Fin.succ_last]; simp only [track,Fin.cases_succ,Fin.lastCases_last]

theorem Routing.palette (H : Routing P m G) (e₀ : Fin P.e) {c : W → Bool} (hc : Proper G c) :
    ∃ b : Bool, ∀ v, c (H.z v) = (b ^^ paint P m v) := by
  let b := !(c (H.z (cap false)))
  have hL (i : Fin P.l) : c (H.z (port (.inl i))) = b := Bool.eq_not_of_ne (hc (H.spoke (.inl i))).symm
  have hR (i : Fin P.r) : c (H.z (port (.inr i))) = !(c (H.z (cap true))) := Bool.eq_not_of_ne (hc (H.spoke (.inr i))).symm
  have along (e : Fin P.e) (a : Fin (m+1+1)) : c (H.z (track P m e a)) = (b ^^ bit a.val) := by
    exact (walk_color hc (H.z ∘ track P m e) (H.path e) a).trans (congrArg (· ^^ bit a.val) (hL (P.left e)))
  have ends := along e₀ (.last (m+1))
  rw [track_last, hR, Fin.val_last] at ends
  refine ⟨b, ?_⟩
  rintro (s | (v | ⟨e,k⟩))
  · cases s with
    | false => simp [paint,lastLevel,bit,b]
    | true =>
      change c (H.z (cap true)) = (b ^^ !(bit (m+1)))
      rw [Bool.xor_not, ← ends, Bool.not_not]
  · cases v with
    | inl i => simpa only [paint,Layout.side,Sum.elim_inl,lastLevel,Bool.false_eq_true,if_false,bit,Bool.xor_false] using hL i
    | inr i => exact (hR i).trans ends
  · change c (H.z (mid e k)) = (b ^^ bit (k.val+1))
    simpa only [track,Fin.cases_succ,Fin.lastCases_castSucc,Fin.val_succ,Fin.val_castSucc] using along e k.castSucc.succ

namespace Template
variable (T : Template) (m t : ℕ)

theorem addr_color (v : (T.child m).PV t) :
    paint _ m (T.addr m t v) = ((T.child m).power t).col v := by
  rcases v with (b|r) | ⟨i,(u|⟨e,k⟩)⟩
  · rfl
  · change bit (lastLevel m (Layout.side ((T.power t).decode.symm (.inl r)))) = _
    rw [Layout.side_encode]; rfl
  · change bit (lastLevel m (Layout.side ((T.power t).decode.symm (.inr (i,u))))) = _
    rw [Layout.side_encode]; rfl
  · rfl

theorem addr_edges (H : Routing (T.PowerPattern t) m G) (p : (T.child m).PE t) :
    G.Adj (H.z (T.addr m t (((T.child m).power t).fst p)))
      (H.z (T.addr m t (((T.child m).power t).snd p))) := by
  rcases p with ⟨i,u|⟨e,j⟩⟩
  · change G.Adj (H.z (T.addr m t ((T.child m).slot i (T.newCap m (T.D.col (.inr u))))))
      (H.z (T.addr m t ((T.child m).slot i (T.old m (.inr u)))))
    rw [addr_old,addr_cap]
    simpa only [Layout.side_encode,power_col_slot] using H.spoke ((T.power t).decode.symm (T.slot i (.inr u)))
  · change G.Adj (H.z (T.addr m t ((T.child m).slot i (T.curve m e j.castSucc))))
      (H.z (T.addr m t ((T.child m).slot i (T.curve m e j.succ))))
    rw [addr_curve,addr_curve]; exact H.path _ _

theorem of_route (h : Route (T.PowerPattern t) m G) : ((T.child m).power t).graph ⊑ G := by
  obtain ⟨H⟩ := routing_of_route h
  exact ((T.child m).power t).copy ((T.addr m t).trans H.z) (T.addr_edges m t H)

theorem fit_of_route (h : Route (T.PowerPattern t) m G) (e : Fin (T.PowerPattern t).e) {c : W → Bool}
    (hc : Proper G c) : Fits ((T.child m).PowerPattern t) G c := by
  obtain ⟨H⟩ := routing_of_route h
  obtain ⟨b,hb⟩ := H.palette e hc
  apply ((T.child m).power t).fits ((T.addr m t).trans H.z) (T.addr_edges m t H) b
  intro v; exact (hb _).trans (congrArg (b ^^ ·) (T.addr_color m t v))

/-- Apply the transfer at the numbered parent power, whose port pairs are injective. -/
theorem child_bounds (ht : Transfer) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (he : 0 < Fintype.card T.E)
    (h : T.Bounds β) : (T.child m).Bounds (1/((m:ℝ)+2-β)) := by
  intro t ht₂
  let P := T.PowerPattern t
  have hs := (T.power t).pat_simple
  have hu := (h t ht₂).2
  have tr : RouteUpper P m (1/((m:ℝ)+2-β)) := by
    apply ht P m β hβ hβ'
    all_goals assumption
  obtain ⟨C,hC⟩ := tr
  have en : 0 < P.e := by
    change 0 < Fintype.card (Fin t × T.E)
    rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_pos (by omega) he
  constructor
  · refine ⟨C, fun G _ hf ↦ hC G (fun hr ↦ hf (T.of_route _ _ hr))⟩
  · refine ⟨C, fun G _ c hc hf ↦ hC G (fun hr ↦ hf (T.fit_of_route _ _ hr ⟨0,en⟩ hc))⟩

end Template
end
end E571.CT
