import Submission.Proof.Group127Transfer
import Submission.Proof.Group127Moment

/-! # Consumer of the selected group: one short menu catalogue, all fits

No `high` hypothesis on a packet score or empirical sample, no supplied
prime count, and no free choice of a glyph or owner-dependent mask. The
only tests beyond the extraction and dyad geometry are finite numerical
sampling, mesh and moment inequalities. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Packet126 LinePack125 Real
open scoped BigOperators Classical
noncomputable section
variable (F : Family)

/-- The reduced integer quotient really is an index glyph for the original
true physical representative at every modulus, even at a masked nonunit. -/
theorem glyph_physical (m R p q : ℕ) : ((R%(p*m):ℕ):ZMod q) + (p*m:ℕ)*glyph m R q p = (R:ZMod q) := by
  unfold glyph; exact_mod_cast (congrArg ((↑) : ℕ → ZMod q) (Nat.mod_add_div R (p*m)))

/-- Combined high-score, moment and actual-fit handoff. `I` is the same
subset of many owners furnished by `Selected`; there is only one key. -/
theorem catalogue_of_budget {N b k H R J V K d S j : ℕ} [NeZero J] {P δ : ℝ} {O I : Finset ℕ} {g : Key F.r}
    (sel : Selected F N b (k+1) H R O δ g I) (dt : 0<δ) (pp : 0<P) (hV : 0<V)
    (owners : ∀ p ∈ I, p.Prime ∧ F.cap<p ∧ P≤p ∧ (p:ℝ)<2*P ∧ 2*H<p)
    (pos : ∀ i, 0<g.S i) (bound : ∀ i x, (population g pos).name i x < V) (cap : ∀ i, K ≤ g.S i) (lo : ∀ i, d ≤ g.S i)
    (kp : 0<K) (dp : 0<d) (qlo : 1<g.Q) (height : g.h.natAbs<g.Q)
    (mesh : gridError N b (k+1) J g.h g.Q ≤ δ) (risk : (F.r*K:ℝ)^2/d ≤ δ)
    (cost : momentBudget F.r K j g.Q (V^F.r) (2*g.Q) (1/((targets F g).card:ℝ)) ≤ δ*((S+1:ℕ)*δ^(2*j))) :
    ∃ (ne : (targets F g).Nonempty) (τ : ℚ), δ ≤ (τ:ℝ) ∧ 0 < τ ∧
      let B := bank F ne; let W := ruleWeight (J:=J) F N b (k+1) H P g; let cat := catalogue F.r K J V
      let menu := fun (w : Record F.r K J V) => w.menu (crtRule g.h W) g.m g.h S τ
      log cat.card ≤ log J+2*(F.r:ℝ)*K*log V ∧ (∀ w ∈ cat, Width B (menu w) S) ∧
      (∀ p ∈ I, ∃ w ∈ cat, Fits B (glyph g.m R) (menu w) τ p) := by
  obtain ⟨p,hp⟩ := sel.ne
  have h6 : 0<6*δ := by positivity
  have dens := density F sel.group (owners p hp).2.2.2.2 (sel.absolute p hp)
  have ne : (targets F g).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos h6 (Nat.cast_pos.mpr (box_spec F (group_box F sel.group)).1)).trans_le dens))
  let B := bank F ne; let W := ruleWeight (J:=J) F N b (k+1) H P g
  obtain ⟨τ,τlo,τp,τhi,risk',erase⟩ := rounded_threshold dt risk cost
  refine ⟨ne,τ,τlo,τp,?_⟩
  have win := Bank.uniform_window ne (fun _ => target_prime F) qlo (fun _ h => (mem_Ico.mp (mem_inter.mp h).1).1)
  have upper q (h : q ∈ B.Q) : q≤2*g.Q := (mem_Ico.mp (mem_inter.mp h).1).2.le
  have hh q (h : q ∈ B.Q) := mode_unit_of_height g.h (group_mode F sel.group).1 (height.trans_le (mem_Ico.mp (mem_inter.mp h).1).1)
  have hw (z q) (_ : q ∈ B.Q) u : ‖W z q u‖ ≤ 1 := ClassSmooth126.packetWeight_unit _ _ _ (group_mode F sel.group).1 _ _ _ _ _ _
  have h := physical_catalogue (population g pos) bound cap lo kp dp (NeZero.pos J) hV win upper g.h hh W hw I (glyph g.m R) (gridLabel P) τp risk' (by simpa using erase) (by
    intro s hs; obtain ⟨pr,ab,low,hi,sp⟩ := owners s hs
    exact τhi.trans (packet_high F N b k H R pp dt sel.group pos bound hV pr ab low hi sp (sel.absolute s hs) mesh ne))
  exact ⟨h.1,h.2.1,h.2.2.2⟩

end
end Erdos970.Research.Group127
