import Submission.Proof.Focus127Line

/-! # Finite publicly normalized single-group interface

`qscore` averages over the *whole integer* target dyad (and takes the norm
after averaging the masked slot tuple). Thus restricting the family's
allowed bank `F.Q` does not give any artificial density boost. -/
namespace Erdos970.Research.Focus127
open Finset Group127 Supply126 Surplus127 LinePack125 Packet126 ClassSmooth126 Real
open scoped BigOperators Classical
noncomputable section

/-- The packet handoff needs only the indicated raw physical scores; no
signed pooling, grid approximation, or symbolic compatibility assumption. -/
theorem group_fits (F : Family) {N b k H R G V K d S j P : ℕ} [NeZero G] {I : Finset ℕ} {g : Key F.r}
    {δ : ℝ} (dt : 0<δ) (pp : 0<P) (hV : 0<V) (hg : g ∈ groups F H) (ine : I.Nonempty)
    (owners : ∀ p ∈ I, p.Prime ∧ F.cap<p ∧ P≤p ∧ p<2*P ∧ 2*H<p)
    (high : ∀ p ∈ I, 6*δ ≤ qscore F N b (k+1) H p R g)
    (alphabetSize : ∀ i, 2*g.S i ≤ V) (cap : ∀ i, K≤g.S i) (lo : ∀ i, d≤g.S i)
    (kp : 0<K) (dp : 0<d) (qlo : 1<g.Q) (height : g.h.natAbs<g.Q)
    (mesh : gridError N b (k+1) G g.h g.Q ≤ δ) (risk : (F.r*K:ℝ)^2/d ≤ δ)
    (cost : momentBudget F.r K j g.Q (V^F.r) (2*g.Q) (1/((Group127.targets F g).card:ℝ)) ≤ δ*((S+1:ℕ)*δ^(2*j))) :
    ∃ (ne : (Group127.targets F g).Nonempty) (τ : ℚ), δ ≤ (τ:ℝ) ∧ 0<τ ∧
      let B := bank F ne; let W := ruleWeight (J:=G) F N b (k+1) H P g; let cat := catalogue F.r K G V
      let menu := fun (w : Record F.r K G V) => w.menu (crtRule g.h W) g.m g.h S τ
      (∀ w ∈ cat, Width B (menu w) S) ∧ (∀ p ∈ I, ∃ w ∈ cat, Fits B (glyph g.m R) (menu w) τ p) := by
  obtain ⟨p,hp⟩ := ine
  have dens := density F hg (owners p hp).2.2.2.2 (high p hp)
  have ne := card_pos.mp (Nat.cast_pos.mp ((mul_pos (by linarith : 0<6*δ) (Nat.cast_pos.mpr (show 0<g.Q by omega))).trans_le dens))
  let B := bank F ne; let W := ruleWeight (J:=G) F N b (k+1) H P g
  have pos := (box_spec F (group_box F hg)).2.1
  have bd := alphabet F pos alphabetSize
  obtain ⟨τ,tlo,tp,thi,risk',erase⟩ := rounded_threshold dt risk cost
  have win := Bank.uniform_window ne (fun _ => target_prime F) qlo (fun _ h => (mem_Ico.mp (mem_inter.mp h).1).1)
  have up q (h : q ∈ B.Q) : q≤2*g.Q := (mem_Ico.mp (mem_inter.mp h).1).2.le
  have hh q (h : q ∈ B.Q) := mode_unit_of_height g.h (group_mode F hg).1 (height.trans_le (mem_Ico.mp (mem_inter.mp h).1).1)
  have unit (z q) (_ : q ∈ B.Q) u : ‖W z q u‖ ≤ 1 := packetWeight_unit _ _ _ (group_mode F hg).1 _ _ _ _ _ _
  have f := physical_catalogue (population g pos) bd cap lo kp dp (NeZero.pos G) hV win up g.h hh W unit I
    (glyph g.m R) (gridLabel P) tp risk' (by simpa using erase) (by
      intro t ht; obtain ⟨pr,ab,low,hi,sep⟩ := owners t ht
      exact thi.trans (packet_high F N b k H R (Nat.cast_pos.mpr pp) dt hg pos bd hV pr ab (by exact_mod_cast low)
        (by exact_mod_cast hi) sep (high t ht) mesh ne))
  exact ⟨ne,τ,tlo,tp,f.2.1,f.2.2.2⟩

end
end Erdos970.Research.Focus127
