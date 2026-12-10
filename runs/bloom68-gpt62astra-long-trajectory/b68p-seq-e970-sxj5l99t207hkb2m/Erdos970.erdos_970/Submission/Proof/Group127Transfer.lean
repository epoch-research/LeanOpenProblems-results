import Submission.Proof.Group127Supply
import Submission.Proof.Group127Bank
import Submission.Proof.Group127Grid
import Submission.Proof.Group127PacketRow

/-! # Actual normalized high hypothesis for Packet126

Only the shared CRT lift, the grid label, and integer-box population are
used. This file transfers both the unsplit mean and the q-absolute mean;
`packet_high` outputs the literal `Slots.integrand` with the bank-weight
normalization of `physical_catalogue`. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Packet126 LinePack125 Real
open scoped BigOperators Classical
noncomputable section
variable (F : Family)

def bank {g : Key F.r} (ne : (targets F g).Nonempty) := Bank.uniform (targets F g) ne (fun _ => target_prime F)

def ginner {J : ℕ} [NeZero J] (N b k H R : ℕ) (P : ℝ) (g : Key F.r) (p q : ℕ) :=
  𝔼 u ∈ g.1.rows, gridEntry (J:=J) F N b k H R P g p q u

theorem grid_inner_close {J : ℕ} [NeZero J] (N b k H R : ℕ) {P : ℝ} (pp : 0<P) {g : Key F.r} (hg : g ∈ groups F H)
    {p : ℕ} (pr : p.Prime) (above : F.cap<p) (lo : P≤p) (hi : (p:ℝ)<2*P) (sep : 2*H<p) (q : ℕ) (hq : q ∈ ints g.Q) :
    ‖inner F N b (k+1) H p R g q - ginner (J:=J) F N b (k+1) H R P g p q‖ ≤ gridError N b (k+1) J g.h g.Q := by
  have nr : g.1.rows.Nonempty := card_pos.mp (by rw [Box.card_rows]; exact prod_pos fun i _ => (box_spec F (group_box F hg)).2.1 i)
  unfold inner ginner; rw [← expect_sub_distrib]; apply (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le nr ?_)
  exact fun u _ => grid_close F N b k H R pp hg pr above lo hi sep q hq u

theorem grid_unsplit {J : ℕ} [NeZero J] (N b k H R : ℕ) {P δ : ℝ} (pp : 0<P) {g : Key F.r} (hg : g ∈ groups F H)
    {p : ℕ} (pr : p.Prime) (above : F.cap<p) (lo : P≤p) (hi : (p:ℝ)<2*P) (sep : 2*H<p)
    (high : 6*δ ≤ ‖joint F N b (k+1) H p R g‖) (mesh : gridError N b (k+1) J g.h g.Q ≤ δ) :
    5*δ ≤ ‖𝔼 q ∈ ints g.Q, ginner (J:=J) F N b (k+1) H R P g p q‖ := by
  let z := 𝔼 q ∈ ints g.Q, ginner (J:=J) F N b (k+1) H R P g p q
  have nq : (ints g.Q).Nonempty := card_pos.mp (card_ints _ ▸ (box_spec F (group_box F hg)).1)
  have h : ‖joint F N b (k+1) H p R g-z‖ ≤ δ := by
    unfold joint z; rw [← expect_sub_distrib]; apply (RCLike.norm_expect_le (K:=ℝ)).trans (expect_le nq ?_)
    exact fun q hq => (grid_inner_close F N b k H R pp hg pr above lo hi sep q hq).trans mesh
  change 5*δ ≤ ‖z‖; linarith only [high,(le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans h)]

/-- This is the post-grid *true prime bank* score that is sampled by the
packet theorem. No external equality identifying a CRT digit, or high
empirical-score hypothesis, occurs here. -/
theorem packet_high {J V : ℕ} [NeZero J] (N b k H R : ℕ) {P δ : ℝ} (pp : 0<P) (dt : 0<δ)
    {g : Key F.r} (hg : g ∈ groups F H) (pos : ∀ i, 0<g.S i) (bound : ∀ i x, (population g pos).name i x < V) (hV : 0<V)
    {p : ℕ} (pr : p.Prime) (above : F.cap<p) (lo : P≤p) (hi : (p:ℝ)<2*P) (sep : 2*H<p)
    (high : 6*δ ≤ qscore F N b (k+1) H p R g) (mesh : gridError N b (k+1) J g.h g.Q ≤ δ) (ne : (targets F g).Nonempty) :
    let B := bank F ne; let w := glyph g.m R; let W := ruleWeight (J:=J) F N b (k+1) H P g
    5*δ ≤ ∑ q ∈ B.Q, (B.weight q:ℝ) * ‖𝔼 y, (population g pos).integrand bound (crtRule g.h W) g.m g.h (gridLabel (J:=J) P p)
      (residueDigits hV (fun s => w s p)) (fun s => w s p) q y‖ := by
  dsimp only
  let W := ruleWeight (J:=J) F N b (k+1) H P g
  let w := glyph g.m R; let j := gridLabel (J:=J) P p; let A := population g pos; let B := bank F ne
  have mean (q) : (𝔼 y, A.integrand bound (crtRule g.h W) g.m g.h j (residueDigits hV (fun s => w s p)) (fun s => w s p) q y) =
      ginner (J:=J) F N b (k+1) H R P g p q := by
    apply Eq.trans _ (population_mean g pos (gridEntry (J:=J) F N b (k+1) H R P g p q))
    apply expect_congr rfl; intro y _; exact packet_row (H:=H) pos bound hV pr above j W (fun q u bad => by simp [W,ruleWeight,packetWeight,bad]) q y
  change 5*δ ≤ ∑ q ∈ B.Q, (B.weight q:ℝ) * ‖𝔼 y, A.integrand bound (crtRule g.h W) g.m g.h j (residueDigits hV (fun s => w s p)) (fun s => w s p) q y‖
  simp_rw [mean]
  have h₀ : 6*δ ≤ ∑ q ∈ B.Q, (B.weight q:ℝ)*‖inner F N b (k+1) H p R g q‖ := bank_high F (by positivity) ne high
  have h₁ : ∑ q ∈ B.Q, (B.weight q:ℝ)*‖inner F N b (k+1) H p R g q‖ ≤
       (∑ q ∈ B.Q, (B.weight q:ℝ)*‖ginner (J:=J) F N b (k+1) H R P g p q‖) + δ := by
    calc _ ≤ ∑ q ∈ B.Q, ((B.weight q:ℝ)*(‖ginner (J:=J) F N b (k+1) H R P g p q‖+δ)) := by
               apply sum_le_sum; intro q hq; apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast B.nonneg q hq)
               have h := (grid_inner_close F N b k H R pp hg pr above lo hi sep q (mem_inter.mp hq).1).trans mesh
               linarith only [(le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans h)]
         _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul]; rw [show ∑ q ∈ B.Q, (B.weight q:ℝ) = 1 by exact_mod_cast B.total,one_mul]
  linarith only [h₀,h₁]

end
end Erdos970.Research.Group127
