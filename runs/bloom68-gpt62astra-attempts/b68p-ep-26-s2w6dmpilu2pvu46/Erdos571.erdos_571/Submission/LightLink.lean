import Submission.LightLinkCopy
import Submission.LightLinkGraph

/-! The light-link transfer. The ordinary forcing hypothesis only sees a
simple graph, so the pattern must not request multiple private cables for
one pair of vertices. -/

namespace E571
open Finset Function SimpleGraph
noncomputable section

/-- The forcing criterion from a positive density of paths with capped windows. -/
def LightSimpleStatement := ∀ (P : Pattern) (k K M A : ℕ) (s : ℝ), P.Rigid →
  Injective (fun e ↦ (P.l e,P.r e)) → 0 ≤ s → s < 1 → Forces P s →
  ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset (Word V (k+3))), 0 < Fintype.card V →
    (∀ w, G.degree w ≤ K*d) → (∀ f ∈ S, IsPath G f) → WindowCap S (k+1) M →
    Fintype.card V*d^(k+3) ≤ A*S.card →
    C*(Fintype.card V : ℝ)^(1/((k:ℝ)+2-s)) < d → Cabled P k G

/-- The link has order at most `2 K d` and size at least `d^(k+3)/(n B)`.
Choosing the input coefficient once makes this strictly supercritical. -/
private lemma light_density (k K B : ℕ) (F s : ℝ) (hF : 0 < F) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n d v e : ℕ, 0 < n → v ≤ 2*K*d → d^(k+3) ≤ n*B*e →
      C * (n : ℝ)^(1/((k:ℝ)+2-s)) < d → F * (v : ℝ)^(1+s) < e := by
  let r : ℝ := k+2-s
  let H : ℝ := B*F*(2*(K:ℝ))^(1+s)
  have hr : 0 < r := by dsimp [r]; linarith [show (0:ℝ) ≤ k by positivity]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let C : ℝ := (H+1)^(1/r)
  have hC : 0 < C := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨C,hC,?_⟩
  intro n d v e hn hv he hlarge
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hCd : 0 < C*(n:ℝ)^(1/r) := mul_pos hC (Real.rpow_pos_of_pos hn' _)
  have hd : (0:ℝ) < d := hCd.trans hlarge
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x^(1/r))^r = x := by
    rw [← Real.rpow_mul hx, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hlt := Real.rpow_lt_rpow hCd.le hlarge hr
  change (C*(n:ℝ)^(1/r))^r < (d:ℝ)^r at hlt
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn'.le _), hroot _ hn'.le,
    show C^r = H+1 from hroot _ (by linarith)] at hlt
  have hmain : (n:ℝ)*B*(F*(2*(K:ℝ)*d)^(1+s)) < (d:ℝ)^(k+3) := calc
    _ = H * n * (d:ℝ)^(1+s) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*(K:ℝ)) hd.le]; dsimp only [H]; ring
    _ < (d:ℝ)^r * (d:ℝ)^(1+s) := mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (by nlinarith only [hn'.le] : H*n ≤ (H+1)*n) hlt) (Real.rpow_pos_of_pos hd _)
    _ = _ := by
      rw [← Real.rpow_add hd, ← Real.rpow_natCast]
      congr 1; dsimp only [r]; push_cast; ring
  have he' : (d:ℝ)^(k+3) ≤ (n:ℝ)*B*e := by exact_mod_cast he
  apply lt_of_le_of_lt _ (lt_of_mul_lt_mul_left (hmain.trans_le he') (by positivity))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hv) (by linarith)) hF.le

/-- Many short-window-capped records force the cable of a rigid simple pattern. -/
theorem lightLink : E571.LightSimpleStatement := by
  intro P k K M A s rigid simple hs hs' hforce
  obtain ⟨F,hF,force⟩ := hforce
  let B := A * LightLink.loss k M
  obtain ⟨C,hC,den⟩ := light_density k K B F s hF hs hs'
  refine ⟨C,hC,?_⟩
  intro V _ G _ d S hn hdeg hp hcap hmany hlarge
  classical
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  obtain ⟨W,hW⟩ := LightLink.pack S hp hcap
  have hsize : d^(k+3) ≤ Fintype.card V * B * W.rows.card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hn
    calc
      _ ≤ A*S.card := hmany
      _ ≤ A*(Fintype.card V * Fintype.card V * LightLink.loss k M * W.rows.card) := Nat.mul_le_mul_left A hW
      _ = _ := by dsimp only [B]; ring
  have hv : Fintype.card W.link.V ≤ 2*K*d := by simpa only [Nat.mul_assoc] using W.vertices_le (K*d) hdeg
  have hrows := den _ _ _ _ hn hv hsize hlarge
  have hpos : (0:ℝ) < W.rows.card := lt_of_le_of_lt (by positivity) hrows
  have hcopy := force W.link.graph (hrows.trans_le (by exact_mod_cast W.edges_ge))
  exact LightLink.copy_cable simple rigid hcopy (W.cable (card_pos.mp (by exact_mod_cast hpos)))

end
end E571
