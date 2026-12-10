import Submission.Pattern
import Submission.Regular
import Submission.Rich
import Submission.Tidy
import Submission.Sparse

/-! # Transferring an upper bound through a two-hub lift

Apply regularization at the new exponent. The short-path cleanup either finds the
model in a concentrated region or gives pinned paths to which the old upper bound
can be applied. In both cases the model lifts to a copy of the *same* pattern.
-/

namespace E571
open SimpleGraph

theorem upper_lift (F : Pattern) (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (hF : Upper F x) (hR : Rigid F) : Upper (liftPat F k hk) (1 / ((k : ℝ) + 1 - x)) := by
  classical
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 1 < (k : ℝ) + 1 - x := by linarith
  have hpos : 0 < (k : ℝ) + 1 - x := zero_lt_one.trans hden
  let y := 1 / ((k : ℝ) + 1 - x)
  have hy : 0 < y := one_div_pos.mpr hpos
  have hy' : y < 1 := (div_lt_iff₀ hpos).mpr (by simpa only [one_mul] using hden)
  obtain ⟨K,hK,hreg⟩ := regularize y hy hy'
  obtain ⟨D,A,L,htidy⟩ := tidy_or_model F hk hK fun _j hj hjk ↦ rich_forces F hK hj hjk
  obtain ⟨U,hU,hsparse⟩ := tidy_forces (K := K) (A := A) (L := L) F hk x hx hx' hF hR
  obtain ⟨C,hC,hCprop⟩ := hreg (D+1) U hU
  refine ⟨C,hC,?_⟩
  intro V _ G _ hG
  obtain ⟨m,H,d,hm,hd,hscale,hdeg,⟨c⟩⟩ := hCprop G hG
  have hm' : 0 < Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hm
  have hmH : HubModel F k H := (htidy H d (by omega) hm' hdeg).elim id
    (hsparse H d hm' (by omega) (by simpa only [Fintype.card_fin] using hscale)
      (fun v ↦ (hdeg v).2))
  obtain ⟨f,hf⟩ := lift_models F k hk hmH
  exact ⟨f.trans c.toEmbedding, fun e ↦ c.toHom.map_adj (hf e)⟩

end E571
