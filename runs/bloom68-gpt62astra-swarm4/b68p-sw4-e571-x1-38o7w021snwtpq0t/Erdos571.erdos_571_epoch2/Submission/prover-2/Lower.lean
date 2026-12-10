import Submission.LowerGraph
import Submission.LowerAsymp

namespace Erdos571.Aux.Pattern
open Finset Fintype Filter Asymptotics Function SimpleGraph MvPolynomial
open scoped BigOperators Classical
noncomputable section

private lemma step {R A B Z K : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype Z] [DecidableEq B]
    [DecidableEq Z] [Field K] [Algebra (ZMod 2) K] [Fintype K] [Nonempty A]
    (T : Pattern R A B) (t : ℕ) {P : MvPolynomial (A × Feat (Z × B) (Lab B)) (ZMod 2)} (hP : P ≠ 0)
    (hfree : ∀ c : Coeff A (Z × B) (Lab B) K, aeval c P ≠ 0 → (T.blow (Fin t)).Free (host c))
    (hslots : 2 ≤ card (Z × B)) (h2 : card A < 2*card B)
    (hgen : 2*P.totalDegree ≤ card K) (hK : 9 ≤ card K) :
    (card K)^(2*card B-card A) ≤ 2 * extremalNumber (2*(card K)^card B) (T.blow (Fin t)) := by
  classical
  let s : Finset (Coeff A (Z × B) (Lab B) K) := univ.filter fun c => aeval c P ≠ 0
  have hs : card (Coeff A (Z × B) (Lab B) K) ≤ 2*s.card := generic_half hP hgen
  have hK0 : (card K : ℝ) ≠ 0 := by positivity
  have hu : ((Fintype.card (Lab B → K) : ℕ) : ℝ) * ((card K : ℝ) ^ card A)⁻¹ =
      (card K : ℝ) ^ (2*card B - card A) := by
    rw [pow_sub₀ _ hK0 h2.le]; simp [Lab]
  have h8 : 8 < ((card K : ℝ) ^ (2*card B - card A)) := by
    have h9 := Nat.le_self_pow (Nat.sub_ne_zero_of_lt h2) (card K)
    exact_mod_cast (show 8 < (card K)^(2*card B - card A) from by omega)
  have H := exists_many_passes (A := A) (I := Z×B) (X := Lab B) (K := K) hslots s
  obtain ⟨c,hc,hcount⟩ := H hs (by rwa [hu])
  have hf := hfree c (mem_filter.mp hc).2
  have hlo := (host_lower c).trans (card_edgeFinset_le_extremalNumber hf)
  have hNV : card (Host B K) = 2 * (card K) ^ card B := by simp [Host]
  rw [hNV] at hlo
  rw [hu, div_le_iff₀ (by norm_num : (0:ℝ)<2)] at hcount
  rw [mul_comm (#(univ.filter (passes c)) : ℝ) 2] at hcount
  have hh : card K ^ (2*card B-card A) ≤ 2 * (univ.filter (passes c)).card := by exact_mod_cast hcount
  exact hh.trans (Nat.mul_le_mul_left 2 hlo)

set_option maxHeartbeats 500000 in
/-- The extremal number of a sufficiently high rooted blowup of a pattern with `a`
interior vertices and `b` edges is at least of order `n^(2 - a/b)`. -/
theorem power_lower {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    [Nonempty A] (T : Pattern R A B) (hab : card A ≤ card B) :
    ∃ s : ℕ, ∀ t ≥ s, (fun n : ℕ => (n : ℝ) ^ (2 - (card A : ℝ) / card B)) =O[atTop]
        (fun n : ℕ => (extremalNumber n (T.blow (Fin t)) : ℝ)) := by
  classical
  let Z := Fin (card R * card B + 2)
  let J := A × Feat (Z × B) (Lab B)
  have hZ : card R * card B + 1 < card Z := by simp [Z]
  have ha := Fintype.card_pos (α := A)
  have hb : 0 < card B := ha.trans_le hab
  have h2 : card A < 2 * card B := by omega
  obtain ⟨P,s,hP,hfree⟩ := T.avoids (F := ZMod 2) (Classical.arbitrary A) hZ
  let D := max (2*P.totalDegree) 9
  have hslots : 2 ≤ card (Z × B) := by
    simp only [Fintype.card_prod, Z, Fintype.card_fin]
    calc 2 ≤ card R * card B + 2 := by omega
         _ ≤ _ := Nat.le_mul_of_pos_right _ hb
  refine ⟨s, ?_⟩
  intro t ht
  apply PolynomialLower.bigO_of_geometric_bound (p := 2) (C := 2) (by norm_num) hb h2.le
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).eventually_ge_atTop D,
    eventually_ge_atTop 1] with k hk hk0
  let K := GaloisField 2 k
  let := Fintype.ofFinite K
  have hcard : card K = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k (by omega)
  have hK : 9 ≤ card K := by rw [hcard]; exact (le_max_right _ _).trans hk
  have hh := step (K := K) T t hP (fun c hc => hfree K c hc t ht) hslots h2
    ((le_max_left _ _).trans (by rwa [hcard])) hK
  rwa [hcard] at hh

end
end Erdos571.Aux.Pattern
