import Submission.R970.SourceLift14
import Submission.R970.RowScales11

/-! # Original economy controls every extended all-terminal graph

The signed source is kept fixed at `B` while the small word (modulus `g`) changes freely;
no phase matches on the small word are assumed. -/

namespace Erdos970.RowLift11
open SourceLift14 RowScales11 Real Filter

/-- Reduced height at the terminal radius. -/
noncomputable def height (A : ℚ) (R : ℝ) : ℝ := A.den + |(A.num : ℝ)| / R

private theorem ratio {x H T R Q : ℝ} (hx : 0 ≤ x) (hH : 0 < H) (hT : 0 < T)
    (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hr : H/(T*R) ≤ 4*Q) :
    1 + (x+T)/(T*R) ≤ 6*Q*(1+x/H) := by
  have hr0 := zero_lt_one.trans_le hR
  have hRinv : 1/R ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hR
  have hxh : 0 ≤ x/H := div_nonneg hx hH.le
  have hh : x/(T*R) = (x/H)*(H/(T*R)) := by field_simp
  have hT' : T/(T*R) = 1/R := by field_simp
  rw [add_div, hh, hT']
  linarith only [mul_le_mul_of_nonneg_left hr hxh, hRinv, hQ, mul_nonneg (zero_le_one.trans hQ) hxh]

/-- Coarse bound on the row graph using economy on the ORIGINAL frozen prefix. -/
theorem row_bound {H R Q E : ℝ} {m g : ℕ} {rm rt : ℤ} {B : ℚ}
    (hH : 0 < H) (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hm : 0 < m) (hg : 0 < g)
    (hr : rt ≡ rm [ZMOD (m:ℤ)]) (ht₀ : 0 ≤ rt) (ht : rt < (m*g:ℕ))
    (hc : H / (((m*g:ℕ):ℝ)*R) ≤ 4*Q)
    (he : ((row B m rm).den:ℝ) * (1+|(B:ℝ)|/H) ≤ E) :
    height (row B (m*g) rt) R ≤ 6*Q*(g:ℝ)*E := by
  let T := m*g
  have hT : 0 < (T:ℝ) := by exact_mod_cast Nat.mul_pos hm hg
  let F := (row B (m*g) rt).den
  have hu := row_economy_mul_le B hm hg hr hH
  have hb := (row_graph_height B ht₀ ht (zero_lt_one.trans_le hR)).trans
    (mul_le_mul_of_nonneg_left (ratio (abs_nonneg (B:ℝ)) hH hT hR hQ hc) (Nat.cast_nonneg F))
  apply hb.trans
  calc
    _ = 6*Q*((F:ℝ)*(1+|(B:ℝ)|/H)) := by dsimp [F]; ring
    _ ≤ 6*Q*((g:ℝ)*E) := mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))) (by linarith)
    _ = _ := by ring

/-- Obtain the radius budget from ANY one physical terminal in the box.
No frequency information, prime distribution, or integrality of `H` is used. -/
theorem ratio_of_terminal {H T P R Q : ℝ} (hT : 0 < T) (hR : 0 < R) (hP : 0 < P)
    (hQ : 0 ≤ Q) (hPR : P ≤ 2*R) (hrow : H/(T*P) ≤ 2*Q) : H/(T*R) ≤ 4*Q := by
  apply (div_le_iff₀ (mul_pos hT hR)).mpr
  have h := (div_le_iff₀ (mul_pos hT hP)).mp hrow
  calc
    H ≤ _ := h
    _ ≤ 2*Q*(T*(2*R)) := by gcongr
    _ = _ := by ring

/-- Identical scale budget from a certified dyadic lower on the parent product. -/
theorem ratio_of_leaf {H T P R Q : ℝ} (hT : 0 < T) (hR : 0 < R) (hQ : 0 < Q)
    (hPR : P ≤ 2*R) (hparent : H/(2*Q) ≤ T*P) : H/(T*R) ≤ 4*Q := by
  apply (div_le_iff₀ (mul_pos hT hR)).mpr
  have h := (div_le_iff₀ (by linarith : 0 < 2*Q)).mp hparent
  calc
    H ≤ _ := h
    _ ≤ T*(2*R)*(2*Q) := by gcongr
    _ = _ := by ring

/-- No row economy hypothesis after the mesoscopic extension. The physical datum is
only the original congruence and the original-prefix economy, together with the length
and prime log ranges of the small list and one terminal width bound. -/
theorem graph_height {A C H R Q : ℝ} {s m : ℕ} {B : ℚ} {rm rt : ℤ}
    (e : Envelope A C s H R Q) (u : List ℕ) (hsize : u.length ≤ s+1)
    (hp : ∀ p∈u, log (p:ℝ) ≤ C*(log H)^(0.08:ℝ))
    (hm : 0 < m) (hu : 0 < u.prod) (hr : rt ≡ rm [ZMOD (m:ℤ)])
    (ht₀ : 0 ≤ rt) (ht : rt < (m*u.prod:ℕ))
    (hc : H/(((m*u.prod:ℕ):ℝ)*R) ≤ 4*Q)
    (he : ((row B m rm).den:ℝ) * (1+|(B:ℝ)|/H) ≤ H^(0.001:ℝ)) :
    let F := row B (m*u.prod) rt
    height F R ≤ R^(0.01:ℝ) ∧ (height F R)^2 ≤ R ∧ ∀ P:ℕ, R < (P:ℝ) → F.den < P := by
  have hH := zero_lt_one.trans e.one_lt_H
  have hQ : 1 ≤ Q := (by norm_num : (1:ℝ) ≤ 2).trans e.two_le_Q
  have hb := row_bound hH e.one_lt_R.le hQ hm hu hr ht₀ ht hc he
  let F := row B (m*u.prod) rt
  have hK : height F R ≤ R^(0.01:ℝ) := calc
    _ ≤ 6*Q*(u.prod:ℝ)*H^(0.001:ℝ) := hb
    _ ≤ 6*Q*H^(0.001:ℝ)*H^(0.001:ℝ) := by gcongr; exact e.word_prod_nat u hsize hp
    _ = 6*Q*H^(0.002:ℝ) := by rw [mul_assoc, ← Real.rpow_add hH]; norm_num
    _ ≤ _ := e.absorb
  have hR := zero_lt_one.trans e.one_lt_R
  have hKF : (F.den:ℝ) ≤ height F R := by apply le_add_of_nonneg_right; positivity
  exact ⟨hK, e.height_sq (hKF.trans' (Nat.cast_nonneg _)) hK, fun P hP => e.den_lt_nat hK hKF hP⟩

end Erdos970.RowLift11

#print axioms Erdos970.RowLift11.graph_height
