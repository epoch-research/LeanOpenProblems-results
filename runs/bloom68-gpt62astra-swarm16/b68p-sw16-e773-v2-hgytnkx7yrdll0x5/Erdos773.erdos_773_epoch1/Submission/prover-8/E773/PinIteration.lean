import Submission.E773.PinUnwrap
import Submission.E773.PinReturn
import Submission.E773.PinColumns
import Submission.E773.PinFinish

/-! Rich-column slope pinning with a fixed multiplier at every precision.
A finite ladder of gaps has initial length `B`, growth at most `R`, and final length `N`.
The number of scales can be fixed when `N` is a fixed power of the ray length. -/
noncomputable section
namespace E773.Pin
open Finset

private theorem rowNear_mono {θ : ℤ → ℝ} {q : ℕ} {γ e e' : ℝ} {S T : Finset ℤ}
    (h : RowNear θ q γ e S) (hTS : T ⊆ S) (he : e ≤ e') : RowNear θ q γ e' T :=
  fun x hx ↦ (h x (hTS hx)).mono he

private lemma pin_step_small {p q B R D L : ℕ} {u : ℝ} (hu : 0 ≤ u) (hL : 0 < L)
    (hB : 1 ≤ B) (hR : 1 ≤ R) (hq : q ≤ B) (hp : p ≤ R * L)
    (hbudget : 256 * (R:ℝ) * B^ (2:ℕ) * u * (D:ℝ)^2 ≤ 1) :
    ((p:ℝ) * (2 * (B:ℝ)^2 * u / L) + (q:ℝ)*(2*u)) * (D:ℝ)^2 ≤ 1 / 64 := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hp' : (p:ℝ) ≤ R*L := by exact_mod_cast hp
  have hq' : (q:ℝ) ≤ B := by exact_mod_cast hq
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hmain : (p:ℝ)*(2*(B:ℝ)^2*u/L) ≤ R*(2*(B:ℝ)^2*u) := calc
    _ ≤ (R*(L:ℝ))*(2*(B:ℝ)^2*u/L) := mul_le_mul_of_nonneg_right hp' (by positivity)
    _ = _ := by field_simp
  have hQB : (q:ℝ) ≤ R*(B:ℝ)^2 := by
    exact hq'.trans ((le_self_pow₀ hB' (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hR'))
  have hsec : (q:ℝ)*(2*u) ≤ R*(2*(B:ℝ)^2*u) :=
    (mul_le_mul_of_nonneg_right hQB (by positivity)).trans_eq (by ring)
  have h := mul_le_mul_of_nonneg_right (add_le_add hmain hsec) (sq_nonneg (D:ℝ))
  linarith only [h, hbudget]

private lemma pin_step_radius {q p B L : ℕ} {u : ℝ} (hu : 0 ≤ u) (hp : 0 < p)
    (hL : 0 < L) (hq : q ≤ B) (hLp : L ≤ B*p) :
    (q:ℝ)*(2*u)/p ≤ 2*(B:ℝ)^2*u/L := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  apply (div_le_div_iff₀ hp' hL').mpr
  calc
    _ ≤ (B:ℝ)*(2*u)*((B:ℝ)*p) := mul_le_mul
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity))
        (by exact_mod_cast hLp) (by positivity) (by positivity)
    _ = _ := by ring

/-- Explicit ladder, with the denominator `q` chosen once at the initial scale. -/
theorem pin_on_ladder {E : Finset ℤ} {θ : ℤ → ℝ} {N B K X D R J : ℕ}
    {u : ℝ} {L : ℕ → ℕ}
    (hsupply : GapSupply E θ N B u) (hEB : E ⊆ Icc (-(X:ℤ)) X)
    (hdE : X ≤ K * E.card) (hX : 0 < X) (hK : 1 ≤ K) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hspan : 8 * (K * B^(J+1)) ≤ X) (hD : 32 * (K * B^(J+1)) ≤ D)
    (hu : 0 ≤ u) (hbudget : 256 * (R:ℝ) * (B:ℝ)^2 * u * (D:ℝ)^2 ≤ 1)
    (hstart : L 0 = B) (hend : L J = N)
    (hrange : ∀ i ≤ J, B ≤ L i ∧ L i ≤ N) (hgrow : ∀ i < J, L (i+1) ≤ R * L i) :
    ∃ (q : ℕ) (γ : ℝ) (S : Finset ℤ), 0 < q ∧ q ≤ B ∧ S ⊆ E ∧
      E.card ≤ B^(J+1) * S.card ∧ RowNear θ q γ (2*(B:ℝ)^2*u/N) S := by
  have hEpos : 0 < E.card := Nat.pos_of_mul_pos_left (hX.trans_le hdE)
  have hBpos : 0 < B := hB
  have hDpos : 1 ≤ D := (show 0 < 32 * (K * B^(J+1)) by positivity).trans_le hD
  obtain ⟨q, α, S₀, hq, hqB, _, hS₀, hcard₀, hrow₀⟩ :=
    hsupply E Subset.rfl (card_pos.mp hEpos) B le_rfl (hstart ▸ (hrange 0 (Nat.zero_le J)).2)
  suffices H : ∀ i ≤ J, ∃ (γ : ℝ) (S : Finset ℤ), S ⊆ E ∧ E.card ≤ B^(i+1) * S.card ∧
      RowNear θ q γ (2*(B:ℝ)^2*u/L i) S by
    obtain ⟨γ,S,hS,hcard,hrow⟩ := H J le_rfl
    exact ⟨q,γ,S,hq,hqB,hS,hcard,hend ▸ hrow⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨α,S₀,hS₀,by simpa using hcard₀,?_⟩
    apply rowNear_mono hrow₀ Subset.rfl
    rw [hstart]
    have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
    apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hB')).mpr
    have hpow := le_self_pow₀ hB' (by decide : 2 ≠ 0)
    nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*u by positivity)]
  | succ i ih =>
    intro hi
    have hij : i < J := hi
    obtain ⟨γ,S,hS,hcard,hrow⟩ := ih hij.le
    have hSpos : 0 < S.card := Nat.pos_of_mul_pos_left (hEpos.trans_le hcard)
    obtain ⟨p,a,T,hp,hpL,hLp,hTS,hST,hnew⟩ :=
      hsupply S hS (card_pos.mp hSpos) (L (i+1)) (hrange _ hi).1 (hrange _ hi).2
    have hTE := hTS.trans hS
    have hcard' : E.card ≤ B^(i+1+1)*T.card := calc
      _ ≤ B^(i+1) * (B * T.card) := hcard.trans (Nat.mul_le_mul_left _ hST)
      _ = _ := by rw [pow_succ B (i+1), Nat.mul_assoc]
    have hbound : X ≤ (K * B^(J+1)) * T.card := calc
      _ ≤ K * (B^(i+1+1) * T.card) := hdE.trans (Nat.mul_le_mul_left K hcard')
      _ ≤ K * (B^(J+1) * T.card) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hBpos (Nat.add_le_add_right hi 1)))
      _ = _ := (Nat.mul_assoc ..).symm
    have hrec := returnAt_of_dense (K := K * B^(J+1)) (show 0 < K * B^(J+1) by positivity) hspan hD
      (hTE.trans hEB) hbound
    have hbox (x : ℤ) (hx : x ∈ T) : |(x:ℝ)| ≤ X := by
      have h := mem_Icc.mp (hEB (hTE hx))
      exact_mod_cast (abs_le.mpr h : |x| ≤ (X:ℤ))
    have hLpos : 0 < L i := hBpos.trans_le (hrange _ hij.le).1
    obtain ⟨γ',hγ'⟩ := rowNear_unwrap hp hbox (rowNear_mono hrow hTS le_rfl) hnew hrec
      (by positivity) (by positivity) hDpos
      (pin_step_small hu hLpos hB hR hqB (hpL.trans (hgrow _ hij)) hbudget)
    exact ⟨γ',T,hTE,hcard',rowNear_mono hγ' Subset.rfl
      (pin_step_radius hu hp (hBpos.trans_le (hrange _ hi).1) hqB hLp)⟩

end E773.Pin
