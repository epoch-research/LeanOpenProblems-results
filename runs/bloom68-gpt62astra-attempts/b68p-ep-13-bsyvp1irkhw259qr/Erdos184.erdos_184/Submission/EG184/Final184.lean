import Submission.EG184.Active184
import Submission.EG184.Compress184
import Submission.EG184.Pure184

/-! # Summable overhead in the dyadic density reduction

At average-degree scale `d = 2^j` strip cycles of length greater than `d*(j+1)^2`.
The DFS batches have retirement size `6*d*(j+1)^4`: their relative duplication
is at most `1/(6*(j+1)^2)`. In each small dense batch the compression cost is
paid for by the vertices saved. A bounded increasing coefficient absorbs both
the long cycles and the duplicated vertices at every density scale. -/

open SimpleGraph
open scoped Classical
namespace EG184Work
namespace Final184

/-- A density-capped estimate. The graph may have isolated vertices. -/
private def Cap (j : ℕ) (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), 2 * G.edgeFinset.card ≤ 2^j * Fintype.card V →
    (cost G : ℝ) ≤ c * Fintype.card V

private noncomputable def coeff (B : ℝ) (j : ℕ) := (2 - 1 / ((j : ℝ) + 1)) * B

private theorem coeff_lower {B : ℝ} (hB : 0 ≤ B) (j : ℕ) : B ≤ coeff B j := by
  have hd : 1 / ((j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  unfold coeff
  nlinarith

private theorem coeff_upper {B : ℝ} (hB : 0 ≤ B) (j : ℕ) : coeff B j ≤ 2*B := by
  have h : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
  unfold coeff
  nlinarith

/-- A single scalar payment, with slack uniform even at `z=1`. -/
private theorem payment {z B c c' n s k : ℝ} (hz : 1 ≤ z) (hB : 6 ≤ B)
    (hc : c = (2-1/z)*B) (hc' : c' = (2-1/(z+1))*B)
    (hn : 0 ≤ n) (hc₀ : 0 ≤ c) (hk : k * z^2 ≤ n)
    (hs : 6*z^2*s ≤ (6*z^2+1)*n) : k + c*s ≤ c'*n := by
  have hpos : 0 < z := by linarith
  have hcB : c ≤ 2*B := by rw [hc]; nlinarith [div_pos (by norm_num : (0:ℝ) < 1) hpos]
  have hgap : (c'-c)*(z*(z+1)) = B := by rw [hc,hc']; field_simp; ring
  have hi : 0 ≤ c'-c := nonneg_of_mul_nonneg_left (hgap ▸ (by linarith : 0 ≤ B)) (by positivity)
  have hpay : c+6 ≤ 6*z^2*(c'-c) := by
    have hdiff : 0 ≤ (c'-c)*(z*(z-1)) := mul_nonneg hi (mul_nonneg hpos.le (by linarith))
    nlinarith
  apply le_of_mul_le_mul_left (a := (6:ℝ)*z^2) _ (by positivity)
  have hsum := mul_le_mul_of_nonneg_left hs hc₀
  have hnp := mul_le_mul_of_nonneg_right hpay hn
  linarith only [show 6*(k*z^2) ≤ 6*n by linarith, hsum, hnp]

private theorem one_step {A J j : ℕ} {B : ℝ}
    (save : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ), J ≤ j →
      Fintype.card V ≤ 16 * 2 ^ j * (j+1)^4 → 2^j * Fintype.card V < 2 * G.edgeFinset.card →
      ∃ (h q : ℕ) (Q : SimpleGraph (Fin q)),
        2*q + h ≤ 2*Fintype.card V ∧ 2*Q.edgeFinset.card ≤ 2^j*q ∧ cost G ≤ A*h + cost Q)
    (hj : J ≤ j) (hjpos : 0 < j) (hB : 6 ≤ B) (hA : 2*(A:ℝ) ≤ B)
    (prev : Cap j (coeff B j)) : Cap (j+1) (coeff B (j+1)) := by
  classical
  intro V _ G hm
  let n := Fintype.card V
  let d : ℕ := 2^j
  let z : ℕ := j+1
  let t : ℕ := d*z^2
  let b : ℕ := (6*z^2)*t
  have hd : 0 < d := by dsimp [d]; positivity
  have hz : 1 ≤ z := Nat.succ_pos _
  have ht : 2 ≤ t := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide) hjpos
    exact (show 2 ≤ d by simpa [d] using h).trans (Nat.le_mul_of_pos_right d (by positivity))
  have hb : 1 ≤ b := by change 0 < 6*z^2*t; positivity
  have hcap : G.edgeFinset.card ≤ d*n := by rw [pow_succ] at hm; dsimp only [d,n]; nlinarith only [hm]
  obtain ⟨H,k,hHG,hlen,hkt,hstrip⟩ := Boost184.strip_long_cycles G t
  have hk : k*z^2 ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc d*(k*z^2) = k*t := by dsimp [t];ring
         _ ≤ G.edgeFinset.card := (Nat.le_add_right ..).trans hkt
         _ ≤ d*n := hcap
  obtain ⟨m,P,hD,hsmall,htotal⟩ := exists_dfs_packing H hb ht hlen
  let s := ∑ i, Fintype.card (P i).verts
  have hs : (6*z^2)*s ≤ (6*z^2+1)*n := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
    calc t*((6*z^2)*s) = b*s := by dsimp [b];ring
         _ ≤ (b+t)*n := htotal
         _ = t*((6*z^2+1)*n) := by dsimp [b];ring
  have hbsize : 2*b+t ≤ 16*d*z^4 := by
    dsimp [b,t]; have : 1 ≤ z^2 := Nat.one_le_pow _ _ hz
    nlinarith [Nat.mul_le_mul_left (d*z^2) this]
  let c := coeff B j
  have hc : B ≤ c := coeff_lower (by linarith) _
  have hc₀ : 0 ≤ c := by linarith
  have each (i : Fin m) : (cost (P i).coe : ℝ) ≤ c* Fintype.card (P i).verts := by
    let E := (P i).coe
    by_cases he : 2*E.edgeFinset.card ≤ d*Fintype.card (P i).verts
    · exact prev E he
    obtain ⟨h,q,Q,hq,heQ,hcost⟩ := save E j hj ((hsmall i).trans hbsize) (Nat.lt_of_not_ge he)
    have hQ := prev Q (by simpa using heQ)
    simp only [Fintype.card_fin] at hQ
    have hc1 : (cost E : ℝ) ≤ (A:ℝ)*h + cost Q := by exact_mod_cast hcost
    have hc2 : (2:ℝ)*q + h ≤ 2*Fintype.card (P i).verts := by exact_mod_cast hq
    have hmul := mul_le_mul_of_nonneg_left hc2 hc₀
    have hh := mul_le_mul_of_nonneg_right (hA.trans hc) (Nat.cast_nonneg h)
    change (cost E : ℝ) ≤ _
    linarith only [hc1,hQ,hmul,hh]
  have hsum : (cost H : ℝ) ≤ c * (s:ℝ) := by
    have h := Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ each i
    rw [← Finset.mul_sum] at h
    push_cast [s]
    refine (show (cost H : ℝ) ≤ ↑(∑ i, cost (P i).coe) by exact_mod_cast cost_le_sum_cost_of_image P hD).trans ?_
    simpa using h
  have hwhole : (cost G : ℝ) ≤ (k:ℝ) + cost H := by
    exact_mod_cast (Pure184.split_cost hHG).trans (Nat.add_le_add_right hstrip _)
  refine (hwhole.trans (add_le_add_right hsum _)).trans ?_
  apply payment (z := (z : ℝ)) (B := B) (by exact_mod_cast hz) hB (by simp [c,coeff,z])
    (by simp [coeff,z]) (by positivity) hc₀ (by exact_mod_cast hk) (by exact_mod_cast hs)

/-- The vertex retirement in `ActiveSaving` pays uniformly for all the dyadic stages. -/
theorem linear_of_active (active : ActiveSaving) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), (cost G : ℝ) ≤ C*Fintype.card V := by
  obtain ⟨A,J,save⟩ := active
  let B : ℝ := 6 + 2*A + 2^(J+2)
  have hB : 6 ≤ B := by dsimp [B]; linarith [show (0:ℝ) ≤ 2*A by positivity, show (0:ℝ) ≤ 2^(J+2) by positivity]
  have hA : 2*(A:ℝ) ≤ B := by dsimp [B]; linarith [show (0:ℝ) ≤ 2^(J+2) by positivity]
  have small {j : ℕ} (hj : j ≤ J+2) : Cap j (coeff B j) := by
    intro V _ G hm
    have hdn : G.edgeFinset.card ≤ 2^j * Fintype.card V := by omega
    have hjB : (2:ℝ)^j ≤ B := by
      have := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hj
      dsimp [B]; linarith [Nat.cast_nonneg (α:=ℝ) A]
    calc (cost G : ℝ) ≤ (2:ℝ)^j * Fintype.card V := by exact_mod_cast (cost_le_card_edgeFinset G).trans hdn
         _ ≤ _ := mul_le_mul_of_nonneg_right (hjB.trans (coeff_lower (by linarith) _)) (by positivity)
  have cap : ∀ j, Cap j (coeff B j) := by
    intro j
    induction j with
    | zero => exact small (by omega)
    | succ j ih =>
      by_cases hj : J+1 ≤ j
      · exact one_step save (by omega) (by omega) hB hA ih
      · exact small (by omega)
  refine ⟨2*B, by linarith, fun {V} _ G ↦ ?_⟩
  let n := Fintype.card V
  have he : G.edgeFinset.card ≤ n^2 := card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow ..)
  have hh : n ≤ 2^n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  refine (cap (n+1) G ?_).trans (mul_le_mul_of_nonneg_right (coeff_upper (by linarith) _) (by positivity))
  rw [pow_succ]; dsimp only [n] at he hh ⊢; nlinarith [Nat.mul_le_mul_right (Fintype.card V) hh]

end Final184

/-- Absolute cycle/edge partition bound. Transfer across finite vertex universes by a bijection. -/
theorem linear184 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
    (cost G : ℝ) ≤ C*Fintype.card V := by
  obtain ⟨C,hC,h⟩ := Final184.linear_of_active (active184 (compress184 pure184))
  refine ⟨C,hC,fun {V} _ G ↦ ?_⟩
  let f := (Fintype.equivFin V).toEmbedding
  have hG := h (G.map f)
  simpa only [cost_map, Fintype.card_fin] using hG

end EG184Work
