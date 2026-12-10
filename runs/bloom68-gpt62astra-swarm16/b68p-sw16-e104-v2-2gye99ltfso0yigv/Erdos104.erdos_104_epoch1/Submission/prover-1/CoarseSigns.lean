import Submission.E104Partition
import Submission.TransverseCharts
import Submission.SignVisits
noncomputable section
open MvPolynomial E104Partition SignRadical
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
namespace Erdos104.CoarseSigns
abbrev Idx (k r : ℕ) := Fin (k * Nat.clog 2 r)
def unary {J : Type*} (bisect : Bisector) (r : ℕ) (x : J → Fin 2 → ℝ) (W : Finset J) :
    Idx 2 r → RPoly (Fin 2) :=
  (exists_partition_signs bisect (k := 2) (by decide) r W x).choose
theorem unary_spec {J : Type*} (bisect : Bisector) (r : ℕ) (x : J → Fin 2 → ℝ) (W : Finset J) :
    let P := unary bisect r x W
    (∀ i, P i ≠ 0) ∧ (∑ i, (P i).totalDegree) ≤ 16 * (r - 1) ∧
    ∀ τ : Idx 2 r → SignType, (∀ i, τ i ≠ 0) →
      r ^ 2 * (W.filter fun j => (fun i => SignType.sign (eval (x j) (P i))) = τ).card ≤ W.card :=
  (exists_partition_signs bisect (k := 2) (by decide) r W x).choose_spec
theorem locally_constant_signs {σ ι : Type*} [Finite ι] (P : ι → RPoly σ) (a : σ → ℝ)
    (ha : ∀ i, eval a (P i) ≠ 0) :
    ∀ᶠ z in nhds a, (fun i => SignType.sign (eval z (P i))) = fun i => SignType.sign (eval a (P i)) := by
  have H (i : ι) : ∀ᶠ z in nhds a, SignType.sign (eval z (P i)) = SignType.sign (eval a (P i)) := by
    rcases lt_or_gt_of_ne (ha i) with hn | hp
    · exact ((P i).continuous_eval.continuousAt.eventually_lt continuousAt_const hn).mono fun _ hz => by
        rw [sign_neg hz, sign_neg hn]
    · exact (continuousAt_const.eventually_lt (P i).continuous_eval.continuousAt hp).mono fun _ hz => by
        rw [sign_pos hz, sign_pos hp]
  exact (Filter.eventually_all.mpr H).mono fun _ hz => funext hz
example {M : Type*} (bisect : Bisector) (r : ℕ) (S : Finset M) (z : M → Fin 4 → ℝ) :
    ∃ Q : Idx 4 r → RPoly (Fin 4), (∀ i, Q i ≠ 0) ∧
      (∑ i, (Q i).totalDegree) ≤ 64 * (r - 1) ∧
      ∀ τ : Idx 4 r → SignType, (∀ i, τ i ≠ 0) →
        r ^ 4 * (S.filter fun j => (fun i => SignType.sign (eval (z j) (Q i))) = τ).card ≤ S.card :=
  exists_partition_signs bisect (k := 4) (by decide) r S z
abbrev JointIdx (r : ℕ) := Idx 2 r ⊕ Idx 4 r
def joint {r : ℕ} (P : Idx 2 r → RPoly (Fin 2)) (Q : Idx 4 r → RPoly (Fin 4)) :
    JointIdx r → RPoly (Fin 4) :=
  Sum.elim (fun i => rename (Fin.castAdd 2) (P i)) Q
theorem joint_left {r : ℕ} (P : Idx 2 r → RPoly (Fin 2)) (Q : Idx 4 r → RPoly (Fin 4))
    (z : Fin 4 → ℝ) (i : Idx 2 r) :
    eval z (joint P Q (.inl i)) = eval (fun j : Fin 2 => z (Fin.castAdd 2 j)) (P i) :=
  eval_rename ..
theorem joint_count (r : ℕ) : Fintype.card (JointIdx r) ≤ 6 * (r - 1) := by
  simp only [JointIdx, Idx, Fintype.card_sum, Fintype.card_fin]
  have h₂ := factorCount_scale_le 2 r
  have h₄ := factorCount_scale_le 4 r
  omega
theorem joint_degree {r : ℕ} (P : Idx 2 r → RPoly (Fin 2)) (Q : Idx 4 r → RPoly (Fin 4))
    (hd₂ : (∑ i, (P i).totalDegree) ≤ 16 * (r-1)) (hd₄ : (∑ i, (Q i).totalDegree) ≤ 64 * (r-1)) :
    (∑ i, (joint P Q i).totalDegree) ≤ 80 * (r - 1) := by
  rw [Fintype.sum_sum_type]
  change (∑ i, ((rename (Fin.castAdd 2)) (P i)).totalDegree) + ∑ i, (Q i).totalDegree ≤ _
  have h := (Finset.sum_le_sum fun (i : Idx 2 r) _ => totalDegree_rename_le (Fin.castAdd 2) (P i)).trans hd₂
  omega
theorem ambient_codes {M : Type*} {r : ℕ} (P : Idx 2 r → RPoly (Fin 2))
    (Q : Idx 4 r → RPoly (Fin 4)) (S : Finset M) (z : M → Fin 4 → ℝ)
    (hd₂ : (∑ i, (P i).totalDegree) ≤ 16 * (r-1)) (hd₄ : (∑ i, (Q i).totalDegree) ≤ 64 * (r-1)) :
    (S.image (fun m i => SignType.sign (eval (z m) (joint P Q i)))).card ≤ (320*(r-1)+11)^4 := by
  have h := SignPatterns.card_image_le (joint P Q) (S.image z)
  simp only [Finset.image_image, Function.comp_def, Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_left (by have := joint_degree P Q hd₂ hd₄; omega) 4)
open CircleRadChart
theorem card_realized_codes {X C : Type*} [DecidableEq C] (hit : Finset C) (code : X → C) {N : ℕ}
    (realizes : ∀ c ∈ hit, ∃ x, code x = c) (bound : ∀ V : Finset X, (V.image code).card ≤ N) :
    hit.card ≤ N := by
  let x (c : hit) := (realizes c.val c.property).choose
  have hx (c : hit) : code (x c) = c.val := (realizes c.val c.property).choose_spec
  let V := Finset.univ.image x
  refine (Finset.card_le_card (t := V.image code) ?_).trans (bound V)
  intro c hc
  let u : hit := ⟨c, hc⟩
  exact Finset.mem_image.mpr ⟨x u, Finset.mem_image_of_mem x (Finset.mem_univ u), hx u⟩
def sheet (b₁ b₂ : CP) (k₁ k₂ : Branch) (L₁ L₂ : CP →ₗ[ℝ] ℝ) (s : RP) (x : Input) : Fin 4 → ℝ :=
  fun j => jointCoords b₁ b₂ k₁ k₂ L₁ L₂ x j + ![0,0,s.1,s.2] j
theorem sheet_visits {r : ℕ} (hr : 1 ≤ r) (P : Idx 2 r → RPoly (Fin 2)) (Q : Idx 4 r → RPoly (Fin 4))
    (hd₂ : (∑ i, (P i).totalDegree) ≤ 16 * (r-1)) (hd₄ : (∑ i, (Q i).totalDegree) ≤ 64 * (r-1))
    (b₁ b₂ : CP) (k₁ k₂ : Branch) (L₁ L₂ : CP →ₗ[ℝ] ℝ) (s : RP) (V : Finset Input) :
    (V.image (fun x i => SignType.sign (eval (sheet b₁ b₂ k₁ k₂ L₁ L₂ s x) (joint P Q i)))).card ≤
      (4*70^8*6+7)^2 * (80*r)^2 := by
  obtain ⟨T,Y,hT,hY,he⟩ := joint_tower_add b₁ b₂ k₁ k₂ L₁ L₂ ![0,0,s.1,s.2]
  have hc := joint_count r
  have hd := joint_degree P Q hd₂ hd₄
  have Vbound := SignVisits.visits T hT Y hY (joint P Q) V (80*r)
    (by omega) (by omega) (by omega)
  unfold sheet
  simpa only [he, Fintype.card_fin] using! Vbound
example {r : ℕ} (hr : 1 ≤ r) (P : Idx 2 r → RPoly (Fin 2)) (Q : Idx 4 r → RPoly (Fin 4))
    (hd₂ : (∑ i, (P i).totalDegree) ≤ 16 * (r-1)) (hd₄ : (∑ i, (Q i).totalDegree) ≤ 64 * (r-1))
    (b₁ b₂ : CP) (k₁ k₂ : Branch) (L₁ L₂ : CP →ₗ[ℝ] ℝ) (s : RP)
    (hit : Finset (JointIdx r → SignType))
    (realizes : ∀ c ∈ hit, ∃ x, (fun i => SignType.sign (eval (sheet b₁ b₂ k₁ k₂ L₁ L₂ s x) (joint P Q i))) = c) :
    hit.card ≤ (4*70^8*6+7)^2 * (80*r)^2 :=
  card_realized_codes hit _ realizes (sheet_visits hr P Q hd₂ hd₄ b₁ b₂ k₁ k₂ L₁ L₂ s)
end Erdos104.CoarseSigns
