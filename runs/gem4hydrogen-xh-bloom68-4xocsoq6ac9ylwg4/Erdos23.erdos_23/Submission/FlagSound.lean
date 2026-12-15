import Submission.BlowupPeel

/-!
# Flag-Algebra Soundness and Triangle-Free Canonical Completeness

This file proves:
1. Fractional Max-Cut (`four_mul_minBipDelOn_le_fractional_cut`) and deleted-vertex cut/edge bounds
   (`cut_deleted_vertices_bound`, `edge_deleted_vertices_bound`).
2. Canonical colex `AdjCode` representation of graphs on `Fin m`, extension `extendCode`,
   triangle-free extension check `noTriExtend`, and the inductive `TF_k` completeness step
   (`tf_completeness_step`).
3. Embedding averaging (`avg_emb_compose`) and the universal flag-algebra soundness theorems
   covering all certificate item types (`sound_lin_edge_lo`, `sound_lin_edge_hi`,
   `sound_sq_edge_lo`, `sound_sq_edge_hi`, `sound_sos`, `sound_lin_cut`, `sound_sq_cut`).
-/

namespace Erdos23

open SimpleGraph Finset Fintype

section FractionalCut

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma two_mul_bipDelOn (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) (c : W → Bool) :
    2 * bipDelOn H S c =
      ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0 := by
  classical
  let F : Finset (Sym2 W) :=
    H.edgeFinset.filter (fun e => edgePredOn S e = true ∧
      Sym2.lift ⟨fun u v => decide (c u = c v), fun _ _ => by simp [eq_comm]⟩ e = true)
  have hF_eq : bipDelOn H S c = F.card := rfl
  let P : Finset (W × W) := (S ×ˢ S).filter (fun p => H.Adj p.1 p.2 ∧ c p.1 = c p.2)
  have hP_card : P.card = ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
  have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ F := by
    intro p hp
    rcases p with ⟨u, v⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hu, hv⟩, hadj, hc⟩
    dsimp only [F]
    rw [Finset.mem_filter, H.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hadj, by simp [edgePredOn, hu, hv, hc]⟩
  have hfib : ∀ e ∈ F, (P.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      dsimp only [F] at he
      rw [Finset.mem_filter, H.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨huv, hcond⟩
      simp only [edgePredOn, Sym2.lift_mk, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hu, hv⟩, hc⟩
      have hne : u ≠ v := H.ne_of_adj huv
      have hsub : P.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hsym⟩
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hv⟩, huv, hc⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hv, hu⟩, huv.symm, hc.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hsub, Finset.card_pair (by intro h; exact hne (Prod.mk.inj h).1)]
  have hsum : P.card = ∑ e ∈ F, (P.filter (fun p => s(p.1, p.2) = e)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun p : W × W => s(p.1, p.2))
      (s := P) (t := F) (fun p hp => hmap p hp)
  have hsum2 : P.card = 2 * F.card := by
    calc
      P.card = ∑ _e ∈ F, 2 := by rw [hsum]; exact Finset.sum_congr rfl hfib
      _ = 2 * F.card := by simp [mul_comm]
  omega

theorem four_mul_minBipDelOn_le_fractional_cut (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : Finset W) (q : W → ℚ) (hq : ∀ w ∈ S, -1 ≤ q w ∧ q w ≤ 1) :
    4 * (minBipDelOn H S : ℚ) ≤
      ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 + q u * q v) else 0 := by
  classical
  have aux : ∀ k : ℕ, ∀ q : W → ℚ,
      (S.filter (fun w => q w ≠ 1 ∧ q w ≠ -1)).card = k →
      (∀ w ∈ S, -1 ≤ q w ∧ q w ≤ 1) →
      4 * (minBipDelOn H S : ℚ) ≤
        ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 + q u * q v) else 0 := by
    intro k
    induction k with
    | zero =>
      intro q hk hq_bd
      have hpm : ∀ w ∈ S, q w = 1 ∨ q w = -1 := by
        intro w hw
        by_contra hnot
        have hmem : w ∈ S.filter (fun w => q w ≠ 1 ∧ q w ≠ -1) := by
          simp only [Finset.mem_filter]
          exact ⟨hw, fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
        have hpos : 0 < (S.filter (fun w => q w ≠ 1 ∧ q w ≠ -1)).card :=
          Finset.card_pos.mpr ⟨w, hmem⟩
        omega
      let c : W → Bool := fun w => decide (q w = 1)
      have hsum_eq :
          (∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 + q u * q v) else 0) =
            2 * ((∑ u ∈ S, ∑ v ∈ S, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) : ℚ) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rcases hpm u hu with hqu | hqu <;> rcases hpm v hv with hqv | hqv
        · by_cases huv : H.Adj u v <;> simp [c, hqu, hqv, huv]; norm_num
        · by_cases huv : H.Adj u v <;> simp [c, hqu, hqv, huv]; norm_num
        · by_cases huv : H.Adj u v <;> simp [c, hqu, hqv, huv]; norm_num
        · by_cases huv : H.Adj u v <;> simp [c, hqu, hqv, huv]; norm_num
      have hmin := minBipDelOn_le H S c
      have htwo := two_mul_bipDelOn H S c
      have hminq : (4 : ℚ) * (minBipDelOn H S : ℚ) ≤
          2 * ((∑ u ∈ S, ∑ v ∈ S, if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) : ℚ) := by
        exact_mod_cast (show 4 * minBipDelOn H S ≤ 2 * (∑ u ∈ S, ∑ v ∈ S,
          if H.Adj u v ∧ c u = c v then (1 : ℕ) else 0) by omega)
      linarith
    | succ k ih =>
      intro q hk hq_bd
      have hne : (S.filter (fun w => q w ≠ 1 ∧ q w ≠ -1)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨w₀, hw₀⟩ := hne
      simp only [Finset.mem_filter] at hw₀
      rcases hw₀ with ⟨hw₀S, hne1, hnem1⟩
      let qp : W → ℚ := Function.update q w₀ 1
      let qm : W → ℚ := Function.update q w₀ (-1)
      have hcard_sub : ∀ r : ℚ, (r = 1 ∨ r = -1) →
          (S.filter (fun w => Function.update q w₀ r w ≠ 1 ∧ Function.update q w₀ r w ≠ -1)).card = k := by
        intro r hr
        have hfeq : S.filter (fun w => Function.update q w₀ r w ≠ 1 ∧ Function.update q w₀ r w ≠ -1) =
            (S.filter (fun w => q w ≠ 1 ∧ q w ≠ -1)).erase w₀ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, Function.update]
          by_cases hw : w = w₀
          · subst hw; rcases hr with rfl | rfl <;> simp
          · simp [hw]
        rw [hfeq, Finset.card_erase_of_mem (by simp [Finset.mem_filter, hw₀S, hne1, hnem1]), hk]
        omega
      have hqp_bd : ∀ w ∈ S, -1 ≤ qp w ∧ qp w ≤ 1 := by
        intro w hw
        by_cases hww : w = w₀
        · subst hww; simp [qp]
        · simp [qp, hww, hq_bd w hw]
      have hqm_bd : ∀ w ∈ S, -1 ≤ qm w ∧ qm w ≤ 1 := by
        intro w hw
        by_cases hww : w = w₀
        · subst hww; simp [qm]
        · simp [qm, hww, hq_bd w hw]
      have hihp := ih qp (hcard_sub 1 (Or.inl rfl)) hqp_bd
      have hihm := ih qm (hcard_sub (-1) (Or.inr rfl)) hqm_bd
      -- Express sum for arbitrary t at w₀ as affine function of t
      let Fsum : ℚ → ℚ := fun t =>
        ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 + Function.update q w₀ t u * Function.update q w₀ t v) else 0
      have hF_affine : ∀ t : ℚ,
          Fsum t =
            ((1 - t) / 2) * Fsum (-1) + ((1 + t) / 2) * Fsum 1 := by
        intro t
        dsimp only [Fsum]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : H.Adj u v
        · simp only [huv, ↓reduceIte]
          by_cases hu0 : u = w₀ <;> by_cases hv0 : v = w₀
          · subst hu0; subst hv0; exact absurd huv (H.loopless.irrefl _)
          · subst hu0; simp [Function.update, hv0]; ring
          · subst hv0; simp [Function.update, hu0]; ring
          · simp [Function.update, hu0, hv0]; ring
        · simp [huv]
      have hF_q : Fsum (q w₀) =
          ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 + q u * q v) else 0 := by
        dsimp only [Fsum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : H.Adj u v
        · simp only [huv, ↓reduceIte]
          by_cases hu0 : u = w₀ <;> by_cases hv0 : v = w₀ <;> simp [Function.update, hu0, hv0]
        · simp [huv]
      have hbdw := hq_bd w₀ hw₀S
      have hα : 0 ≤ (1 - q w₀) / 2 := by linarith
      have hβ : 0 ≤ (1 + q w₀) / 2 := by linarith
      have hp1 : 4 * (minBipDelOn H S : ℚ) ≤ Fsum 1 := by simpa [Fsum, qp] using hihp
      have hm1 : 4 * (minBipDelOn H S : ℚ) ≤ Fsum (-1) := by simpa [Fsum, qm] using hihm
      calc
        4 * (minBipDelOn H S : ℚ)
            = ((1 - q w₀) / 2) * (4 * (minBipDelOn H S : ℚ)) +
                ((1 + q w₀) / 2) * (4 * (minBipDelOn H S : ℚ)) := by ring
        _ ≤ ((1 - q w₀) / 2) * Fsum (-1) + ((1 + q w₀) / 2) * Fsum 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hm1 hα) (mul_le_mul_of_nonneg_left hp1 hβ)
        _ = Fsum (q w₀) := (hF_affine (q w₀)).symm
        _ = ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 + q u * q v) else 0 := hF_q
  exact aux (S.filter (fun w => q w ≠ 1 ∧ q w ≠ -1)).card q rfl hq

lemma cut_deleted_vertices_bound (H : SimpleGraph W) [DecidableRel H.Adj]
    (S R : Finset W) (hR : R ⊆ S) (q : W → ℚ) (hq : ∀ w ∈ S \ R, -1 ≤ q w ∧ q w ≤ 1) :
    4 * (minBipDelOn H S : ℚ) ≤
      (∑ u ∈ S \ R, ∑ v ∈ S \ R, if H.Adj u v then (1 + q u * q v) else 0) +
        2 * (R.card : ℚ) * (S.card : ℚ) := by
  classical
  let q₀ : W → ℚ := fun w => if w ∈ R then 0 else q w
  have hq₀ : ∀ w ∈ S, -1 ≤ q₀ w ∧ q₀ w ≤ 1 := by
    intro w hw
    by_cases hwR : w ∈ R
    · simp [q₀, hwR]
    · have h := hq w (Finset.mem_sdiff.mpr ⟨hw, hwR⟩)
      simpa [q₀, hwR] using h
  have hcut := four_mul_minBipDelOn_le_fractional_cut H S q₀ hq₀
  let f : W → W → ℚ := fun u v => if H.Adj u v then (1 + q₀ u * q₀ v) else 0
  have hsplit_u : ∀ u ∈ S, (∑ v ∈ S, f u v) = (∑ v ∈ S \ R, f u v) + ∑ v ∈ R, f u v := by
    intro u _
    have hdisj : Disjoint (S \ R) R := disjoint_sdiff_self_left
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_of_subset hR]
  have hsplit : (∑ u ∈ S, ∑ v ∈ S, f u v) =
      (∑ u ∈ S \ R, ∑ v ∈ S \ R, f u v) + (∑ u ∈ S \ R, ∑ v ∈ R, f u v) +
        (∑ u ∈ R, ∑ v ∈ S, f u v) := by
    have h1 : (∑ u ∈ S, ∑ v ∈ S, f u v) =
        (∑ u ∈ S \ R, ∑ v ∈ S, f u v) + ∑ u ∈ R, ∑ v ∈ S, f u v := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hR]
    rw [h1]
    have h2 : (∑ u ∈ S \ R, ∑ v ∈ S, f u v) =
        (∑ u ∈ S \ R, ∑ v ∈ S \ R, f u v) + ∑ u ∈ S \ R, ∑ v ∈ R, f u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => hsplit_u u (Finset.mem_sdiff.mp hu).1
    rw [h2]
  have hf_le1 : ∀ u v : W, (u ∈ R ∨ v ∈ R) → f u v ≤ 1 := by
    intro u v huv
    dsimp only [f]
    by_cases hadj : H.Adj u v
    · simp only [hadj, ↓reduceIte]
      rcases huv with hu | hv
      · simp [q₀, hu]
      · simp [q₀, hv]
    · simp [hadj]
  have hb1 : (∑ u ∈ S \ R, ∑ v ∈ R, f u v) ≤ (R.card : ℚ) * (S.card : ℚ) := by
    calc
      ∑ u ∈ S \ R, ∑ v ∈ R, f u v ≤ ∑ _u ∈ S \ R, ∑ _v ∈ R, (1 : ℚ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => hf_le1 u v (Or.inr hv)
      _ = ((S \ R).card : ℚ) * (R.card : ℚ) := by simp [mul_comm]
      _ ≤ (S.card : ℚ) * (R.card : ℚ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
          (Nat.cast_nonneg _)
      _ = (R.card : ℚ) * (S.card : ℚ) := mul_comm _ _
  have hb2 : (∑ u ∈ R, ∑ v ∈ S, f u v) ≤ (R.card : ℚ) * (S.card : ℚ) := by
    calc
      ∑ u ∈ R, ∑ v ∈ S, f u v ≤ ∑ _u ∈ R, ∑ _v ∈ S, (1 : ℚ) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v _ => hf_le1 u v (Or.inl hu)
      _ = (R.card : ℚ) * (S.card : ℚ) := by simp
  have hmain : (∑ u ∈ S \ R, ∑ v ∈ S \ R, f u v) =
      ∑ u ∈ S \ R, ∑ v ∈ S \ R, if H.Adj u v then (1 + q u * q v) else 0 := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hv).2
    simp [f, q₀, huR, hvR]
  linarith

lemma two_mul_edgesOn (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    2 * (edgesOn H S).card = ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℕ) else 0 := by
  classical
  let F : Finset (Sym2 W) := edgesOn H S
  let P : Finset (W × W) := (S ×ˢ S).filter (fun p => H.Adj p.1 p.2)
  have hP_card : P.card = ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℕ) else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
  have hmap : ∀ p ∈ P, s(p.1, p.2) ∈ F := by
    intro p hp
    rcases p with ⟨u, v⟩
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    dsimp only [F, edgesOn]
    rw [Finset.mem_filter, H.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hp.2, by simp [edgePredOn, hp.1]⟩
  have hfib : ∀ e ∈ F, (P.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      dsimp only [F, edgesOn] at he
      rw [Finset.mem_filter, H.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨huv, hcond⟩
      simp only [edgePredOn, Sym2.lift_mk, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hu, hv⟩
      have hne : u ≠ v := H.ne_of_adj huv
      have hsub : P.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hsym⟩
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hv⟩, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hv, hu⟩, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hsub, Finset.card_pair (by intro h; exact hne (Prod.mk.inj h).1)]
  have hsum : P.card = ∑ e ∈ F, (P.filter (fun p => s(p.1, p.2) = e)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := fun p : W × W => s(p.1, p.2))
      (s := P) (t := F) (fun p hp => hmap p hp)
  have hsum2 : P.card = 2 * F.card := by
    calc
      P.card = ∑ _e ∈ F, 2 := by rw [hsum]; exact Finset.sum_congr rfl hfib
      _ = 2 * F.card := by simp [mul_comm]
  change 2 * F.card = _
  omega

lemma edge_deleted_vertices_lo (H : SimpleGraph W) [DecidableRel H.Adj]
    (S R : Finset W) (hR : R ⊆ S) :
    (2 * (edgesOn H S).card : ℚ) ≤
      (∑ u ∈ S \ R, ∑ v ∈ S \ R, if H.Adj u v then (1 : ℚ) else 0) +
        2 * (R.card : ℚ) * (S.card : ℚ) := by
  classical
  have hfull : (2 * (edgesOn H S).card : ℚ) =
      ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℚ) else 0 := by
    exact_mod_cast two_mul_edgesOn H S
  let f : W → W → ℚ := fun u v => if H.Adj u v then (1 : ℚ) else 0
  have hsplit : (∑ u ∈ S, ∑ v ∈ S, f u v) =
      (∑ u ∈ S \ R, ∑ v ∈ S \ R, f u v) + (∑ u ∈ S \ R, ∑ v ∈ R, f u v) +
        (∑ u ∈ R, ∑ v ∈ S, f u v) := by
    have h1 : (∑ u ∈ S, ∑ v ∈ S, f u v) =
        (∑ u ∈ S \ R, ∑ v ∈ S, f u v) + ∑ u ∈ R, ∑ v ∈ S, f u v := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hR]
    rw [h1]
    have h2 : (∑ u ∈ S \ R, ∑ v ∈ S, f u v) =
        (∑ u ∈ S \ R, ∑ v ∈ S \ R, f u v) + ∑ u ∈ S \ R, ∑ v ∈ R, f u v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hR]
    rw [h2]
  have hf_le1 : ∀ u v : W, f u v ≤ 1 := fun u v => by dsimp only [f]; split_ifs <;> norm_num
  have hb1 : (∑ u ∈ S \ R, ∑ v ∈ R, f u v) ≤ (R.card : ℚ) * (S.card : ℚ) := by
    calc
      ∑ u ∈ S \ R, ∑ v ∈ R, f u v ≤ ∑ _u ∈ S \ R, ∑ _v ∈ R, (1 : ℚ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hf_le1 u v
      _ = ((S \ R).card : ℚ) * (R.card : ℚ) := by simp [mul_comm]
      _ ≤ (S.card : ℚ) * (R.card : ℚ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (Nat.cast_nonneg _)
      _ = (R.card : ℚ) * (S.card : ℚ) := mul_comm _ _
  have hb2 : (∑ u ∈ R, ∑ v ∈ S, f u v) ≤ (R.card : ℚ) * (S.card : ℚ) := by
    calc
      ∑ u ∈ R, ∑ v ∈ S, f u v ≤ ∑ _u ∈ R, ∑ _v ∈ S, (1 : ℚ) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hf_le1 u v
      _ = (R.card : ℚ) * (S.card : ℚ) := by simp
  linarith

lemma edge_deleted_vertices_hi (H : SimpleGraph W) [DecidableRel H.Adj]
    (S R : Finset W) (_hR : R ⊆ S) :
    (∑ u ∈ S \ R, ∑ v ∈ S \ R, if H.Adj u v then (1 : ℚ) else 0) ≤
      (2 * (edgesOn H S).card : ℚ) := by
  classical
  have hfull : (2 * (edgesOn H S).card : ℚ) =
      ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℚ) else 0 := by
    exact_mod_cast two_mul_edgesOn H S
  rw [hfull]
  have hsub : (∑ u ∈ S \ R, ∑ v ∈ S \ R, if H.Adj u v then (1 : ℚ) else 0) ≤
      ∑ u ∈ S \ R, ∑ v ∈ S, if H.Adj u v then (1 : ℚ) else 0 := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset (fun _ _ _ => by split_ifs <;> norm_num)
  have hsub2 : (∑ u ∈ S \ R, ∑ v ∈ S, if H.Adj u v then (1 : ℚ) else 0) ≤
      ∑ u ∈ S, ∑ v ∈ S, if H.Adj u v then (1 : ℚ) else 0 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun u _ _ => Finset.sum_nonneg (fun v _ => by split_ifs <;> norm_num))
  exact hsub.trans hsub2

end FractionalCut

section AdjCode

def pairBit (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

def codeAdj (code i j : ℕ) : Bool :=
  if i = j then false
  else if i < j then (code / 2 ^ (pairBit i j)) % 2 == 1
  else (code / 2 ^ (pairBit j i)) % 2 == 1

lemma codeAdj_symm (code i j : ℕ) : codeAdj code i j = codeAdj code j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hlt : i < j
    · have hgt : ¬ j < i := by omega
      have hji : j ≠ i := Ne.symm hij
      simp [codeAdj, hij, hji, hlt, hgt]
    · have hlt2 : j < i := by omega
      have hji : j ≠ i := Ne.symm hij
      simp [codeAdj, hij, hji, hlt, hlt2]

lemma codeAdj_irrefl (code i : ℕ) : codeAdj code i i = false := by
  simp [codeAdj]

def codeGraph (m code : ℕ) : SimpleGraph (Fin m) where
  Adj i j := codeAdj code i.val j.val = true
  symm := ⟨fun _ _ h => by rwa [codeAdj_symm]⟩
  loopless := ⟨fun i h => by simp [codeAdj_irrefl] at h⟩

instance (m code : ℕ) : DecidableRel (codeGraph m code).Adj :=
  fun i j => show Decidable (codeAdj code i.val j.val = true) from inferInstance

def graphToCode (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] : ℕ :=
  ∑ j : Fin m, ∑ i : Fin m, if i.val < j.val ∧ G.Adj i j then 2 ^ (pairBit i.val j.val) else 0

def extendCode (m code mask : ℕ) : ℕ :=
  code + mask * 2 ^ (m * (m - 1) / 2)

def noTriExtend (m code mask : ℕ) : Bool :=
  (List.range m).all fun j =>
    (List.range j).all fun i =>
      !(((mask / 2 ^ i) % 2 == 1) && ((mask / 2 ^ j) % 2 == 1) && codeAdj code i j)

def listPermValid (m : ℕ) (p : List ℕ) : Bool :=
  p.length == m && (List.range m).all fun i => p.contains i

def isIsoCode (m c1 c2 : ℕ) (p : List ℕ) : Bool :=
  listPermValid m p &&
    (List.range m).all fun j =>
      (List.range j).all fun i =>
        codeAdj c1 i j == codeAdj c2 (p.getD i 0) (p.getD j 0)

section BitSum

private lemma sum_two_pow_lt (S : Finset ℕ) (k : ℕ) (hS : ∀ x ∈ S, x < k) :
    ∑ x ∈ S, 2 ^ x < 2 ^ k := by
  have hsub : S ⊆ Finset.range k := fun x hx => Finset.mem_range.mpr (hS x hx)
  have hgeom : ∀ n : ℕ, ∑ x ∈ Finset.range n, 2 ^ x = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos := Nat.two_pow_pos n
      rw [pow_succ]
      omega
  calc
    ∑ x ∈ S, 2 ^ x ≤ ∑ x ∈ Finset.range k, 2 ^ x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = 2 ^ k - 1 := hgeom k
    _ < 2 ^ k := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.one_pos

lemma bit_sum_div_mod {α : Type*} (S : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f S) (p : α → Bool) (a : α) (ha : a ∈ S) :
    ((∑ x ∈ S, if p x = true then 2 ^ (f x) else 0) / 2 ^ (f a)) % 2 =
      if p a = true then 1 else 0 := by
  classical
  let k := f a
  let val : α → ℕ := fun x => if p x = true then 2 ^ (f x) else 0
  let S_lt := S.filter (fun x => f x < k)
  let S_ge := S.filter (fun x => k < f x)
  have hpart : S = insert a (S_lt ∪ S_ge) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, S_lt, S_ge]
    constructor
    · intro hx
      rcases Nat.lt_trichotomy (f x) k with hlt | heq | hgt
      · right; left; exact ⟨hx, hlt⟩
      · left; exact hf hx ha heq
      · right; right; exact ⟨hx, hgt⟩
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
  have ha_not : a ∉ S_lt ∪ S_ge := by
    simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_ge, k]
    omega
  have hdisj : Disjoint S_lt S_ge := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, S_lt, S_ge] at h1 h2
    omega
  have hsum_split : ∑ x ∈ S, val x = val a + ∑ x ∈ S_lt, val x + ∑ x ∈ S_ge, val x := by
    conv_lhs => rw [hpart, Finset.sum_insert ha_not, Finset.sum_union hdisj]
    ring
  have hlt_bd : ∑ x ∈ S_lt, val x < 2 ^ k := by
    calc
      ∑ x ∈ S_lt, val x ≤ ∑ x ∈ S_lt, 2 ^ (f x) := by
        refine Finset.sum_le_sum fun x _ => by dsimp [val]; split_ifs <;> simp
      _ = ∑ y ∈ S_lt.image f, 2 ^ y := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
      _ < 2 ^ k := by
        refine sum_two_pow_lt _ k fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.mp hx).2
  have hge_div : ∃ C, ∑ x ∈ S_ge, val x = 2 * C * 2 ^ k := by
    let c : α → ℕ := fun x => if p x = true then 2 ^ (f x - k - 1) else 0
    have hc : ∀ x ∈ S_ge, val x = 2 * c x * 2 ^ k := by
      intro x hx
      have hgt : k < f x := (Finset.mem_filter.mp hx).2
      have hpow : f x = (f x - k - 1) + 1 + k := by omega
      dsimp only [val, c]
      split_ifs
      · conv_lhs => rw [hpow, pow_add, pow_add, pow_one]
        ring
      · ring
    refine ⟨∑ x ∈ S_ge, c x, ?_⟩
    calc
      ∑ x ∈ S_ge, val x = ∑ x ∈ S_ge, (2 * c x * 2 ^ k) :=
        Finset.sum_congr rfl fun x hx => hc x hx
      _ = (∑ x ∈ S_ge, (2 * c x)) * 2 ^ k := (Finset.sum_mul S_ge (fun x => 2 * c x) (2 ^ k)).symm
      _ = 2 * (∑ x ∈ S_ge, c x) * 2 ^ k := by rw [← Finset.mul_sum]
  rcases hge_div with ⟨C, hC⟩
  rw [hsum_split, hC]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  let b := if p a = true then 1 else 0
  have hvala : val a = b * 2 ^ k := by
    dsimp [val, b, k]; split_ifs <;> simp
  rw [hvala]
  have hnum : b * 2 ^ k + ∑ x ∈ S_lt, val x + 2 * C * 2 ^ k =
      ∑ x ∈ S_lt, val x + (b + 2 * C) * 2 ^ k := by ring
  rw [hnum, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt_bd, zero_add]
  by_cases hpa : p a = true <;> simp [b, hpa]

end BitSum

lemma pairBit_lt_of_lt {i j : ℕ} (hij : i < j) : pairBit i j < j * (j + 1) / 2 := by
  have heven : 2 ∣ j * (j - 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨m, by ring⟩ _
    · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  have heven2 : 2 ∣ j * (j + 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨m, by ring⟩ _
    · exact dvd_mul_of_dvd_right ⟨m + 1, by omega⟩ _
  have hm1 : 2 * (j * (j - 1) / 2) = j * (j - 1) := Nat.mul_div_cancel' heven
  have hm2 : 2 * (j * (j + 1) / 2) = j * (j + 1) := Nat.mul_div_cancel' heven2
  have h1 : j * (j - 1) + 2 * j = j * (j + 1) := by
    cases j with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  dsimp only [pairBit]
  omega

lemma pairBit_ge {i j : ℕ} : j * (j - 1) / 2 ≤ pairBit i j := by
  dsimp only [pairBit]; omega

lemma pairBit_injOn {m : ℕ} :
    Set.InjOn (fun p : Fin m × Fin m => pairBit p.1.val p.2.val)
      {p : Fin m × Fin m | p.1.val < p.2.val} := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  simp only [Set.mem_ofPred_eq] at h₁ h₂
  dsimp only at heq
  have hj : j₁.val = j₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := pairBit_lt_of_lt h₁
      have h2 : j₁.val * (j₁.val + 1) / 2 ≤ j₂.val * (j₂.val - 1) / 2 := by
        have hle : j₁.val + 1 ≤ j₂.val := hlt
        have hmul : j₁.val * (j₁.val + 1) ≤ j₂.val * (j₂.val - 1) := by
          have : j₂.val - 1 ≥ j₁.val := by omega
          nlinarith
        exact Nat.div_le_div_right hmul
      have h3 := @pairBit_ge i₂.val j₂.val
      omega
    · have h1 := pairBit_lt_of_lt h₂
      have h2 : j₂.val * (j₂.val + 1) / 2 ≤ j₁.val * (j₁.val - 1) / 2 := by
        have hle : j₂.val + 1 ≤ j₁.val := hlt
        have hmul : j₂.val * (j₂.val + 1) ≤ j₁.val * (j₁.val - 1) := by
          have : j₁.val - 1 ≥ j₂.val := by omega
          nlinarith
        exact Nat.div_le_div_right hmul
      have h3 := @pairBit_ge i₁.val j₁.val
      omega
  have hj_eq : j₁ = j₂ := Fin.ext hj
  subst hj_eq
  have hi : i₁.val = i₂.val := by
    dsimp only [pairBit] at heq
    omega
  exact Prod.ext (Fin.ext hi) rfl

lemma codeGraph_graphToCode (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    codeGraph m (graphToCode m G) = G := by
  ext u v
  change codeAdj (graphToCode m G) u.val v.val = true ↔ G.Adj u v
  by_cases huv : u = v
  · subst huv; simp [codeAdj_irrefl]
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  let S : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1.val < p.2.val)
  have hcode_eq : graphToCode m G =
      ∑ p ∈ S, if decide (G.Adj p.1 p.2) = true then 2 ^ (pairBit p.1.val p.2.val) else 0 := by
    unfold graphToCode
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    by_cases h : a.val < b.val <;> simp [h]
  have hinj : Set.InjOn (fun p : Fin m × Fin m => pairBit p.1.val p.2.val) S := by
    intro p hp q hq heq
    exact pairBit_injOn (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : (u, v) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hbit := bit_sum_div_mod S (fun p => pairBit p.1.val p.2.val) hinj
      (fun p => decide (G.Adj p.1 p.2)) (u, v) hmem
    rw [← hcode_eq] at hbit
    simp only [codeAdj, hne, ↓reduceIte, hlt, decide_eq_true_eq] at hbit ⊢
    by_cases hadj : G.Adj u v <;> simp [hadj] at hbit ⊢ <;> omega
  · have hmem : (v, u) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hbit := bit_sum_div_mod S (fun p => pairBit p.1.val p.2.val) hinj
      (fun p => decide (G.Adj p.1 p.2)) (v, u) hmem
    rw [← hcode_eq] at hbit
    have hnot : ¬ u.val < v.val := by omega
    simp only [codeAdj, hne, ↓reduceIte, hnot, decide_eq_true_eq] at hbit ⊢
    rw [G.adj_comm]
    by_cases hadj : G.Adj v u <;> simp [hadj] at hbit ⊢ <;> omega

lemma graphToCode_lt (m : ℕ) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    graphToCode m G < 2 ^ (m * (m - 1) / 2) := by
  let S : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1.val < p.2.val)
  have hcode_eq : graphToCode m G =
      ∑ p ∈ S, if G.Adj p.1 p.2 then 2 ^ (pairBit p.1.val p.2.val) else 0 := by
    unfold graphToCode
    rw [Finset.sum_comm, ← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => by by_cases h : a.val < b.val <;> simp [h]
  rw [hcode_eq]
  calc
    ∑ p ∈ S, (if G.Adj p.1 p.2 then 2 ^ (pairBit p.1.val p.2.val) else 0)
        ≤ ∑ p ∈ S, 2 ^ (pairBit p.1.val p.2.val) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = ∑ b ∈ S.image (fun p => pairBit p.1.val p.2.val), 2 ^ b := by
          rw [Finset.sum_image]
          intro p hp q hq heq
          exact pairBit_injOn (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 heq
    _ < 2 ^ (m * (m - 1) / 2) := by
          refine sum_two_pow_lt _ _ fun b hb => ?_
          rcases Finset.mem_image.mp hb with ⟨⟨i, j⟩, hij, rfl⟩
          dsimp only
          have hlt : i.val < j.val := (Finset.mem_filter.mp hij).2
          have hj : j.val + 1 ≤ m := j.isLt
          have hpb := pairBit_lt_of_lt hlt
          have hdiv : j.val * (j.val + 1) / 2 ≤ m * (m - 1) / 2 := by
            have hmul : j.val * (j.val + 1) ≤ m * (m - 1) := by
              have : j.val ≤ m - 1 := by omega
              nlinarith
            exact Nat.div_le_div_right hmul
          omega

lemma isIsoCode_to_iso (m c1 c2 : ℕ) (p : List ℕ) (h : isIsoCode m c1 c2 p = true) :
    Nonempty (codeGraph m c1 ≃g codeGraph m c2) := by
  unfold isIsoCode listPermValid at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨hlen, hmem⟩, hadj⟩
  have hidx_lt : ∀ j : Fin m, p.idxOf j.val < m := by
    intro j
    have hj_mem : j.val ∈ p := by simpa using hmem j.val j.isLt
    have hlt := List.idxOf_lt_length_iff.mpr hj_mem
    omega
  let g : Fin m → Fin m := fun j => ⟨p.idxOf j.val, hidx_lt j⟩
  have hg_get : ∀ j : Fin m, p[(g j).val]'(by rw [hlen]; exact (g j).isLt) = j.val := by
    intro j
    have hj_mem : j.val ∈ p := by simpa using hmem j.val j.isLt
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hj_mem)
  have hg_inj : Function.Injective g := by
    intro j₁ j₂ heq
    have h1 := hg_get j₁
    have h2 := hg_get j₂
    have hval : (g j₁).val = (g j₂).val := congrArg Fin.val heq
    have hval' : j₁.val = j₂.val := by
      calc j₁.val = p[(g j₁).val]'(by rw [hlen]; exact (g j₁).isLt) := h1.symm
        _ = p[(g j₂).val]'(by rw [hlen]; exact (g j₂).isLt) := by congr 1
        _ = j₂.val := h2
    exact Fin.ext hval'
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp hg_inj
  let e : Fin m ≃ Fin m := (Equiv.ofBijective g hg_bij).symm
  have he_getD : ∀ i : Fin m, p.getD i.val 0 = (e i).val := by
    intro i
    have hgi : g (e i) = i := (Equiv.ofBijective g hg_bij).apply_symm_apply i
    have h1 : p[(g (e i)).val]'(by rw [hlen]; exact (g (e i)).isLt) = (e i).val := hg_get (e i)
    have hgetD : p.getD i.val 0 = p[i.val]'(by rw [hlen]; exact i.isLt) := by
      simp [List.getD, hlen, i.isLt]
    rw [hgetD]
    have hi_eq : i.val = (g (e i)).val := (congrArg Fin.val hgi).symm
    calc p[i.val]'(by rw [hlen]; exact i.isLt)
        = p[(g (e i)).val]'(by rw [hlen]; exact (g (e i)).isLt) := by congr 1
      _ = (e i).val := h1
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  change codeAdj c2 (e a).val (e b).val = true ↔ codeAdj c1 a.val b.val = true
  rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
  · have h_iso := hadj b.val b.isLt a.val hlt
    rw [← he_getD a, ← he_getD b, ← h_iso]
  · have hab : a = b := Fin.ext heq
    subst hab
    simp [codeAdj_irrefl]
  · have h_iso := hadj a.val a.isLt b.val hgt
    rw [codeAdj_symm c2 (e a).val (e b).val, codeAdj_symm c1 a.val b.val]
    rw [← he_getD a, ← he_getD b, ← h_iso]

lemma codeAdj_extendCode_lt {m c mask i j : ℕ} (hi : i < m) (hj : j < m) :
    codeAdj (extendCode m c mask) i j = codeAdj c i j := by
  by_cases hij : i = j
  · subst hij; simp [codeAdj_irrefl]
  have aux_bit : ∀ {a b : ℕ}, a < b → b < m →
      ((extendCode m c mask) / 2 ^ (pairBit a b)) % 2 = (c / 2 ^ (pairBit a b)) % 2 := by
    intro a b hab hbm
    have hpb := pairBit_lt_of_lt hab
    have hK : b * (b + 1) / 2 ≤ m * (m - 1) / 2 := by
      have h1 : b * (b + 1) ≤ m * (m - 1) := by
        have : b ≤ m - 1 := by omega
        nlinarith
      exact Nat.div_le_div_right h1
    have hltK : pairBit a b < m * (m - 1) / 2 := by omega
    have hsplit : m * (m - 1) / 2 = pairBit a b + 1 + (m * (m - 1) / 2 - pairBit a b - 1) := by
      omega
    have hpow : 2 ^ (m * (m - 1) / 2) =
        (2 * 2 ^ (m * (m - 1) / 2 - pairBit a b - 1)) * 2 ^ (pairBit a b) := by
      conv_lhs => rw [hsplit, pow_add, pow_add, pow_one]
      ring
    unfold extendCode
    rw [hpow, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    rw [show mask * (2 * 2 ^ (m * (m - 1) / 2 - pairBit a b - 1)) =
        2 * (mask * 2 ^ (m * (m - 1) / 2 - pairBit a b - 1)) by ring]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have h := aux_bit hlt hj
    simp [codeAdj, hij, hlt, h]
  · have h := aux_bit hlt hi
    have hnot : ¬ i < j := by omega
    simp [codeAdj, hij, hnot, h]

lemma codeAdj_extendCode_last {m c mask i : ℕ} (hc : c < 2 ^ (m * (m - 1) / 2)) (hi : i < m) :
    codeAdj (extendCode m c mask) i m = ((mask / 2 ^ i) % 2 == 1) := by
  have hne : i ≠ m := by omega
  simp only [codeAdj, hne, ↓reduceIte, hi]
  have hpb : pairBit i m = m * (m - 1) / 2 + i := by
    dsimp only [pairBit]
  unfold extendCode
  rw [hpb, pow_add, ← Nat.div_div_eq_div_mul]
  have hdiv : (c + mask * 2 ^ (m * (m - 1) / 2)) / 2 ^ (m * (m - 1) / 2) = mask := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, zero_add]
  rw [hdiv]

lemma codeGraph_extendCode_castSucc (m c mask : ℕ) :
    (codeGraph (m + 1) (extendCode m c mask)).comap Fin.castSucc = codeGraph m c := by
  ext i j
  change codeAdj (extendCode m c mask) i.val j.val = true ↔ codeAdj c i.val j.val = true
  rw [codeAdj_extendCode_lt i.isLt j.isLt]

lemma noTriExtend_to_tf (m c mask : ℕ) (hc : c < 2 ^ (m * (m - 1) / 2))
    (hcf : (codeGraph m c).CliqueFree 3) (hnt : noTriExtend m c mask = true) :
    (codeGraph (m + 1) (extendCode m c mask)).CliqueFree 3 := by
  unfold noTriExtend at hnt
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false] at hnt
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  rcases ht with ⟨a, b, d, hab, had, hbd, rfl⟩
  have hne_ab : a.val ≠ b.val := fun h => (codeGraph (m + 1) _).ne_of_adj hab (Fin.ext h)
  have hne_ad : a.val ≠ d.val := fun h => (codeGraph (m + 1) _).ne_of_adj had (Fin.ext h)
  have hne_bd : b.val ≠ d.val := fun h => (codeGraph (m + 1) _).ne_of_adj hbd (Fin.ext h)
  -- Sort {a, b, d} by value: at most one can equal m; either all < m or largest = m
  have check_pair : ∀ x y z : Fin (m + 1),
      (codeGraph (m + 1) (extendCode m c mask)).Adj x y →
      (codeGraph (m + 1) (extendCode m c mask)).Adj x z →
      (codeGraph (m + 1) (extendCode m c mask)).Adj y z →
      x.val < y.val → y.val < z.val → False := by
    intro x y z hxy hxz hyz hxy_lt hyz_lt
    by_cases hzm : z.val < m
    · have hxm : x.val < m := by omega
      have hym : y.val < m := by omega
      let x' : Fin m := ⟨x.val, hxm⟩
      let y' : Fin m := ⟨y.val, hym⟩
      let z' : Fin m := ⟨z.val, hzm⟩
      have hx'y' : (codeGraph m c).Adj x' y' := by
        change codeAdj c x.val y.val = true
        rw [← codeAdj_extendCode_lt hxm hym]; exact hxy
      have hx'z' : (codeGraph m c).Adj x' z' := by
        change codeAdj c x.val z.val = true
        rw [← codeAdj_extendCode_lt hxm hzm]; exact hxz
      have hy'z' : (codeGraph m c).Adj y' z' := by
        change codeAdj c y.val z.val = true
        rw [← codeAdj_extendCode_lt hym hzm]; exact hyz
      exact hcf {x', y', z'} (SimpleGraph.is3Clique_iff.mpr ⟨x', y', z', hx'y', hx'z', hy'z', rfl⟩)
    · have hz_eq : z = Fin.last m := Fin.ext (by simp; omega)
      subst hz_eq
      have hym : y.val < m := by simp only [Fin.val_last] at hyz_lt; omega
      have hxm : x.val < m := by omega
      have hx_bit : (mask / 2 ^ x.val) % 2 = 1 := by
        have h : codeAdj (extendCode m c mask) x.val m = true := by
          simpa [codeGraph, Fin.val_last] using hxz
        rw [codeAdj_extendCode_last hc hxm, beq_iff_eq] at h; exact h
      have hy_bit : (mask / 2 ^ y.val) % 2 = 1 := by
        have h : codeAdj (extendCode m c mask) y.val m = true := by
          simpa [codeGraph, Fin.val_last] using hyz
        rw [codeAdj_extendCode_last hc hym, beq_iff_eq] at h; exact h
      have hxy_c : codeAdj c x.val y.val = true := by
        change codeAdj (extendCode m c mask) x.val y.val = true at hxy
        rwa [codeAdj_extendCode_lt hxm hym] at hxy
      have hbad := hnt y.val hym x.val (by omega)
      simp only [beq_eq_false_iff_ne, ne_eq] at hbad
      rcases hbad with (h1a | h1b) | h3
      · exact h1a hx_bit
      · exact h1b hy_bit
      · rw [hxy_c] at h3; cases h3
  rcases Nat.lt_or_gt_of_ne hne_ab with hab_lt | hba_lt
  · rcases Nat.lt_or_gt_of_ne hne_bd with hbd_lt | hdb_lt
    · exact check_pair a b d hab had hbd hab_lt hbd_lt
    · rcases Nat.lt_or_gt_of_ne hne_ad with had_lt | hda_lt
      · exact check_pair a d b had hab hbd.symm had_lt hdb_lt
      · exact check_pair d a b had.symm hbd.symm hab hda_lt hab_lt
  · rcases Nat.lt_or_gt_of_ne hne_ad with had_lt | hda_lt
    · exact check_pair b a d hab.symm hbd had hba_lt had_lt
    · rcases Nat.lt_or_gt_of_ne hne_bd with hbd_lt | hdb_lt
      · exact check_pair b d a hbd hab.symm had.symm hbd_lt hda_lt
      · exact check_pair d b a hbd.symm had.symm hab.symm hdb_lt hba_lt

def extendMask (m : ℕ) (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj] : ℕ :=
  ∑ i : Fin m, if G.Adj i.castSucc (Fin.last m) then 2 ^ i.val else 0

lemma extendMask_lt (m : ℕ) (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj] :
    extendMask m G < 2 ^ m := by
  unfold extendMask
  calc ∑ i : Fin m, (if G.Adj i.castSucc (Fin.last m) then 2 ^ i.val else 0)
      ≤ ∑ i : Fin m, 2 ^ i.val := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = ∑ k ∈ (Finset.univ : Finset (Fin m)).image Fin.val, 2 ^ k := by
        rw [Finset.sum_image]
        intro a _ b _ h; exact Fin.ext h
    _ < 2 ^ m := sum_two_pow_lt _ _ fun k hk => by
        rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
        exact i.isLt

lemma codeGraph_extendCode_extendMask (m c : ℕ) (hc : c < 2 ^ (m * (m - 1) / 2))
    (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (hpref : G.comap Fin.castSucc = codeGraph m c) :
    G = codeGraph (m + 1) (extendCode m c (extendMask m G)) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  have aux_last : ∀ i : Fin m,
      G.Adj i.castSucc (Fin.last m) ↔
        (codeGraph (m + 1) (extendCode m c (extendMask m G))).Adj i.castSucc (Fin.last m) := by
    intro i
    change G.Adj i.castSucc (Fin.last m) ↔ codeAdj (extendCode m c (extendMask m G)) i.val m = true
    rw [codeAdj_extendCode_last hc i.isLt, beq_iff_eq]
    have hbit := bit_sum_div_mod (Finset.univ : Finset (Fin m)) Fin.val
      (fun a _ b _ h => Fin.ext h) (fun j => decide (G.Adj j.castSucc (Fin.last m))) i (Finset.mem_univ _)
    have hmask : extendMask m G = ∑ j : Fin m, if decide (G.Adj j.castSucc (Fin.last m)) = true then 2 ^ j.val else 0 := by
      unfold extendMask
      refine Finset.sum_congr rfl fun j _ => by by_cases h : G.Adj j.castSucc (Fin.last m) <;> simp [h]
    rw [← hmask] at hbit
    rw [hbit]
    by_cases h : G.Adj i.castSucc (Fin.last m) <;> simp [h]
  by_cases hum : u.val < m <;> by_cases hvm : v.val < m
  · let u' : Fin m := ⟨u.val, hum⟩
    let v' : Fin m := ⟨v.val, hvm⟩
    have hu_eq : u = u'.castSucc := Fin.ext rfl
    have hv_eq : v = v'.castSucc := Fin.ext rfl
    rw [hu_eq, hv_eq]
    change G.Adj u'.castSucc v'.castSucc ↔ codeAdj (extendCode m c (extendMask m G)) u'.val v'.val = true
    rw [codeAdj_extendCode_lt u'.isLt v'.isLt]
    have hpref_uv := congrArg (fun H : SimpleGraph (Fin m) => H.Adj u' v') hpref
    simpa [SimpleGraph.comap_adj, codeGraph] using hpref_uv
  · have hv_eq : v = Fin.last m := Fin.ext (by simp; omega)
    let u' : Fin m := ⟨u.val, hum⟩
    have hu_eq : u = u'.castSucc := Fin.ext rfl
    rw [hu_eq, hv_eq]
    exact aux_last u'
  · have hu_eq : u = Fin.last m := Fin.ext (by simp; omega)
    let v' : Fin m := ⟨v.val, hvm⟩
    have hv_eq : v = v'.castSucc := Fin.ext rfl
    rw [hu_eq, hv_eq, G.adj_comm, (codeGraph (m + 1) _).adj_comm]
    exact aux_last v'
  · omega

lemma noTriExtend_extendMask (m c : ℕ)
    (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hpref : G.comap Fin.castSucc = codeGraph m c) :
    noTriExtend m c (extendMask m G) = true := by
  unfold noTriExtend
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false]
  intro j hj i hij
  by_contra hbad
  simp only [not_or, Bool.not_eq_false, beq_iff_eq] at hbad
  rcases hbad with ⟨⟨hi_bit, hj_bit⟩, hij_adj⟩
  have hbit_eq : ∀ x : Fin m, (extendMask m G / 2 ^ x.val) % 2 = 1 → G.Adj x.castSucc (Fin.last m) := by
    intro x hx
    have hbit := bit_sum_div_mod (Finset.univ : Finset (Fin m)) Fin.val
      (fun a _ b _ h => Fin.ext h) (fun y => decide (G.Adj y.castSucc (Fin.last m))) x (Finset.mem_univ _)
    have hmask : extendMask m G = ∑ y : Fin m, if decide (G.Adj y.castSucc (Fin.last m)) = true then 2 ^ y.val else 0 := by
      unfold extendMask
      refine Finset.sum_congr rfl fun y _ => by by_cases h : G.Adj y.castSucc (Fin.last m) <;> simp [h]
    rw [← hmask, hx] at hbit
    by_cases h : G.Adj x.castSucc (Fin.last m)
    · exact h
    · simp [h] at hbit
  let i' : Fin m := ⟨i, by omega⟩
  let j' : Fin m := ⟨j, hj⟩
  have him : G.Adj i'.castSucc (Fin.last m) := hbit_eq i' hi_bit
  have hjm : G.Adj j'.castSucc (Fin.last m) := hbit_eq j' hj_bit
  have hij_G : G.Adj i'.castSucc j'.castSucc := by
    have hpref_ij := congrArg (fun H : SimpleGraph (Fin m) => H.Adj i' j') hpref
    simpa [SimpleGraph.comap_adj, codeGraph] using hpref_ij.mpr hij_adj
  exact hcf {i'.castSucc, j'.castSucc, Fin.last m}
    (SimpleGraph.is3Clique_iff.mpr ⟨i'.castSucc, j'.castSucc, Fin.last m, hij_G, him, hjm, rfl⟩)

inductive BTree (α : Type*) where
  | leaf (val : α)
  | node (l r : BTree α)

def BTree.Mem {α : Type*} (x : α) : BTree α → Prop
  | .leaf v => x = v
  | .node l r => BTree.Mem x l ∨ BTree.Mem x r

def BTree.get {α : Type*} (idx : ℕ) : BTree α → α
  | .leaf v => v
  | .node l r => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

lemma BTree.get_mem {α : Type*} (idx : ℕ) (t : BTree α) : BTree.Mem (t.get idx) t := by
  induction t generalizing idx with
  | leaf v => exact rfl
  | node l r ihl ihr =>
    dsimp [BTree.get, BTree.Mem]
    split_ifs
    · exact Or.inl (ihl _)
    · exact Or.inr (ihr _)

def BTree.allCheck {α : Type*} (p : α → Bool) : BTree α → Bool
  | .leaf v => p v
  | .node l r => BTree.allCheck p l && BTree.allCheck p r

lemma BTree.allCheck_sound {α : Type*} {p : α → Bool} {t : BTree α}
    (h : BTree.allCheck p t = true) : ∀ x, BTree.Mem x t → p x = true := by
  induction t with
  | leaf v =>
    intro x hx
    rw [BTree.Mem] at hx
    subst hx; exact h
  | node l r ihl ihr =>
    simp only [BTree.allCheck, Bool.and_eq_true] at h
    intro x hx
    rcases hx with hl | hr
    · exact ihl h.1 x hl
    · exact ihr h.2 x hr

def checkMasksFrom (m c : ℕ) (T_next : BTree ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, 0, _ => true
  | cur, rem + 1, wits =>
    match wits with
    | (mw, tgt, perm) :: rest =>
      if mw == cur then
        isIsoCode (m + 1) (extendCode m c cur) (T_next.get tgt) perm &&
          checkMasksFrom m c T_next (cur + 1) rem rest
      else
        !(noTriExtend m c cur) && checkMasksFrom m c T_next (cur + 1) rem wits
    | [] =>
      !(noTriExtend m c cur) && checkMasksFrom m c T_next (cur + 1) rem []

lemma checkMasksFrom_sound (m c : ℕ) (T_next : BTree ℕ) (cur rem : ℕ)
    (wits : List (ℕ × ℕ × List ℕ)) (h : checkMasksFrom m c T_next cur rem wits = true) :
    ∀ mask, cur ≤ mask → mask < cur + rem → noTriExtend m c mask = true →
      ∃ t, BTree.Mem t T_next ∧ Nonempty (codeGraph (m + 1) (extendCode m c mask) ≃g codeGraph (m + 1) t) := by
  induction rem generalizing cur wits with
  | zero =>
    intro mask h1 h2
    omega
  | succ rem ih =>
    intro mask h1 h2 hnt
    cases wits with
    | nil =>
      simp only [checkMasksFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hcur : mask = cur
      · subst hcur; rw [hnt] at h; cases h.1
      · exact ih (cur + 1) [] h.2 mask (by omega) (by omega) hnt
    | cons hd rest =>
      rcases hd with ⟨mw, tgt, perm⟩
      dsimp only [checkMasksFrom] at h
      split_ifs at h with hmw
      · simp only [Bool.and_eq_true] at h
        by_cases hcur : mask = cur
        · subst hcur
          exact ⟨T_next.get tgt, BTree.get_mem tgt T_next, isIsoCode_to_iso _ _ _ _ h.1⟩
        · exact ih (cur + 1) rest h.2 mask (by omega) (by omega) hnt
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        by_cases hcur : mask = cur
        · subst hcur; rw [hnt] at h; cases h.1
        · exact ih (cur + 1) ((mw, tgt, perm) :: rest) h.2 mask (by omega) (by omega) hnt

def treeZipCheck (m : ℕ) (T_next : BTree ℕ) :
    BTree ℕ → BTree (List (ℕ × ℕ × List ℕ)) → Bool
  | .leaf c, .leaf wits => checkMasksFrom m c T_next 0 (2 ^ m) wits
  | .node l1 r1, .node l2 r2 => treeZipCheck m T_next l1 l2 && treeZipCheck m T_next r1 r2
  | _, _ => false

lemma treeZipCheck_sound (m : ℕ) (T_next T_m : BTree ℕ) (W : BTree (List (ℕ × ℕ × List ℕ)))
    (h : treeZipCheck m T_next T_m W = true) :
    ∀ c, BTree.Mem c T_m → ∀ mask < 2 ^ m, noTriExtend m c mask = true →
      ∃ t, BTree.Mem t T_next ∧ Nonempty (codeGraph (m + 1) (extendCode m c mask) ≃g codeGraph (m + 1) t) := by
  induction T_m generalizing W with
  | leaf c =>
    cases W with
    | leaf wits =>
      intro c' hc' mask hmask hnt
      rw [BTree.Mem] at hc'; subst hc'
      exact checkMasksFrom_sound m c' T_next 0 (2 ^ m) wits h mask (Nat.zero_le _) (by omega) hnt
    | node _ _ => simp [treeZipCheck] at h
  | node l1 r1 ihl ihr =>
    cases W with
    | leaf _ => simp [treeZipCheck] at h
    | node l2 r2 =>
      simp only [treeZipCheck, Bool.and_eq_true] at h
      intro c hc mask hmask hnt
      rcases hc with hl | hr
      · exact ihl l2 h.1 c hl mask hmask hnt
      · exact ihr r2 h.2 c hr mask hmask hnt

lemma tf_base_zero :
    ∀ G : SimpleGraph (Fin 0), G.CliqueFree 3 →
      ∃ c, BTree.Mem c (BTree.leaf 0) ∧ Nonempty (G ≃g codeGraph 0 c) := by
  intro G _
  refine ⟨0, rfl, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  intro a; exact Fin.elim0 a

lemma lift_tf_completeness (m : ℕ) (T_m T_next : BTree ℕ)
    (hprev : ∀ G : SimpleGraph (Fin m), G.CliqueFree 3 →
      ∃ c, BTree.Mem c T_m ∧ Nonempty (G ≃g codeGraph m c))
    (hbnd : ∀ c, BTree.Mem c T_m → c < 2 ^ (m * (m - 1) / 2))
    (hstep : ∀ c, BTree.Mem c T_m → ∀ mask < 2 ^ m, noTriExtend m c mask = true →
      ∃ t, BTree.Mem t T_next ∧ Nonempty (codeGraph (m + 1) (extendCode m c mask) ≃g codeGraph (m + 1) t)) :
    ∀ G : SimpleGraph (Fin (m + 1)), G.CliqueFree 3 →
      ∃ t, BTree.Mem t T_next ∧ Nonempty (G ≃g codeGraph (m + 1) t) := by
  classical
  intro G hcf
  have hcf0 : (G.comap Fin.castSucc).CliqueFree 3 := cliqueFree_comap hcf Fin.castSucc
  obtain ⟨c, hc_mem, ⟨e₀⟩⟩ := hprev (G.comap Fin.castSucc) hcf0
  have hc_lt : c < 2 ^ (m * (m - 1) / 2) := hbnd c hc_mem
  let e₁_fn : Fin (m + 1) → Fin (m + 1) := fun x =>
    if hx : x.val < m then (e₀ ⟨x.val, hx⟩).castSucc else Fin.last m
  let e₁_inv : Fin (m + 1) → Fin (m + 1) := fun y =>
    if hy : y.val < m then (e₀.symm ⟨y.val, hy⟩).castSucc else Fin.last m
  let e₁ : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := e₁_fn
      invFun := e₁_inv
      left_inv := fun x => by
        by_cases hx : x.val < m
        · have he : (e₀ ⟨x.val, hx⟩).castSucc.val < m := (e₀ ⟨x.val, hx⟩).isLt
          simp only [e₁_fn, e₁_inv, hx, ↓reduceDIte, he]
          ext; simp
        · have hnot : ¬ (Fin.last m).val < m := by simp
          simp only [e₁_fn, e₁_inv, hx, ↓reduceDIte, hnot]
          ext; simp only [Fin.val_last]; omega
      right_inv := fun y => by
        by_cases hy : y.val < m
        · have he : (e₀.symm ⟨y.val, hy⟩).castSucc.val < m := (e₀.symm ⟨y.val, hy⟩).isLt
          simp only [e₁_fn, e₁_inv, hy, ↓reduceDIte, he]
          ext; simp
        · have hnot : ¬ (Fin.last m).val < m := by simp
          simp only [e₁_fn, e₁_inv, hy, ↓reduceDIte, hnot]
          ext; simp only [Fin.val_last]; omega }
  let G' : SimpleGraph (Fin (m + 1)) := G.comap e₁.symm
  have hIso1 : G ≃g G' :=
    ⟨e₁, fun {a b} => by simp [G', SimpleGraph.comap_adj]⟩
  have hcf' : G'.CliqueFree 3 := by
    intro t ht
    rw [SimpleGraph.is3Clique_iff] at ht
    rcases ht with ⟨a, b, d, hab, had, hbd, rfl⟩
    exact hcf {e₁.symm a, e₁.symm b, e₁.symm d}
      (SimpleGraph.is3Clique_iff.mpr ⟨e₁.symm a, e₁.symm b, e₁.symm d, hab, had, hbd, rfl⟩)
  have hpref : G'.comap Fin.castSucc = codeGraph m c := by
    ext i j
    have hi : i.castSucc.val < m := i.isLt
    have hj : j.castSucc.val < m := j.isLt
    change G.Adj (e₁.symm i.castSucc) (e₁.symm j.castSucc) ↔ (codeGraph m c).Adj i j
    have he_i : e₁.symm i.castSucc = (e₀.symm i).castSucc := by
      change e₁_inv i.castSucc = _
      simp [e₁_inv]
    have he_j : e₁.symm j.castSucc = (e₀.symm j).castSucc := by
      change e₁_inv j.castSucc = _
      simp [e₁_inv]
    rw [he_i, he_j]
    have h1 : G.Adj (e₀.symm i).castSucc (e₀.symm j).castSucc ↔
        (G.comap Fin.castSucc).Adj (e₀.symm i) (e₀.symm j) := Iff.rfl
    rw [h1, e₀.symm.map_adj_iff]
  let mask := extendMask m G'
  have hmask_lt : mask < 2 ^ m := extendMask_lt m G'
  have hnt : noTriExtend m c mask = true := noTriExtend_extendMask m c G' hcf' hpref
  have hG'_eq : G' = codeGraph (m + 1) (extendCode m c mask) :=
    codeGraph_extendCode_extendMask m c hc_lt G' hpref
  obtain ⟨t, ht_mem, ⟨e₂⟩⟩ := hstep c hc_mem mask hmask_lt hnt
  rw [← hG'_eq] at e₂
  exact ⟨t, ht_mem, ⟨hIso1.trans e₂⟩⟩

end AdjCode

section FlagSoundness

lemma descFactorial_add (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    rw [show n - (a + b) = n - a - b by omega]
    ring

lemma descFactorial_pos {n d : ℕ} (hd : d ≤ n) : 0 < n.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ]
    exact Nat.mul_pos (by omega) (ih (by omega))

lemma descFactorial_eq_prod_range (n r : ℕ) :
    n.descFactorial r = ∏ j ∈ Finset.range r, (n - j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

noncomputable def embAvg (A B : Type*) [Fintype A] [Fintype B] (f : (A ↪ B) → ℚ) : ℚ :=
  (∑ φ : A ↪ B, f φ) / (Fintype.card (A ↪ B) : ℚ)

lemma card_emb_comp_fiber {d N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (ψ : Fin d ↪ Fin N) (Φ : Fin d ↪ V) :
    (Finset.univ.filter (fun φ : Fin N ↪ V => ψ.trans φ = Φ)).card =
      (Fintype.card V - d).descFactorial (N - d) := by
  classical
  let Rψ : Finset (Fin N) := Finset.univ.image ψ
  let RΦ : Finset V := Finset.univ.image Φ
  have hRψ : Rψ.card = d := by
    rw [Finset.card_image_of_injective _ ψ.injective, Finset.card_fin]
  have hRΦ : RΦ.card = d := by
    rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
  let A := {x : Fin N // x ∉ Rψ}
  let B := {v : V // v ∉ RΦ}
  have hcardA : Fintype.card A = N - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hRψ]
  have hcardB : Fintype.card B = Fintype.card V - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hRΦ]
  let eqv : {φ : Fin N ↪ V // ψ.trans φ = Φ} ≃ (A ↪ B) :=
    { toFun := fun ⟨φ, hφ⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨φ x, by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            have h1 : φ (ψ i) = Φ i := by
              have := congrArg (fun e : Fin d ↪ V => e i) hφ
              exact this
            have hinj : x = ψ i := φ.injective (by rw [← hi, h1])
            exact hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hinj.symm⟩)⟩
          inj' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ heq =>
            Subtype.ext (φ.injective (congrArg Subtype.val heq)) }
      invFun := fun g =>
        ⟨{ toFun := fun x =>
              if hx : x ∈ Rψ then Φ (Classical.choose (Finset.mem_image.mp hx))
              else (g ⟨x, hx⟩).1
           inj' := fun x₁ x₂ heq => by
              by_cases hx1 : x₁ ∈ Rψ <;> by_cases hx2 : x₂ ∈ Rψ
              · simp only [hx1, hx2, ↓reduceDIte] at heq
                have hi1 := (Classical.choose_spec (Finset.mem_image.mp hx1)).2
                have hi2 := (Classical.choose_spec (Finset.mem_image.mp hx2)).2
                have hieq := Φ.injective heq
                rw [← hi1, ← hi2, hieq]
              · simp only [hx1, hx2, ↓reduceDIte] at heq
                have hmem : (g ⟨x₂, hx2⟩).1 ∈ RΦ := by
                  rw [← heq]
                  exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
                exact False.elim ((g ⟨x₂, hx2⟩).2 hmem)
              · simp only [hx1, hx2, ↓reduceDIte] at heq
                have hmem : (g ⟨x₁, hx1⟩).1 ∈ RΦ := by
                  rw [heq]
                  exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
                exact False.elim ((g ⟨x₁, hx1⟩).2 hmem)
              · simp only [hx1, hx2, ↓reduceDIte] at heq
                have hsub : (⟨x₁, hx1⟩ : A) = ⟨x₂, hx2⟩ := g.injective (Subtype.ext heq)
                exact congrArg Subtype.val hsub },
          by
            ext i
            have hi : ψ i ∈ Rψ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            change (if hx : ψ i ∈ Rψ then Φ (Classical.choose (Finset.mem_image.mp hx))
              else (g ⟨ψ i, hx⟩).1) = Φ i
            simp only [hi, ↓reduceDIte]
            have hspec := (Classical.choose_spec (Finset.mem_image.mp hi)).2
            exact congrArg Φ (ψ.injective hspec)⟩
      left_inv := fun ⟨φ, hφ⟩ => by
        ext x
        change (if hx : x ∈ Rψ then Φ (Classical.choose (Finset.mem_image.mp hx)) else φ x) = φ x
        split_ifs with hx
        · have hspec := (Classical.choose_spec (Finset.mem_image.mp hx)).2
          have h1 : φ (ψ (Classical.choose (Finset.mem_image.mp hx))) =
              Φ (Classical.choose (Finset.mem_image.mp hx)) :=
            congrArg (fun e : Fin d ↪ V => e _) hφ
          rw [hspec] at h1
          exact h1.symm
        · rfl
      right_inv := fun g => by
        ext ⟨x, hx⟩
        change (if hx' : x ∈ Rψ then Φ (Classical.choose (Finset.mem_image.mp hx'))
          else (g ⟨x, hx'⟩).1) = (g ⟨x, hx⟩).1
        simp [hx] }
  have h1 : (Finset.univ.filter (fun φ : Fin N ↪ V => ψ.trans φ = Φ)).card =
      Fintype.card {φ : Fin N ↪ V // ψ.trans φ = Φ} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr eqv, Fintype.card_embedding_eq, hcardA, hcardB]

lemma embAvg_compose {d N : ℕ} (hdN : d ≤ N) {V : Type*} [Fintype V] [DecidableEq V]
    (hNV : N ≤ Fintype.card V) (f : (Fin d ↪ V) → ℚ) :
    embAvg (Fin N) V (fun φ => embAvg (Fin d) (Fin N) (fun ψ => f (ψ.trans φ))) =
      embAvg (Fin d) V f := by
  classical
  have hNpos : 0 < (Fintype.card (Fin N ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos hNV
  have hdpos : 0 < (Fintype.card (Fin d ↪ Fin N) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast descFactorial_pos hdN
  have hVpos : 0 < (Fintype.card (Fin d ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos (hdN.trans hNV)
  have hsum_ψ : ∀ ψ : Fin d ↪ Fin N,
      ∑ φ : Fin N ↪ V, f (ψ.trans φ) =
        ((Fintype.card V - d).descFactorial (N - d) : ℚ) * ∑ Φ : Fin d ↪ V, f Φ := by
    intro ψ
    have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin N ↪ V)))
      (g := fun φ => ψ.trans φ) (f := fun φ => f (ψ.trans φ))
    rw [← hfib]
    have hterm : ∀ Φ : Fin d ↪ V,
        ∑ φ ∈ Finset.univ.filter (fun φ : Fin N ↪ V => ψ.trans φ = Φ), f (ψ.trans φ) =
          ((Fintype.card V - d).descFactorial (N - d) : ℚ) * f Φ := by
      intro Φ
      have hcon : ∑ φ ∈ Finset.univ.filter (fun φ : Fin N ↪ V => ψ.trans φ = Φ), f (ψ.trans φ) =
          ∑ _φ ∈ Finset.univ.filter (fun φ : Fin N ↪ V => ψ.trans φ = Φ), f Φ :=
        Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, card_emb_comp_fiber ψ Φ]
    calc ∑ Φ : Fin d ↪ V, ∑ φ ∈ Finset.univ.filter (fun φ : Fin N ↪ V => ψ.trans φ = Φ), f (ψ.trans φ)
        = ∑ Φ : Fin d ↪ V, ((Fintype.card V - d).descFactorial (N - d) : ℚ) * f Φ :=
          Finset.sum_congr rfl fun Φ _ => hterm Φ
      _ = ((Fintype.card V - d).descFactorial (N - d) : ℚ) * ∑ Φ : Fin d ↪ V, f Φ := by
          rw [← Finset.mul_sum]
  have htot : (∑ φ : Fin N ↪ V, ∑ ψ : Fin d ↪ Fin N, f (ψ.trans φ)) =
      (Fintype.card (Fin d ↪ Fin N) : ℚ) * ((Fintype.card V - d).descFactorial (N - d) : ℚ) *
        ∑ Φ : Fin d ↪ V, f Φ := by
    rw [Finset.sum_comm]
    calc ∑ ψ : Fin d ↪ Fin N, ∑ φ : Fin N ↪ V, f (ψ.trans φ)
        = ∑ _ψ : Fin d ↪ Fin N, ((Fintype.card V - d).descFactorial (N - d) : ℚ) *
            ∑ Φ : Fin d ↪ V, f Φ :=
          Finset.sum_congr rfl fun ψ _ => hsum_ψ ψ
      _ = (Fintype.card (Fin d ↪ Fin N) : ℚ) * ((Fintype.card V - d).descFactorial (N - d) : ℚ) *
            ∑ Φ : Fin d ↪ V, f Φ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hdesc_eq : (Fintype.card V).descFactorial N =
      (Fintype.card V).descFactorial d * (Fintype.card V - d).descFactorial (N - d) := by
    have hadd : d + (N - d) = N := by omega
    conv_lhs => rw [← hadd]
    exact descFactorial_add (Fintype.card V) d (N - d)
  unfold embAvg
  have h1 : (∑ φ : Fin N ↪ V, (∑ ψ : Fin d ↪ Fin N, f (ψ.trans φ)) / (Fintype.card (Fin d ↪ Fin N) : ℚ)) /
      (Fintype.card (Fin N ↪ V) : ℚ) =
      (∑ φ : Fin N ↪ V, ∑ ψ : Fin d ↪ Fin N, f (ψ.trans φ)) /
        ((Fintype.card (Fin N ↪ V) : ℚ) * (Fintype.card (Fin d ↪ Fin N) : ℚ)) := by
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin d ↪ Fin N) : ℚ)]
  rw [h1, htot]
  have hcard_mul : (Fintype.card (Fin N ↪ V) : ℚ) =
      (Fintype.card (Fin d ↪ V) : ℚ) * ((Fintype.card V - d).descFactorial (N - d) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact_mod_cast hdesc_eq
  rw [hcard_mul]
  have hsub_pos : ((Fintype.card V - d).descFactorial (N - d) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (descFactorial_pos (by omega))
  field_simp

lemma disj_prod_avg_diff {D P : Type*} [Fintype D] [Fintype P] [DecidableEq P]
    (ι : D ↪ P) (a : P → ℚ) (A : ℚ) (hA : ∀ p, |a p| ≤ A) (hDpos : 0 < Fintype.card D) :
    |((∑ d : D, a (ι d)) / (Fintype.card D : ℚ)) - ((∑ p : P, a p) / (Fintype.card P : ℚ))| ≤
      2 * A * ((Fintype.card P - Fintype.card D : ℕ) : ℚ) / (Fintype.card P : ℚ) := by
  let D₁ := Fintype.card D
  let D₂ := Fintype.card P
  have hle : D₁ ≤ D₂ := Fintype.card_le_of_embedding ι
  have hD₁pos : (0 : ℚ) < D₁ := by exact_mod_cast hDpos
  have hD₂pos : (0 : ℚ) < D₂ := by exact_mod_cast lt_of_lt_of_le hDpos hle
  let img := Finset.univ.image ι
  have himg_card : img.card = D₁ := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ]
  have hS₁ : ∑ d : D, a (ι d) = ∑ p ∈ img, a p := by
    rw [Finset.sum_image]
    intro x _ y _ h; exact ι.injective h
  have hS₂ : ∑ p : P, a p = (∑ p ∈ img, a p) + ∑ p ∈ Finset.univ \ img, a p := by
    have hdisj : Disjoint img (Finset.univ \ img) := disjoint_sdiff_self_right
    have hunion : img ∪ (Finset.univ \ img) = Finset.univ := by
      ext p; simp
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have hdiff_card : (Finset.univ \ img).card = D₂ - D₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg_card]
  have hS₁_bd : |∑ d : D, a (ι d)| ≤ (D₁ : ℚ) * A := by
    calc |∑ d : D, a (ι d)| ≤ ∑ d : D, |a (ι d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d : D, A := Finset.sum_le_sum fun d _ => hA (ι d)
      _ = (D₁ : ℚ) * A := by simp [D₁]
  have hSrem_bd : |∑ p ∈ Finset.univ \ img, a p| ≤ ((D₂ - D₁ : ℕ) : ℚ) * A := by
    calc |∑ p ∈ Finset.univ \ img, a p| ≤ ∑ p ∈ Finset.univ \ img, |a p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ Finset.univ \ img, A := Finset.sum_le_sum fun p _ => hA p
      _ = ((D₂ - D₁ : ℕ) : ℚ) * A := by rw [Finset.sum_const, hdiff_card, nsmul_eq_mul]
  have hnum : (∑ d : D, a (ι d)) / (D₁ : ℚ) - (∑ p : P, a p) / (D₂ : ℚ) =
      (((D₂ - D₁ : ℕ) : ℚ) * (∑ d : D, a (ι d)) - (D₁ : ℚ) * ∑ p ∈ Finset.univ \ img, a p) /
        ((D₁ : ℚ) * (D₂ : ℚ)) := by
    have hD₂_cast : (D₂ : ℚ) = (D₁ : ℚ) + ((D₂ - D₁ : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hle).symm
    rw [hS₂, ← hS₁]
    field_simp
    rw [hD₂_cast]
    ring
  rw [hnum, abs_div, abs_of_pos (mul_pos hD₁pos hD₂pos)]
  have htri : |((D₂ - D₁ : ℕ) : ℚ) * (∑ d : D, a (ι d)) - (D₁ : ℚ) * ∑ p ∈ Finset.univ \ img, a p| ≤
      2 * A * ((D₂ - D₁ : ℕ) : ℚ) * (D₁ : ℚ) := by
    have habs1 : |((D₂ - D₁ : ℕ) : ℚ) * ∑ d : D, a (ι d)| = ((D₂ - D₁ : ℕ) : ℚ) * |∑ d : D, a (ι d)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have habs2 : |(D₁ : ℚ) * ∑ p ∈ Finset.univ \ img, a p| = (D₁ : ℚ) * |∑ p ∈ Finset.univ \ img, a p| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc |((D₂ - D₁ : ℕ) : ℚ) * (∑ d : D, a (ι d)) - (D₁ : ℚ) * ∑ p ∈ Finset.univ \ img, a p|
        ≤ |((D₂ - D₁ : ℕ) : ℚ) * (∑ d : D, a (ι d))| + |(D₁ : ℚ) * ∑ p ∈ Finset.univ \ img, a p| :=
          abs_sub _ _
      _ = ((D₂ - D₁ : ℕ) : ℚ) * |∑ d : D, a (ι d)| + (D₁ : ℚ) * |∑ p ∈ Finset.univ \ img, a p| := by
          rw [habs1, habs2]
      _ ≤ ((D₂ - D₁ : ℕ) : ℚ) * ((D₁ : ℚ) * A) + (D₁ : ℚ) * (((D₂ - D₁ : ℕ) : ℚ) * A) :=
          add_le_add (mul_le_mul_of_nonneg_left hS₁_bd (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hSrem_bd (Nat.cast_nonneg _))
      _ = 2 * A * ((D₂ - D₁ : ℕ) : ℚ) * (D₁ : ℚ) := by ring
  calc |((D₂ - D₁ : ℕ) : ℚ) * (∑ d : D, a (ι d)) - (D₁ : ℚ) * ∑ p ∈ Finset.univ \ img, a p| /
        ((D₁ : ℚ) * (D₂ : ℚ))
      ≤ (2 * A * ((D₂ - D₁ : ℕ) : ℚ) * (D₁ : ℚ)) / ((D₁ : ℚ) * (D₂ : ℚ)) :=
        div_le_div_of_nonneg_right htri (mul_pos hD₁pos hD₂pos).le
    _ = 2 * A * ((D₂ - D₁ : ℕ) : ℚ) / (D₂ : ℚ) := by
        field_simp

lemma one_sub_sum_le_prod {n : ℕ} {f : ℕ → ℚ} (hf : ∀ i < n, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have ihn := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn := hf n (Nat.lt_succ_self n)
    have hSnonneg : 0 ≤ ∑ i ∈ Finset.range n, f i :=
      Finset.sum_nonneg fun i hi => (hf i (Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self n))).1
    have hmul : (1 - ∑ i ∈ Finset.range n, f i) * (1 - f n) ≤
        (∏ i ∈ Finset.range n, (1 - f i)) * (1 - f n) :=
      mul_le_mul_of_nonneg_right ihn (by linarith)
    nlinarith [mul_nonneg hSnonneg hfn.1]

lemma descFactorial_ratio_bound {n r c N : ℕ} (hc : c ≤ 2) (hrN : r ≤ N)
    (hnN : 3 * N + 4 ≤ n) :
    ((n.descFactorial r ^ 2 * n.descFactorial c - n.descFactorial (2 * r + c) : ℕ) : ℚ) /
        ((n.descFactorial r ^ 2 * n.descFactorial c : ℕ) : ℚ) ≤
      10 * (N : ℚ) ^ 2 / (n : ℚ) := by
  have h2rc : 2 * r + c ≤ n := by omega
  have hD₁ : n.descFactorial (2 * r + c) =
      n.descFactorial r * (n - r).descFactorial r * (n - 2 * r).descFactorial c := by
    rw [show 2 * r + c = r + (r + c) by omega, descFactorial_add, descFactorial_add,
      show n - r - r = n - 2 * r by omega]
    ring
  have hle : n.descFactorial (2 * r + c) ≤ n.descFactorial r ^ 2 * n.descFactorial c := by
    rw [hD₁, sq]
    refine Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (by omega)))
      (Nat.descFactorial_le _ (by omega))
  have hD₂pos : 0 < (n.descFactorial r ^ 2 * n.descFactorial c : ℚ) := by
    exact_mod_cast mul_pos (pow_pos (descFactorial_pos (by omega)) 2) (descFactorial_pos (by omega))
  have hcast_sub : ((n.descFactorial r ^ 2 * n.descFactorial c - n.descFactorial (2 * r + c) : ℕ) : ℚ) /
      ((n.descFactorial r ^ 2 * n.descFactorial c : ℕ) : ℚ) =
      1 - (n.descFactorial (2 * r + c) : ℚ) / ((n.descFactorial r ^ 2 * n.descFactorial c : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle, sub_div]
    push_cast
    rw [div_self hD₂pos.ne']
  rw [hcast_sub]
  have hnr_ge : ((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ) ≥
      1 - (r : ℚ) ^ 2 / ((n - r : ℕ) : ℚ) := by
    rw [descFactorial_eq_prod_range, descFactorial_eq_prod_range]
    push_cast
    have hprod_div : (∏ j ∈ Finset.range r, ((n - r - j : ℕ) : ℚ)) /
        (∏ j ∈ Finset.range r, ((n - j : ℕ) : ℚ)) =
        ∏ j ∈ Finset.range r, (1 - (r : ℚ) / ((n - j : ℕ) : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hnj_pos : (0 : ℚ) < ((n - j : ℕ) : ℚ) := by exact_mod_cast show 0 < n - j by omega
      have h1 : ((n - r - j : ℕ) : ℚ) = ((n - j : ℕ) : ℚ) - (r : ℚ) := by
        rw [show n - r - j = (n - j) - r by omega, Nat.cast_sub (by omega)]
      rw [h1]
      field_simp
    rw [hprod_div]
    have h1 := one_sub_sum_le_prod (n := r) (f := fun j => (r : ℚ) / ((n - j : ℕ) : ℚ)) fun j hj => by
      have hnj_ge : r ≤ n - j := by omega
      have hnj_pos : (0 : ℚ) < ((n - j : ℕ) : ℚ) := by exact_mod_cast show 0 < n - j by omega
      exact ⟨div_nonneg (Nat.cast_nonneg _) hnj_pos.le,
        (div_le_one hnj_pos).mpr (by exact_mod_cast hnj_ge)⟩
    have hsum_le : ∑ j ∈ Finset.range r, (r : ℚ) / ((n - j : ℕ) : ℚ) ≤ (r : ℚ) ^ 2 / ((n - r : ℕ) : ℚ) := by
      have hnr_pos : (0 : ℚ) < ((n - r : ℕ) : ℚ) := by exact_mod_cast show 0 < n - r by omega
      calc ∑ j ∈ Finset.range r, (r : ℚ) / ((n - j : ℕ) : ℚ)
          ≤ ∑ _j ∈ Finset.range r, (r : ℚ) / ((n - r : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjr : j < r := Finset.mem_range.mp hj
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnr_pos
              (by exact_mod_cast show n - r ≤ n - j by omega)
        _ = (r : ℚ) ^ 2 / ((n - r : ℕ) : ℚ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  have hnc_ge : ((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ) ≥
      1 - 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by
    have hn1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < n - 1 by omega
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast show 0 < n by omega
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.descFactorial_zero, Nat.cast_one, div_self (one_ne_zero)]
      have : 0 ≤ 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := div_nonneg (by positivity) hn1_pos.le
      linarith
    · simp only [Nat.descFactorial_one]
      have h1 : ((n - 2 * r : ℕ) : ℚ) = (n : ℚ) - 2 * (r : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1]
      have hdiv_ge : ((n : ℚ) - 2 * (r : ℚ)) / (n : ℚ) = 1 - 2 * (r : ℚ) / (n : ℚ) := by
        field_simp
      rw [hdiv_ge]
      have hle_cmp : 2 * (r : ℚ) / (n : ℚ) ≤ 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by
        have : (n - 1 : ℕ) ≤ n := by omega
        calc 2 * (r : ℚ) / (n : ℚ) ≤ 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by positivity) hn1_pos (by exact_mod_cast this)
          _ ≤ 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) :=
              div_le_div_of_nonneg_right (by linarith) hn1_pos.le
      linarith
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast
      have hsub1 : ((n - 2 * r - 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) - 2 * (r : ℚ) := by
        rw [show n - 2 * r - 1 = (n - 1) - 2 * r by omega, Nat.cast_sub (by omega)]
        push_cast; ring
      have hsub0 : ((n - 2 * r : ℕ) : ℚ) = (n : ℚ) - 2 * (r : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub1, hsub0]
      have hprod : (((n - 1 : ℕ) : ℚ) - 2 * (r : ℚ)) * ((n : ℚ) - 2 * (r : ℚ)) / (((n - 1 : ℕ) : ℚ) * (n : ℚ)) =
          (1 - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ)) * (1 - 2 * (r : ℚ) / (n : ℚ)) := by
        field_simp
      rw [hprod]
      have ha0 : 0 ≤ 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := div_nonneg (by positivity) hn1_pos.le
      have hb0 : 0 ≤ 2 * (r : ℚ) / (n : ℚ) := div_nonneg (by positivity) hn_pos.le
      have hbn : 2 * (r : ℚ) / (n : ℚ) ≤ 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hn1_pos (by exact_mod_cast show n - 1 ≤ n by omega)
      calc (1 - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ)) * (1 - 2 * (r : ℚ) / (n : ℚ))
          = 1 - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) - 2 * (r : ℚ) / (n : ℚ) +
              (2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ)) * (2 * (r : ℚ) / (n : ℚ)) := by ring
        _ ≥ 1 - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) + 0 := by
            linarith [hbn, mul_nonneg ha0 hb0]
        _ = 1 - 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by ring
  have hfac_eq : (n.descFactorial (2 * r + c) : ℚ) / ((n.descFactorial r ^ 2 * n.descFactorial c : ℕ) : ℚ) =
      (((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ)) *
        (((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ)) := by
    rw [hD₁]
    push_cast
    have hnr_ne : (n.descFactorial r : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (descFactorial_pos (by omega))
    have hnc_ne : (n.descFactorial c : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (descFactorial_pos (by omega))
    field_simp
  rw [hfac_eq]
  have h1_le : ((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ) ≤ 1 := by
    have hpos : (0 : ℚ) < (n.descFactorial r : ℚ) := by exact_mod_cast descFactorial_pos (by omega)
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.descFactorial_le _ (by omega))
  have h2_le : ((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ) ≤ 1 := by
    have hpos : (0 : ℚ) < (n.descFactorial c : ℚ) := by exact_mod_cast descFactorial_pos (by omega)
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.descFactorial_le _ (by omega))
  have hprod_ge : 1 - (((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ)) *
      (((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ)) ≤
      (1 - ((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ)) +
        (1 - ((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1_le) (sub_nonneg.mpr h2_le)]
  have hhalf_nr : (n : ℚ) ≤ 2 * ((n - r : ℕ) : ℚ) := by
    have : n ≤ 2 * (n - r) := by omega
    exact_mod_cast this
  have hhalf_n1 : (n : ℚ) ≤ 2 * ((n - 1 : ℕ) : ℚ) := by
    have : n ≤ 2 * (n - 1) := by omega
    exact_mod_cast this
  have hnr_pos : (0 : ℚ) < ((n - r : ℕ) : ℚ) := by exact_mod_cast show 0 < n - r by omega
  have hn1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < n - 1 by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast show 0 < n by omega
  have hb1 : (r : ℚ) ^ 2 / ((n - r : ℕ) : ℚ) ≤ 2 * (r : ℚ) ^ 2 / (n : ℚ) := by
    rw [div_le_div_iff₀ hnr_pos hn_pos]
    nlinarith [sq_nonneg (r : ℚ)]
  have hb2 : 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 8 * (r : ℚ) / (n : ℚ) := by
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    nlinarith
  have hrN_q : (r : ℚ) ≤ (N : ℚ) := by exact_mod_cast hrN
  have hr_sq : 2 * (r : ℚ) ^ 2 + 8 * (r : ℚ) ≤ 10 * (N : ℚ) ^ 2 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hrpos
      nlinarith [sq_nonneg (N : ℚ)]
  calc 1 - (((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ)) *
        (((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ))
      ≤ (1 - ((n - r).descFactorial r : ℚ) / (n.descFactorial r : ℚ)) +
          (1 - ((n - 2 * r).descFactorial c : ℚ) / (n.descFactorial c : ℚ)) := hprod_ge
    _ ≤ (r : ℚ) ^ 2 / ((n - r : ℕ) : ℚ) + 4 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by linarith
    _ ≤ 2 * (r : ℚ) ^ 2 / (n : ℚ) + 8 * (r : ℚ) / (n : ℚ) := add_le_add hb1 hb2
    _ = (2 * (r : ℚ) ^ 2 + 8 * (r : ℚ)) / (n : ℚ) := by ring
    _ ≤ (10 * (N : ℚ) ^ 2) / (n : ℚ) := div_le_div_of_nonneg_right hr_sq hn_pos.le

lemma sum_fin2_emb {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℚ)
    (hf : ∀ u, f u u = 0) :
    ∑ e : Fin 2 ↪ V, f (e 0) (e 1) = ∑ u : V, ∑ v : V, f u v := by
  classical
  let S : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)
  let eqv : (Fin 2 ↪ V) ≃ ↥S :=
    { toFun := fun e => ⟨(e 0, e 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective.ne (by decide)⟩⟩
      invFun := fun ⟨⟨u, v⟩, huv⟩ =>
        { toFun := fun i => if i = 0 then u else v
          inj' := fun i j hij => by
            have huv' : u ≠ v := (Finset.mem_filter.mp huv).2
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · exact absurd hij huv'
            · exact absurd hij.symm huv' }
      left_inv := fun e => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨u, v⟩, huv⟩ => by
        ext <;> rfl }
  have h1 : ∑ e : Fin 2 ↪ V, f (e 0) (e 1) = ∑ p : ↥S, f p.1.1 p.1.2 :=
    Fintype.sum_equiv eqv _ _ fun e => rfl
  rw [h1, Finset.sum_coe_sort S (fun p => f p.1 p.2)]
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv; simp [hf]
  · simp [huv]

lemma edgesOn_induce_univ {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    (letI := Classical.decRel (H.induce (S : Set W)).Adj
     (edgesOn (H.induce (S : Set W)) Finset.univ).card) = (edgesOn H S).card := by
  classical
  letI : DecidableRel (H.induce (S : Set W)).Adj := Classical.decRel _
  rw [edgesOn_univ]
  exact (card_edgesOn_eq_induce H S).symm

lemma minBipDelOn_induce_univ {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    (letI := Classical.decRel (H.induce (S : Set W)).Adj
     minBipDelOn (H.induce (S : Set W)) Finset.univ) = minBipDelOn H S := by
  classical
  let G := H.induce (S : Set W)
  letI : DecidableRel G.Adj := Classical.decRel _
  have hbij : ∀ (cW : W → Bool) (cS : ↥S → Bool),
      (∀ x : ↥S, cS x = cW x.1) → bipDelOn G Finset.univ cS = bipDelOn H S cW := by
    intro cW cS hc
    let F_G : Finset (Sym2 ↥S) := G.edgeFinset.filter (fun e => edgePredOn Finset.univ e = true ∧
      Sym2.lift ⟨fun u v => decide (cS u = cS v), fun _ _ => by simp [eq_comm]⟩ e = true)
    let F_H : Finset (Sym2 W) := H.edgeFinset.filter (fun e => edgePredOn S e = true ∧
      Sym2.lift ⟨fun u v => decide (cW u = cW v), fun _ _ => by simp [eq_comm]⟩ e = true)
    change F_G.card = F_H.card
    refine Finset.card_bij
      (fun e _ =>
        let p := Classical.choose (Quot.exists_rep e)
        s(p.1.1, p.2.1))
      ?_ ?_ ?_
    · intro e he
      have hrep := Classical.choose_spec (Quot.exists_rep e)
      let p := Classical.choose (Quot.exists_rep e)
      have he' := Finset.mem_filter.mp he
      rw [← hrep] at he'
      have hadj : G.Adj p.1 p.2 := (G.mem_edgeFinset.mp he'.1)
      have hc_eq : cS p.1 = cS p.2 := by
        have h2 : Sym2.lift ⟨fun u v => decide (cS u = cS v), fun _ _ => by simp [eq_comm]⟩
            s(p.1, p.2) = true := he'.2.2
        simpa [Sym2.lift_mk] using h2
      rw [Finset.mem_filter, H.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine ⟨hadj, ?_, ?_⟩
      · simp [edgePredOn, p.1.2, p.2.2]
      · simp only [Sym2.lift_mk, decide_eq_true_eq]
        rw [← hc p.1, ← hc p.2]
        exact hc_eq
    · intro e₁ _ e₂ _ h
      have hrep1 := Classical.choose_spec (Quot.exists_rep e₁)
      have hrep2 := Classical.choose_spec (Quot.exists_rep e₂)
      rw [Sym2.eq_iff] at h
      have hsub : s((Classical.choose (Quot.exists_rep e₁)).1, (Classical.choose (Quot.exists_rep e₁)).2) =
          s((Classical.choose (Quot.exists_rep e₂)).1, (Classical.choose (Quot.exists_rep e₂)).2) := by
        rw [Sym2.eq_iff]
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        · right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      exact hrep1.symm.trans (hsub.trans hrep2)
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_filter, H.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        rcases he with ⟨huv, hpred, hmono⟩
        simp only [edgePredOn, Sym2.lift_mk, decide_eq_true_eq] at hpred hmono
        rcases hpred with ⟨hu, hv⟩
        let u' : ↥S := ⟨u, hu⟩
        let v' : ↥S := ⟨v, hv⟩
        refine ⟨s(u', v'), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr huv, ?_, ?_⟩, ?_⟩
        · simp [edgePredOn]
        · simp only [Sym2.lift_mk, decide_eq_true_eq]; rw [hc u', hc v']; exact hmono
        · have hrep := Classical.choose_spec (Quot.exists_rep s(u', v'))
          rw [Sym2.eq_iff] at hrep ⊢
          rcases hrep with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
          · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨cW, hcW⟩ := exists_eq_minBipDelOn H S
    rw [← hcW, ← hbij cW (fun x => cW x.1) (fun _ => rfl)]
    exact minBipDelOn_le G Finset.univ _
  · obtain ⟨cS, hcS⟩ := exists_eq_minBipDelOn G Finset.univ
    let cW : W → Bool := fun w => if hw : w ∈ S then cS ⟨w, hw⟩ else true
    rw [← hcS, hbij cW cS (fun x => by simp [cW, x.2])]
    exact minBipDelOn_le H S cW

def embTake (m d : ℕ) (hm : m ≤ d) {V : Type*} (ψ : Fin d ↪ V) : Fin m ↪ V where
  toFun i := ψ ⟨i.1, by omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj (ψ.injective h))

@[simp] private lemma embTake_apply {m d : ℕ} (hm : m ≤ d) {V : Type*} (ψ : Fin d ↪ V) (i : Fin m) :
    embTake m d hm ψ i = ψ ⟨i.1, by omega⟩ := rfl

def embTail2 (m : ℕ) {V : Type*} (ψ : Fin (m + 2) ↪ V) : Fin 2 ↪ V where
  toFun i := ψ ⟨m + i.1, by omega⟩
  inj' i j h := Fin.ext (by have hv := Fin.mk.inj (ψ.injective h); omega)

@[simp] private lemma embTail2_apply {m : ℕ} {V : Type*} (ψ : Fin (m + 2) ↪ V) (i : Fin 2) :
    embTail2 m ψ i = ψ ⟨m + i.1, by omega⟩ := rfl

def embRight (k r c : ℕ) {V : Type*} (ψ : Fin (k + r + r + c) ↪ V) : Fin (k + r) ↪ V where
  toFun i := ψ ⟨if i.1 < k then i.1 else i.1 + r, by
    by_cases hi : i.1 < k
    · simp [hi]; omega
    · simp [hi]; have := i.isLt; omega⟩
  inj' i j h := by
    have hv := Fin.mk.inj (ψ.injective h)
    split_ifs at hv <;> exact Fin.ext (by omega)

@[simp] private lemma embRight_apply {k r c : ℕ} {V : Type*} (ψ : Fin (k + r + r + c) ↪ V) (i : Fin (k + r)) :
    embRight k r c ψ i = ψ ⟨if i.1 < k then i.1 else i.1 + r, by
      by_cases hi : i.1 < k
      · simp [hi]; omega
      · simp [hi]; have := i.isLt; omega⟩ := rfl

def patMask {k : ℕ} {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (Φ : Fin k ↪ V) (u : V) : ℕ :=
  ∑ i : Fin k, if G.Adj u (Φ i) then 2 ^ i.1 else 0

def codeOfEmb {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (ψ : Fin m ↪ V) : ℕ :=
  letI : DecidableRel (G.comap ψ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (ψ i) (ψ j)))
  graphToCode m (G.comap ψ)

lemma codeOfEmb_comap {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {N m : ℕ} (φ : Fin N ↪ V) (ψ : Fin m ↪ Fin N) [DecidableRel (G.comap φ).Adj] :
    codeOfEmb (G.comap φ) ψ = codeOfEmb G (ψ.trans φ) := by
  unfold codeOfEmb graphToCode
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hadj : G.Adj (φ (ψ i)) (φ (ψ j)) <;>
    simp [SimpleGraph.comap_adj, Function.Embedding.trans_apply, hadj]

lemma codeOfEmb_iso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) {m : ℕ} (ψ : Fin m ↪ V₁) :
    codeOfEmb G₂ (ψ.trans e.toEquiv.toEmbedding) = codeOfEmb G₁ ψ := by
  unfold codeOfEmb graphToCode
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hadj : G₁.Adj (ψ i) (ψ j) <;>
    simp [SimpleGraph.comap_adj, Function.Embedding.trans_apply, e.map_rel_iff, hadj]

lemma patMask_comap {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {N k : ℕ} (φ : Fin N ↪ V) (Φ : Fin k ↪ Fin N) (u : Fin N) [DecidableRel (G.comap φ).Adj] :
    patMask (G.comap φ) Φ u = patMask G (Φ.trans φ) (φ u) := by
  unfold patMask
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hadj : G.Adj (φ u) (φ (Φ i)) <;>
    simp [SimpleGraph.comap_adj, Function.Embedding.trans_apply, hadj]

lemma patMask_iso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) {k : ℕ} (Φ : Fin k ↪ V₁) (u : V₁) :
    patMask G₂ (Φ.trans e.toEquiv.toEmbedding) (e u) = patMask G₁ Φ u := by
  unfold patMask
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hadj : G₁.Adj u (Φ i) <;>
    simp [Function.Embedding.trans_apply, e.map_rel_iff, hadj]

lemma embTake_trans {m d : ℕ} (hm : m ≤ d) {V₁ V₂ : Type*} (φ : V₁ ↪ V₂) (ψ : Fin d ↪ V₁) :
    (embTake m d hm ψ).trans φ = embTake m d hm (ψ.trans φ) := rfl

lemma embTail2_trans {m : ℕ} {V₁ V₂ : Type*} (φ : V₁ ↪ V₂) (ψ : Fin (m + 2) ↪ V₁) :
    (embTail2 m ψ).trans φ = embTail2 m (ψ.trans φ) := rfl

lemma embRight_trans {k r c : ℕ} {V₁ V₂ : Type*} (φ : V₁ ↪ V₂) (ψ : Fin (k + r + r + c) ↪ V₁) :
    (embRight k r c ψ).trans φ = embRight k r c (ψ.trans φ) := rfl

def joinEmb {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) : Fin (k + d) ↪ V where
  toFun i := if hi : i.1 < k then Φ ⟨i.1, hi⟩ else (η ⟨i.1 - k, by have := i.isLt; omega⟩).1
  inj' i j hij := by
    have := i.isLt
    have := j.isLt
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (Φ.injective hij))
    · simp only [hi, hj, ↓reduceDIte] at hij
      exfalso
      exact (η ⟨j.1 - k, by omega⟩).2 (Finset.mem_image.mpr ⟨(⟨i.1, hi⟩ : Fin k), Finset.mem_univ _, hij⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exfalso
      exact (η ⟨i.1 - k, by omega⟩).2 (Finset.mem_image.mpr ⟨(⟨j.1, hj⟩ : Fin k), Finset.mem_univ _, hij.symm⟩)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have heq := Fin.mk.inj (η.injective (Subtype.ext hij))
      exact Fin.ext (by omega)

@[simp] private lemma joinEmb_apply_lt {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) (i : Fin (k + d)) (hi : i.1 < k) :
    joinEmb Φ η i = Φ ⟨i.1, hi⟩ := by
  change (if hi' : i.1 < k then Φ ⟨i.1, hi'⟩ else _) = Φ ⟨i.1, hi⟩
  simp [hi]

@[simp] private lemma joinEmb_apply_ge {k d : ℕ} {V : Type*} [DecidableEq V] (Φ : Fin k ↪ V)
    (η : Fin d ↪ {x : V // x ∉ Finset.univ.image Φ}) (i : Fin (k + d)) (hi : ¬ i.1 < k) :
    joinEmb Φ η i = (η ⟨i.1 - k, by have := i.isLt; omega⟩).1 := by
  change (if hi' : i.1 < k then _ else (η ⟨i.1 - k, _⟩).1) = _
  simp [hi]

lemma embAvg_split_head (k d : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (hkd : k + d ≤ Fintype.card V) (f : (Fin (k + d) ↪ V) → ℚ) :
    embAvg (Fin (k + d)) V f =
      embAvg (Fin k) V (fun Φ =>
        embAvg (Fin d) {x : V // x ∉ Finset.univ.image Φ} (fun η => f (joinEmb Φ η))) := by
  classical
  let Vrem := fun Φ : Fin k ↪ V => {x : V // x ∉ Finset.univ.image Φ}
  let eqv : (Fin (k + d) ↪ V) ≃ Σ Φ : Fin k ↪ V, (Fin d ↪ Vrem Φ) :=
    { toFun := fun ψ =>
        ⟨embTake k (k + d) (by omega) ψ,
          { toFun := fun i => ⟨ψ ⟨k + i.1, by have := i.isLt; omega⟩, by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
              have hv := Fin.mk.inj (ψ.injective hj)
              have hjlt := j.isLt
              omega⟩
            inj' := fun i₁ i₂ h => Fin.ext (by
              have hv := Fin.mk.inj (ψ.injective (congrArg Subtype.val h))
              omega) }⟩
      invFun := fun ⟨Φ, η⟩ => joinEmb Φ η
      left_inv := fun ψ => by
        ext i
        by_cases hi : i.1 < k
        · change (if h : i.1 < k then ψ ⟨i.1, _⟩ else _) = ψ i
          simp [hi]
        · change (if h : i.1 < k then _ else ψ ⟨k + (i.1 - k), _⟩) = ψ i
          simp only [hi, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨Φ, η⟩ => by
        have hhead : embTake k (k + d) (by omega) (joinEmb Φ η) = Φ := by
          ext i
          simp [i.isLt]
        have heq_fn : ∀ Φ' (hΦ : Φ' = Φ) (η' : Fin d ↪ Vrem Φ'),
            (∀ i : Fin d, (η' i).1 = (η i).1) → HEq η' η := by
          rintro Φ' rfl η' hi
          exact heq_of_eq (Function.Embedding.ext fun i => Subtype.ext (hi i))
        refine Sigma.ext hhead (heq_fn _ hhead _ fun i => ?_)
        have hnot : ¬ ((⟨k + i.1, by have := i.isLt; omega⟩ : Fin (k + d)).1 < k) := by
          dsimp; omega
        change (joinEmb Φ η ⟨k + i.1, _⟩) = (η i).1
        rw [joinEmb_apply_ge Φ η _ hnot]
        congr 1; congr 1; ext; simp }
  have hsum : ∑ ψ : Fin (k + d) ↪ V, f ψ =
      ∑ Φ : Fin k ↪ V, ∑ η : Fin d ↪ Vrem Φ, f (joinEmb Φ η) := by
    rw [Fintype.sum_equiv eqv _ (fun p => f (joinEmb p.1 p.2)) (fun ψ => by
      have := eqv.left_inv ψ
      change f ψ = f (joinEmb (eqv ψ).1 (eqv ψ).2)
      conv_lhs => rw [← this]
      rfl)]
    exact Fintype.sum_sigma _
  have hcard_rem : ∀ Φ : Fin k ↪ V,
      (Fintype.card (Fin d ↪ Vrem Φ) : ℚ) = ((Fintype.card V - k).descFactorial d : ℚ) := by
    intro Φ
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    have hVrem : Fintype.card (Vrem Φ) = Fintype.card V - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective,
        Finset.card_univ, Fintype.card_fin]
    rw [hVrem]
  have hcard_tot : (Fintype.card (Fin (k + d) ↪ V) : ℚ) =
      (Fintype.card (Fin k ↪ V) : ℚ) * ((Fintype.card V - k).descFactorial d : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast descFactorial_add (Fintype.card V) k d
  unfold embAvg
  rw [hsum, hcard_tot]
  have hterm : ∑ Φ : Fin k ↪ V, (∑ η : Fin d ↪ Vrem Φ, f (joinEmb Φ η)) / (Fintype.card (Fin d ↪ Vrem Φ) : ℚ) =
      ∑ Φ : Fin k ↪ V, (∑ η : Fin d ↪ Vrem Φ, f (joinEmb Φ η)) / ((Fintype.card V - k).descFactorial d : ℚ) :=
    Finset.sum_congr rfl fun Φ _ => by rw [hcard_rem Φ]
  rw [hterm, ← Finset.sum_div, div_div, mul_comm ((Fintype.card V - k).descFactorial d : ℚ)]

private def finCastEmb {a b : ℕ} (h : a = b) : Fin a ↪ Fin b where
  toFun i := ⟨i.1, h ▸ i.isLt⟩
  inj' _ _ hij := Fin.ext (Fin.mk.inj hij)

@[simp] private lemma finCastEmb_apply_val {a b : ℕ} (h : a = b) (i : Fin a) :
    (finCastEmb h i).1 = i.1 := rfl

private lemma embAvg_fin_cast {a b : ℕ} (h : a = b) {V : Type*} [Fintype V] [DecidableEq V]
    (f : (Fin a ↪ V) → ℚ) :
    embAvg (Fin a) V f = embAvg (Fin b) V (fun ψ => f ((finCastEmb h).trans ψ)) := by
  subst h
  have heq : finCastEmb (rfl : a = a) = Function.Embedding.refl (Fin a) := by ext i; rfl
  simp [heq]

lemma descFactorial_ratio_lin_bound {n r N : ℕ} (hrN : r ≤ N) (hnN : 3 * N + 4 ≤ n) :
    ((n.descFactorial r * n.descFactorial 2 - n.descFactorial (r + 2) : ℕ) : ℚ) /
        ((n.descFactorial r * n.descFactorial 2 : ℕ) : ℚ) ≤
      10 * (N : ℚ) ^ 2 / (n : ℚ) := by
  have hD₁ : n.descFactorial (r + 2) = n.descFactorial r * (n - r).descFactorial 2 :=
    descFactorial_add n r 2
  have hle : n.descFactorial (r + 2) ≤ n.descFactorial r * n.descFactorial 2 := by
    rw [hD₁]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le _ (by omega))
  have hD₂pos : 0 < (n.descFactorial r * n.descFactorial 2 : ℚ) := by
    exact_mod_cast mul_pos (descFactorial_pos (by omega)) (descFactorial_pos (by omega))
  have hcast_sub : ((n.descFactorial r * n.descFactorial 2 - n.descFactorial (r + 2) : ℕ) : ℚ) /
      ((n.descFactorial r * n.descFactorial 2 : ℕ) : ℚ) =
      1 - ((n - r).descFactorial 2 : ℚ) / (n.descFactorial 2 : ℚ) := by
    rw [Nat.cast_sub hle, sub_div, hD₁]
    push_cast
    have hnr_ne : (n.descFactorial r : ℚ) ≠ 0 := by
      exact_mod_cast (descFactorial_pos (by omega)).ne'
    have hn2_ne : (n.descFactorial 2 : ℚ) ≠ 0 := by
      exact_mod_cast (descFactorial_pos (by omega)).ne'
    field_simp
  rw [hcast_sub]
  have hn1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < n - 1 by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast show 0 < n by omega
  have h2_ge : ((n - r).descFactorial 2 : ℚ) / (n.descFactorial 2 : ℚ) ≥
      1 - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    have hsub1 : ((n - r - 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) - (r : ℚ) := by
      rw [show n - r - 1 = (n - 1) - r by omega, Nat.cast_sub (by omega)]
    have hsub0 : ((n - r : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hsub1, hsub0]
    have hprod : (((n - 1 : ℕ) : ℚ) - (r : ℚ)) * ((n : ℚ) - (r : ℚ)) / (((n - 1 : ℕ) : ℚ) * (n : ℚ)) =
        (1 - (r : ℚ) / ((n - 1 : ℕ) : ℚ)) * (1 - (r : ℚ) / (n : ℚ)) := by
      field_simp
    rw [hprod]
    have ha0 : 0 ≤ (r : ℚ) / ((n - 1 : ℕ) : ℚ) := div_nonneg (Nat.cast_nonneg _) hn1_pos.le
    have hb0 : 0 ≤ (r : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have hbn : (r : ℚ) / (n : ℚ) ≤ (r : ℚ) / ((n - 1 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn1_pos (by exact_mod_cast show n - 1 ≤ n by omega)
    calc (1 - (r : ℚ) / ((n - 1 : ℕ) : ℚ)) * (1 - (r : ℚ) / (n : ℚ))
        = 1 - (r : ℚ) / ((n - 1 : ℕ) : ℚ) - (r : ℚ) / (n : ℚ) +
            ((r : ℚ) / ((n - 1 : ℕ) : ℚ)) * ((r : ℚ) / (n : ℚ)) := by ring
      _ ≥ 1 - (r : ℚ) / ((n - 1 : ℕ) : ℚ) - (r : ℚ) / ((n - 1 : ℕ) : ℚ) + 0 := by
          linarith [hbn, mul_nonneg ha0 hb0]
      _ = 1 - 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by ring
  have hhalf_n1 : (n : ℚ) ≤ 2 * ((n - 1 : ℕ) : ℚ) := by
    exact_mod_cast show n ≤ 2 * (n - 1) by omega
  have hb2 : 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 4 * (r : ℚ) / (n : ℚ) := by
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    nlinarith [(Nat.cast_nonneg r : (0 : ℚ) ≤ r)]
  have hrN_q : (r : ℚ) ≤ (N : ℚ) := by exact_mod_cast hrN
  have hr_sq : 4 * (r : ℚ) ≤ 10 * (N : ℚ) ^ 2 := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp
    · have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hrpos
      nlinarith [sq_nonneg (N : ℚ)]
  calc 1 - ((n - r).descFactorial 2 : ℚ) / (n.descFactorial 2 : ℚ)
      ≤ 2 * (r : ℚ) / ((n - 1 : ℕ) : ℚ) := by linarith
    _ ≤ 4 * (r : ℚ) / (n : ℚ) := hb2
    _ ≤ 10 * (N : ℚ) ^ 2 / (n : ℚ) := div_le_div_of_nonneg_right hr_sq hn_pos.le

-- ==========================================================================
-- The 5 Universal Flag Evaluators
-- ==========================================================================

noncomputable def evalLinEdge (m : ℕ) (f : ℕ → ℚ) (rho sgn : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  sgn * embAvg (Fin (m + 2)) V (fun ψ =>
    f (codeOfEmb G (embTake m (m + 2) (by omega) ψ)) *
      ((if G.Adj (ψ ⟨m, by omega⟩) (ψ ⟨m + 1, by omega⟩) then (1 : ℚ) else 0) - rho))

open Classical in
noncomputable def evalLinCut (k r : ℕ) (σ : SimpleGraph (Fin k))
    (f q_pat : ℕ → ℚ) (t : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  embAvg (Fin (k + r + 2)) V (fun ψ =>
    let Φ := embTake k (k + r + 2) (by omega) ψ
    let u := ψ ⟨k + r, by omega⟩
    let v := ψ ⟨k + r + 1, by omega⟩
    (if G.comap Φ = σ then (1 : ℚ) else 0) *
      f (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega) ψ)) *
      (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) -
  t * embAvg (Fin (k + r)) V (fun ψ =>
    (if G.comap (embTake k (k + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      f (codeOfEmb G ψ))

open Classical in
noncomputable def evalSosMat (k r : ℕ) (σ : SimpleGraph (Fin k)) (M : ℕ → ℕ → ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  embAvg (Fin (k + r + r)) V (fun ψ =>
    (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
        (codeOfEmb G (embRight k r 0 ψ)))

noncomputable def evalSosRank1 (k r : ℕ) (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  evalSosMat k r σ (fun a b => v a * v b) G

open Classical in
noncomputable def evalSqEdgeMat (k r : ℕ) (σ : SimpleGraph (Fin k)) (M : ℕ → ℕ → ℚ)
    (rho sgn : ℚ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  sgn * (embAvg (Fin (k + r + r + 2)) V (fun ψ =>
    (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
        (codeOfEmb G (embRight k r 2 ψ)) *
      (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0)) -
    rho * embAvg (Fin (k + r + r)) V (fun ψ =>
      (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
        M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
          (codeOfEmb G (embRight k r 0 ψ))))

noncomputable def evalSqEdgeRank1 (k r : ℕ) (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ)
    (rho sgn : ℚ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  evalSqEdgeMat k r σ (fun a b => v a * v b) rho sgn G

open Classical in
noncomputable def evalSqCutMat (k r : ℕ) (σ : SimpleGraph (Fin k)) (M : ℕ → ℕ → ℚ)
    (q_pat : ℕ → ℚ) (t : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  embAvg (Fin (k + r + r + 2)) V (fun ψ =>
    let Φ := embTake k (k + r + r + 2) (by omega) ψ
    let u := ψ ⟨k + r + r, by omega⟩
    let v := ψ ⟨k + r + r + 1, by omega⟩
    (if G.comap Φ = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
        (codeOfEmb G (embRight k r 2 ψ)) *
      (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) -
  t * embAvg (Fin (k + r + r)) V (fun ψ =>
    (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
        (codeOfEmb G (embRight k r 0 ψ)))

noncomputable def evalSqCutRank1 (k r : ℕ) (σ : SimpleGraph (Fin k)) (v q_pat : ℕ → ℚ)
    (t : ℚ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  evalSqCutMat k r σ (fun a b => v a * v b) q_pat t G

-- ==========================================================================
-- Graph Isomorphism Invariance & Composition Averaging
-- ==========================================================================

private lemma embAvg_iso {d : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (e : V₁ ≃ V₂) (f : (Fin d ↪ V₁) → ℚ)
    (g : (Fin d ↪ V₂) → ℚ) (hfg : ∀ ψ : Fin d ↪ V₁, g (ψ.trans e.toEmbedding) = f ψ) :
    embAvg (Fin d) V₂ g = embAvg (Fin d) V₁ f := by
  classical
  let eqv : (Fin d ↪ V₁) ≃ (Fin d ↪ V₂) := Equiv.embeddingCongr (Equiv.refl (Fin d)) e
  have hsum : ∑ ψ' : Fin d ↪ V₂, g ψ' = ∑ ψ : Fin d ↪ V₁, f ψ := by
    rw [← Fintype.sum_equiv eqv _ _ fun ψ => by
      have : eqv ψ = ψ.trans e.toEmbedding := rfl
      rw [this, hfg ψ]]
  have hcard : Fintype.card (Fin d ↪ V₂) = Fintype.card (Fin d ↪ V₁) :=
    (Fintype.card_congr eqv).symm
  unfold embAvg
  rw [hsum, hcard]

lemma evalLinEdge_iso (m : ℕ) (f : ℕ → ℚ) (rho sgn : ℚ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    evalLinEdge m f rho sgn G₂ = evalLinEdge m f rho sgn G₁ := by
  unfold evalLinEdge
  congr 1
  refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
  rw [← embTake_trans, codeOfEmb_iso G₁ G₂ e]
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, e.map_rel_iff]

lemma evalLinCut_iso (k r : ℕ) (σ : SimpleGraph (Fin k)) (f q_pat : ℕ → ℚ) (t : ℚ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    evalLinCut k r σ f q_pat t G₂ = evalLinCut k r σ f q_pat t G₁ := by
  classical
  unfold evalLinCut
  refine congrArg₂ (· - t * ·) ?_ ?_
  · refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
    dsimp only
    have hcomap : G₂.comap ((embTake k (k + r + 2) (by omega) ψ).trans e.toEquiv.toEmbedding) =
        G₁.comap (embTake k (k + r + 2) (by omega) ψ) := by
      ext a b
      simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, e.map_rel_iff]
    rw [← embTake_trans, ← embTake_trans, hcomap, codeOfEmb_iso G₁ G₂ e]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      patMask_iso G₁ G₂ e, e.map_rel_iff]
  · refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
    have hcomap : G₂.comap ((embTake k (k + r) (by omega) ψ).trans e.toEquiv.toEmbedding) =
        G₁.comap (embTake k (k + r) (by omega) ψ) := by
      ext a b
      simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, e.map_rel_iff]
    rw [← embTake_trans, hcomap, codeOfEmb_iso G₁ G₂ e]

lemma evalSosMat_iso (k r : ℕ) (σ : SimpleGraph (Fin k)) (M : ℕ → ℕ → ℚ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    evalSosMat k r σ M G₂ = evalSosMat k r σ M G₁ := by
  classical
  unfold evalSosMat
  refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
  have hcomap : G₂.comap ((embTake k (k + r + r) (by omega) ψ).trans e.toEquiv.toEmbedding) =
      G₁.comap (embTake k (k + r + r) (by omega) ψ) := by
    ext a b
    simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv, e.map_rel_iff]
  rw [← embTake_trans, ← embTake_trans, ← embRight_trans, hcomap,
    codeOfEmb_iso G₁ G₂ e, codeOfEmb_iso G₁ G₂ e]

lemma evalSqEdgeMat_iso (k r : ℕ) (σ : SimpleGraph (Fin k)) (M : ℕ → ℕ → ℚ) (rho sgn : ℚ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    evalSqEdgeMat k r σ M rho sgn G₂ = evalSqEdgeMat k r σ M rho sgn G₁ := by
  classical
  unfold evalSqEdgeMat
  refine congrArg (HMul.hMul sgn) (congrArg₂ (· - rho * ·) ?_ ?_)
  · refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
    have hcomap : G₂.comap ((embTake k (k + r + r + 2) (by omega) ψ).trans e.toEquiv.toEmbedding) =
        G₁.comap (embTake k (k + r + r + 2) (by omega) ψ) := by
      ext a b
      simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, e.map_rel_iff]
    rw [← embTake_trans, ← embTake_trans, ← embRight_trans, hcomap,
      codeOfEmb_iso G₁ G₂ e, codeOfEmb_iso G₁ G₂ e]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, e.map_rel_iff]
  · refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
    have hcomap : G₂.comap ((embTake k (k + r + r) (by omega) ψ).trans e.toEquiv.toEmbedding) =
        G₁.comap (embTake k (k + r + r) (by omega) ψ) := by
      ext a b
      simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, e.map_rel_iff]
    rw [← embTake_trans, ← embTake_trans, ← embRight_trans, hcomap,
      codeOfEmb_iso G₁ G₂ e, codeOfEmb_iso G₁ G₂ e]

lemma evalSqCutMat_iso (k r : ℕ) (σ : SimpleGraph (Fin k)) (M : ℕ → ℕ → ℚ)
    (q_pat : ℕ → ℚ) (t : ℚ)
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    evalSqCutMat k r σ M q_pat t G₂ = evalSqCutMat k r σ M q_pat t G₁ := by
  classical
  unfold evalSqCutMat
  refine congrArg₂ (· - t * ·) ?_ ?_
  · refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
    dsimp only
    have hcomap : G₂.comap ((embTake k (k + r + r + 2) (by omega) ψ).trans e.toEquiv.toEmbedding) =
        G₁.comap (embTake k (k + r + r + 2) (by omega) ψ) := by
      ext a b
      simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, e.map_rel_iff]
    rw [← embTake_trans, ← embTake_trans, ← embRight_trans, hcomap,
      codeOfEmb_iso G₁ G₂ e, codeOfEmb_iso G₁ G₂ e]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      patMask_iso G₁ G₂ e, e.map_rel_iff]
  · refine embAvg_iso e.toEquiv _ _ fun ψ => ?_
    have hcomap : G₂.comap ((embTake k (k + r + r) (by omega) ψ).trans e.toEquiv.toEmbedding) =
        G₁.comap (embTake k (k + r + r) (by omega) ψ) := by
      ext a b
      simp only [SimpleGraph.comap_adj, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv, e.map_rel_iff]
    rw [← embTake_trans, ← embTake_trans, ← embRight_trans, hcomap,
      codeOfEmb_iso G₁ G₂ e, codeOfEmb_iso G₁ G₂ e]

lemma evalLinEdge_compose (m N : ℕ) (hmN : m + 2 ≤ N) (f : ℕ → ℚ) (rho sgn : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (hNV : N ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalLinEdge m f rho sgn (G.comap φ)) = evalLinEdge m f rho sgn G := by
  classical
  have h1 := embAvg_compose hmN hNV (fun ψ => f (codeOfEmb G (embTake m (m + 2) (by omega) ψ)) *
    ((if G.Adj (ψ ⟨m, by omega⟩) (ψ ⟨m + 1, by omega⟩) then (1 : ℚ) else 0) - rho))
  unfold evalLinEdge
  have hlin : ∀ (a : (Fin N ↪ V) → ℚ),
      embAvg (Fin N) V (fun φ => sgn * a φ) = sgn * embAvg (Fin N) V a := by
    intro a
    unfold embAvg
    rw [← Finset.mul_sum, mul_div_assoc']
  rw [hlin]
  refine congrArg (HMul.hMul sgn) ?_
  rw [← h1]
  refine congrArg (embAvg (Fin N) V) (funext fun φ =>
    congrArg (embAvg (Fin (m + 2)) (Fin N)) (funext fun ψ => ?_))
  rw [codeOfEmb_comap, embTake_trans]
  rfl

lemma evalLinCut_compose (k r N : ℕ) (hkrN : k + r + 2 ≤ N) (σ : SimpleGraph (Fin k))
    (f q_pat : ℕ → ℚ) (t : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (hNV : N ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalLinCut k r σ f q_pat t (G.comap φ)) = evalLinCut k r σ f q_pat t G := by
  classical
  have hp := embAvg_compose hkrN hNV (fun ψ =>
    let Φ := embTake k (k + r + 2) (by omega) ψ
    let u := ψ ⟨k + r, by omega⟩
    let v := ψ ⟨k + r + 1, by omega⟩
    (if G.comap Φ = σ then (1 : ℚ) else 0) *
      f (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega) ψ)) *
      (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0))
  have hc := embAvg_compose (show k + r ≤ N by omega) hNV (fun ψ =>
    (if G.comap (embTake k (k + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      f (codeOfEmb G ψ))
  unfold evalLinCut
  have hsub_avg : ∀ (a b : (Fin N ↪ V) → ℚ),
      embAvg (Fin N) V (fun φ => a φ - t * b φ) = embAvg (Fin N) V a - t * embAvg (Fin N) V b := by
    intro a b
    unfold embAvg
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc']
  rw [hsub_avg]
  have hp' : embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      embAvg (Fin (k + r + 2)) (Fin N) (fun ψ =>
        let Φ := embTake k (k + r + 2) (by omega) ψ
        let u := ψ ⟨k + r, by omega⟩
        let v := ψ ⟨k + r + 1, by omega⟩
        (if (G.comap φ).comap Φ = σ then (1 : ℚ) else 0) *
          f (codeOfEmb (G.comap φ) (embTake (k + r) (k + r + 2) (by omega) ψ)) *
          (if (G.comap φ).Adj u v then
            (1 + q_pat (patMask (G.comap φ) Φ u) * q_pat (patMask (G.comap φ) Φ v)) / 2 else 0))) =
      embAvg (Fin (k + r + 2)) V (fun ψ =>
        let Φ := embTake k (k + r + 2) (by omega) ψ
        let u := ψ ⟨k + r, by omega⟩
        let v := ψ ⟨k + r + 1, by omega⟩
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          f (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega) ψ)) *
          (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) := by
    rw [← hp]
    refine congrArg (embAvg (Fin N) V) (funext fun φ =>
      congrArg (embAvg (Fin (k + r + 2)) (Fin N)) (funext fun ψ => ?_))
    dsimp only
    have hcom : (G.comap φ).comap (embTake k (k + r + 2) (by omega) ψ) =
        G.comap (embTake k (k + r + 2) (by omega) (ψ.trans φ)) := by
      ext a b; rfl
    rw [hcom, codeOfEmb_comap, embTake_trans, patMask_comap, patMask_comap, embTake_trans]
    rfl
  have hc' : embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      embAvg (Fin (k + r)) (Fin N) (fun ψ =>
        (if (G.comap φ).comap (embTake k (k + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          f (codeOfEmb (G.comap φ) ψ))) =
      embAvg (Fin (k + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          f (codeOfEmb G ψ)) := by
    rw [← hc]
    refine congrArg (embAvg (Fin N) V) (funext fun φ =>
      congrArg (embAvg (Fin (k + r)) (Fin N)) (funext fun ψ => ?_))
    have hcom : (G.comap φ).comap (embTake k (k + r) (by omega) ψ) =
        G.comap (embTake k (k + r) (by omega) (ψ.trans φ)) := by
      ext a b; rfl
    rw [hcom, codeOfEmb_comap]
  exact congrArg₂ (· - t * ·) hp' hc'

lemma evalSosMat_compose (k r N : ℕ) (hkrN : k + r + r ≤ N) (σ : SimpleGraph (Fin k))
    (M : ℕ → ℕ → ℚ) {V : Type*} [Fintype V] [DecidableEq V] (hNV : N ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalSosMat k r σ M (G.comap φ)) = evalSosMat k r σ M G := by
  classical
  have h1 := embAvg_compose hkrN hNV (fun ψ =>
    (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
        (codeOfEmb G (embRight k r 0 ψ)))
  unfold evalSosMat
  rw [← h1]
  refine congrArg (embAvg (Fin N) V) (funext fun φ =>
    congrArg (embAvg (Fin (k + r + r)) (Fin N)) (funext fun ψ => ?_))
  have hcom : (G.comap φ).comap (embTake k (k + r + r) (by omega) ψ) =
      G.comap (embTake k (k + r + r) (by omega) (ψ.trans φ)) := by ext a b; rfl
  rw [hcom, codeOfEmb_comap, codeOfEmb_comap, embTake_trans, embRight_trans]

lemma evalSqEdgeMat_compose (k r N : ℕ) (hkrN : k + r + r + 2 ≤ N) (σ : SimpleGraph (Fin k))
    (M : ℕ → ℕ → ℚ) (rho sgn : ℚ) {V : Type*} [Fintype V] [DecidableEq V]
    (hNV : N ≤ Fintype.card V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalSqEdgeMat k r σ M rho sgn (G.comap φ)) = evalSqEdgeMat k r σ M rho sgn G := by
  classical
  have hp := embAvg_compose hkrN hNV (fun ψ =>
    (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
        (codeOfEmb G (embRight k r 2 ψ)) *
      (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0))
  have hm := embAvg_compose (show k + r + r ≤ N by omega) hNV (fun ψ =>
    (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
        (codeOfEmb G (embRight k r 0 ψ)))
  unfold evalSqEdgeMat
  have hlin : ∀ (a b : (Fin N ↪ V) → ℚ),
      embAvg (Fin N) V (fun φ => sgn * (a φ - rho * b φ)) =
        sgn * (embAvg (Fin N) V a - rho * embAvg (Fin N) V b) := by
    intro a b
    unfold embAvg
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hlin]
  have hp' : embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      embAvg (Fin (k + r + r + 2)) (Fin N) (fun ψ =>
        (if (G.comap φ).comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          M (codeOfEmb (G.comap φ) (embTake (k + r) (k + r + r + 2) (by omega) ψ))
            (codeOfEmb (G.comap φ) (embRight k r 2 ψ)) *
          (if (G.comap φ).Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0))) =
      embAvg (Fin (k + r + r + 2)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
            (codeOfEmb G (embRight k r 2 ψ)) *
          (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0)) := by
    rw [← hp]
    refine congrArg (embAvg (Fin N) V) (funext fun φ =>
      congrArg (embAvg (Fin (k + r + r + 2)) (Fin N)) (funext fun ψ => ?_))
    have hcom : (G.comap φ).comap (embTake k (k + r + r + 2) (by omega) ψ) =
        G.comap (embTake k (k + r + r + 2) (by omega) (ψ.trans φ)) := by ext a b; rfl
    rw [hcom, codeOfEmb_comap, codeOfEmb_comap, embTake_trans, embRight_trans]
    rfl
  have hm' : embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      embAvg (Fin (k + r + r)) (Fin N) (fun ψ =>
        (if (G.comap φ).comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          M (codeOfEmb (G.comap φ) (embTake (k + r) (k + r + r) (by omega) ψ))
            (codeOfEmb (G.comap φ) (embRight k r 0 ψ)))) =
      embAvg (Fin (k + r + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
            (codeOfEmb G (embRight k r 0 ψ))) := by
    rw [← hm]
    refine congrArg (embAvg (Fin N) V) (funext fun φ =>
      congrArg (embAvg (Fin (k + r + r)) (Fin N)) (funext fun ψ => ?_))
    have hcom : (G.comap φ).comap (embTake k (k + r + r) (by omega) ψ) =
        G.comap (embTake k (k + r + r) (by omega) (ψ.trans φ)) := by ext a b; rfl
    rw [hcom, codeOfEmb_comap, codeOfEmb_comap, embTake_trans, embRight_trans]
  exact congrArg (HMul.hMul sgn) (congrArg₂ (· - rho * ·) hp' hm')

lemma evalSqCutMat_compose (k r N : ℕ) (hkrN : k + r + r + 2 ≤ N) (σ : SimpleGraph (Fin k))
    (M : ℕ → ℕ → ℚ) (q_pat : ℕ → ℚ) (t : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (hNV : N ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      evalSqCutMat k r σ M q_pat t (G.comap φ)) = evalSqCutMat k r σ M q_pat t G := by
  classical
  have hp := embAvg_compose hkrN hNV (fun ψ =>
    let Φ := embTake k (k + r + r + 2) (by omega) ψ
    let u := ψ ⟨k + r + r, by omega⟩
    let v := ψ ⟨k + r + r + 1, by omega⟩
    (if G.comap Φ = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
        (codeOfEmb G (embRight k r 2 ψ)) *
      (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0))
  have hm := embAvg_compose (show k + r + r ≤ N by omega) hNV (fun ψ =>
    (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
      M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
        (codeOfEmb G (embRight k r 0 ψ)))
  unfold evalSqCutMat
  have hsub_avg : ∀ (a b : (Fin N ↪ V) → ℚ),
      embAvg (Fin N) V (fun φ => a φ - t * b φ) = embAvg (Fin N) V a - t * embAvg (Fin N) V b := by
    intro a b
    unfold embAvg
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc']
  rw [hsub_avg]
  have hp' : embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      embAvg (Fin (k + r + r + 2)) (Fin N) (fun ψ =>
        let Φ := embTake k (k + r + r + 2) (by omega) ψ
        let u := ψ ⟨k + r + r, by omega⟩
        let v := ψ ⟨k + r + r + 1, by omega⟩
        (if (G.comap φ).comap Φ = σ then (1 : ℚ) else 0) *
          M (codeOfEmb (G.comap φ) (embTake (k + r) (k + r + r + 2) (by omega) ψ))
            (codeOfEmb (G.comap φ) (embRight k r 2 ψ)) *
          (if (G.comap φ).Adj u v then
            (1 + q_pat (patMask (G.comap φ) Φ u) * q_pat (patMask (G.comap φ) Φ v)) / 2 else 0))) =
      embAvg (Fin (k + r + r + 2)) V (fun ψ =>
        let Φ := embTake k (k + r + r + 2) (by omega) ψ
        let u := ψ ⟨k + r + r, by omega⟩
        let v := ψ ⟨k + r + r + 1, by omega⟩
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
            (codeOfEmb G (embRight k r 2 ψ)) *
          (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) := by
    rw [← hp]
    refine congrArg (embAvg (Fin N) V) (funext fun φ =>
      congrArg (embAvg (Fin (k + r + r + 2)) (Fin N)) (funext fun ψ => ?_))
    dsimp only
    have hcom : (G.comap φ).comap (embTake k (k + r + r + 2) (by omega) ψ) =
        G.comap (embTake k (k + r + r + 2) (by omega) (ψ.trans φ)) := by ext a b; rfl
    rw [hcom, codeOfEmb_comap, codeOfEmb_comap, embTake_trans, embRight_trans,
      patMask_comap, patMask_comap, embTake_trans]
    rfl
  have hm' : embAvg (Fin N) V (fun φ =>
      letI : DecidableRel (G.comap φ).Adj := fun i j => inferInstanceAs (Decidable (G.Adj (φ i) (φ j)))
      embAvg (Fin (k + r + r)) (Fin N) (fun ψ =>
        (if (G.comap φ).comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          M (codeOfEmb (G.comap φ) (embTake (k + r) (k + r + r) (by omega) ψ))
            (codeOfEmb (G.comap φ) (embRight k r 0 ψ)))) =
      embAvg (Fin (k + r + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
            (codeOfEmb G (embRight k r 0 ψ))) := by
    rw [← hm]
    refine congrArg (embAvg (Fin N) V) (funext fun φ =>
      congrArg (embAvg (Fin (k + r + r)) (Fin N)) (funext fun ψ => ?_))
    have hcom : (G.comap φ).comap (embTake k (k + r + r) (by omega) ψ) =
        G.comap (embTake k (k + r + r) (by omega) (ψ.trans φ)) := by ext a b; rfl
    rw [hcom, codeOfEmb_comap, codeOfEmb_comap, embTake_trans, embRight_trans]
  exact congrArg₂ (· - t * ·) hp' hm'

lemma evalSosMat_eq_sum (k r : ℕ) (σ : SimpleGraph (Fin k))
    (vs : List (ℚ × (ℕ → ℚ))) (M : ℕ → ℕ → ℚ)
    (hM : ∀ a b, M a b = (vs.map (fun x => x.1 * (x.2 a * x.2 b))).sum)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    evalSosMat k r σ M G = (vs.map (fun x => x.1 * evalSosRank1 k r σ x.2 G)).sum := by
  classical
  induction vs generalizing M with
  | nil =>
    have h0 : ∀ a b, M a b = 0 := fun a b => by simpa using hM a b
    unfold evalSosMat embAvg
    simp [h0]
  | cons hd tl ih =>
    let Mtl : ℕ → ℕ → ℚ := fun a b => (tl.map (fun x => x.1 * (x.2 a * x.2 b))).sum
    have htl := ih Mtl (fun _ _ => rfl)
    have hsplit : evalSosMat k r σ M G =
        hd.1 * evalSosRank1 k r σ hd.2 G + evalSosMat k r σ Mtl G := by
      unfold evalSosMat evalSosRank1 evalSosMat embAvg
      rw [mul_div_assoc', Finset.mul_sum, ← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ψ _ => ?_
      have hM_pt := hM (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
        (codeOfEmb G (embRight k r 0 ψ))
      simp only [List.map_cons, List.sum_cons] at hM_pt
      dsimp only [Mtl]
      rw [hM_pt]
      ring
    rw [hsplit, htl]
    simp

lemma evalSqEdgeMat_eq_sum (k r : ℕ) (σ : SimpleGraph (Fin k))
    (vs : List (ℚ × (ℕ → ℚ))) (M : ℕ → ℕ → ℚ)
    (hM : ∀ a b, M a b = (vs.map (fun x => x.1 * (x.2 a * x.2 b))).sum)
    (rho sgn : ℚ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    evalSqEdgeMat k r σ M rho sgn G =
      (vs.map (fun x => x.1 * evalSqEdgeRank1 k r σ x.2 rho sgn G)).sum := by
  classical
  induction vs generalizing M with
  | nil =>
    have h0 : ∀ a b, M a b = 0 := fun a b => by simpa using hM a b
    unfold evalSqEdgeMat embAvg
    simp [h0]
  | cons hd tl ih =>
    let Mtl : ℕ → ℕ → ℚ := fun a b => (tl.map (fun x => x.1 * (x.2 a * x.2 b))).sum
    have htl := ih Mtl (fun _ _ => rfl)
    have hsplit : evalSqEdgeMat k r σ M rho sgn G =
        hd.1 * evalSqEdgeRank1 k r σ hd.2 rho sgn G + evalSqEdgeMat k r σ Mtl rho sgn G := by
      unfold evalSqEdgeMat evalSqEdgeRank1 evalSqEdgeMat embAvg
      have ha : (∑ ψ : Fin (k + r + r + 2) ↪ V,
          (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
            M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
              (codeOfEmb G (embRight k r 2 ψ)) *
            (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0)) =
          hd.1 * (∑ ψ : Fin (k + r + r + 2) ↪ V,
            (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
              (hd.2 (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ)) *
               hd.2 (codeOfEmb G (embRight k r 2 ψ))) *
              (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0)) +
          (∑ ψ : Fin (k + r + r + 2) ↪ V,
            (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
              Mtl (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
                (codeOfEmb G (embRight k r 2 ψ)) *
              (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have hM_pt := hM (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
          (codeOfEmb G (embRight k r 2 ψ))
        simp only [List.map_cons, List.sum_cons] at hM_pt
        dsimp only [Mtl]
        rw [hM_pt]
        ring
      have hm : (∑ ψ : Fin (k + r + r) ↪ V,
          (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
            M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
              (codeOfEmb G (embRight k r 0 ψ))) =
          hd.1 * (∑ ψ : Fin (k + r + r) ↪ V,
            (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
              (hd.2 (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ)) *
               hd.2 (codeOfEmb G (embRight k r 0 ψ)))) +
          (∑ ψ : Fin (k + r + r) ↪ V,
            (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
              Mtl (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
                (codeOfEmb G (embRight k r 0 ψ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have hM_pt := hM (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
          (codeOfEmb G (embRight k r 0 ψ))
        simp only [List.map_cons, List.sum_cons] at hM_pt
        dsimp only [Mtl]
        rw [hM_pt]
        ring
      rw [ha, hm]
      ring
    rw [hsplit, htl]
    simp

lemma evalSqCutMat_eq_sum (k r : ℕ) (σ : SimpleGraph (Fin k))
    (vs : List (ℚ × (ℕ → ℚ))) (M : ℕ → ℕ → ℚ)
    (hM : ∀ a b, M a b = (vs.map (fun x => x.1 * (x.2 a * x.2 b))).sum)
    (q_pat : ℕ → ℚ) (t : ℚ)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    evalSqCutMat k r σ M q_pat t G =
      (vs.map (fun x => x.1 * evalSqCutRank1 k r σ x.2 q_pat t G)).sum := by
  classical
  induction vs generalizing M with
  | nil =>
    have h0 : ∀ a b, M a b = 0 := fun a b => by simpa using hM a b
    unfold evalSqCutMat embAvg
    simp [h0]
  | cons hd tl ih =>
    let Mtl : ℕ → ℕ → ℚ := fun a b => (tl.map (fun x => x.1 * (x.2 a * x.2 b))).sum
    have htl := ih Mtl (fun _ _ => rfl)
    have hsplit : evalSqCutMat k r σ M q_pat t G =
        hd.1 * evalSqCutRank1 k r σ hd.2 q_pat t G + evalSqCutMat k r σ Mtl q_pat t G := by
      unfold evalSqCutMat evalSqCutRank1 evalSqCutMat embAvg
      have ha : (∑ ψ : Fin (k + r + r + 2) ↪ V,
          let Φ := embTake k (k + r + r + 2) (by omega) ψ
          let u := ψ ⟨k + r + r, by omega⟩
          let v := ψ ⟨k + r + r + 1, by omega⟩
          (if G.comap Φ = σ then (1 : ℚ) else 0) *
            M (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
              (codeOfEmb G (embRight k r 2 ψ)) *
            (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) =
          hd.1 * (∑ ψ : Fin (k + r + r + 2) ↪ V,
            let Φ := embTake k (k + r + r + 2) (by omega) ψ
            let u := ψ ⟨k + r + r, by omega⟩
            let v := ψ ⟨k + r + r + 1, by omega⟩
            (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (hd.2 (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ)) *
               hd.2 (codeOfEmb G (embRight k r 2 ψ))) *
              (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) +
          (∑ ψ : Fin (k + r + r + 2) ↪ V,
            let Φ := embTake k (k + r + r + 2) (by omega) ψ
            let u := ψ ⟨k + r + r, by omega⟩
            let v := ψ ⟨k + r + r + 1, by omega⟩
            (if G.comap Φ = σ then (1 : ℚ) else 0) *
              Mtl (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
                (codeOfEmb G (embRight k r 2 ψ)) *
              (if G.Adj u v then (1 + q_pat (patMask G Φ u) * q_pat (patMask G Φ v)) / 2 else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have hM_pt := hM (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ))
          (codeOfEmb G (embRight k r 2 ψ))
        simp only [List.map_cons, List.sum_cons] at hM_pt
        dsimp only [Mtl]
        rw [hM_pt]
        ring
      have hm : (∑ ψ : Fin (k + r + r) ↪ V,
          (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
            M (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
              (codeOfEmb G (embRight k r 0 ψ))) =
          hd.1 * (∑ ψ : Fin (k + r + r) ↪ V,
            (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
              (hd.2 (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ)) *
               hd.2 (codeOfEmb G (embRight k r 0 ψ)))) +
          (∑ ψ : Fin (k + r + r) ↪ V,
            (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
              Mtl (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
                (codeOfEmb G (embRight k r 0 ψ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        have hM_pt := hM (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ))
          (codeOfEmb G (embRight k r 0 ψ))
        simp only [List.map_cons, List.sum_cons] at hM_pt
        dsimp only [Mtl]
        rw [hM_pt]
        ring
      rw [ha, hm]
      ring
    rw [hsplit, htl]
    simp

-- ==========================================================================
-- Universal Soundness Theorems
-- ==========================================================================

private lemma edge_rem_avg_lo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hRN : 3 * R.card + 4 ≤ Fintype.card V - R.card)
    (rho : ℚ) (hrho : rho * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) ≤
      2 * ((edgesOn G Finset.univ).card : ℚ)) :
    rho - 4 * (R.card : ℚ) / ((Fintype.card V - R.card : ℕ) : ℚ) ≤
      embAvg (Fin 2) {x : V // x ∉ R} (fun e => if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) := by
  classical
  let s := Fintype.card V
  let r := R.card
  let Vrem := {x : V // x ∉ R}
  have hVrem : Fintype.card Vrem = s - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard2 : Fintype.card (Fin 2 ↪ Vrem) = (s - r) * (s - r - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  let f : Vrem → Vrem → ℚ := fun u v => if G.Adj u.1 v.1 then (1 : ℚ) else 0
  have hf_diag : ∀ u : Vrem, f u u = 0 := fun u => by simp [f, G.loopless.irrefl]
  have hsum2 : ∑ e : Fin 2 ↪ Vrem, f (e 0) (e 1) = ∑ u : Vrem, ∑ v : Vrem, f u v :=
    sum_fin2_emb f hf_diag
  let Srem : Finset V := Finset.univ \ R
  let eqv_rem : Vrem ≃ ↥Srem :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_srem : ∑ u : Vrem, ∑ v : Vrem, f u v =
      ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0 := by
    rw [Fintype.sum_equiv eqv_rem (fun u => ∑ v : Vrem, f u v)
      (fun u => ∑ v : Vrem, f (eqv_rem.symm u) v) (fun _ => rfl)]
    have hinner : ∀ u : ↥Srem, ∑ v : Vrem, f (eqv_rem.symm u) v =
        ∑ v ∈ Srem, if G.Adj u.1 v then (1 : ℚ) else 0 := fun u => by
      rw [Fintype.sum_equiv eqv_rem (fun v => f (eqv_rem.symm u) v)
        (fun v => if G.Adj u.1 v.1 then (1 : ℚ) else 0) (fun _ => rfl)]
      exact Finset.sum_coe_sort Srem (fun v => if G.Adj u.1 v then (1 : ℚ) else 0)
    simp_rw [hinner]
    exact Finset.sum_coe_sort Srem (fun u => ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0)
  have hdel := edge_deleted_vertices_lo G Finset.univ R (Finset.subset_univ _)
  have hs_univ : (Finset.univ : Finset V).card = s := Finset.card_univ
  have hs_ge2 : 2 ≤ s := by omega
  have hsr_pos : (0 : ℚ) < ((s - r : ℕ) : ℚ) := by exact_mod_cast show 0 < s - r by omega
  have hsr1_pos : (0 : ℚ) < ((s - r - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < s - r - 1 by omega
  have hden_pos : (0 : ℚ) < ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) := mul_pos hsr_pos hsr1_pos
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast show 0 < s by omega
  have hs1_pos : (0 : ℚ) < ((s : ℚ) - 1) := by
    have : (2 : ℚ) ≤ s := by exact_mod_cast hs_ge2
    linarith
  have hden_s_pos : (0 : ℚ) < (s : ℚ) * ((s : ℚ) - 1) := mul_pos hs_pos hs1_pos
  have hden_le : ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) ≤ (s : ℚ) * ((s : ℚ) - 1) := by
    have h1 : ((s - r : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast Nat.sub_le s r
    have h2 : ((s - r - 1 : ℕ) : ℚ) ≤ (s : ℚ) - 1 := by
      have : (s - r - 1 : ℕ) ≤ s - 1 := by omega
      have hcast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [← hcast]
      exact_mod_cast this
    exact mul_le_mul h1 h2 hsr1_pos.le hs_pos.le
  have hsum_nn : 0 ≤ ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have h2r_half : (s : ℚ) ≤ 2 * ((s - r : ℕ) : ℚ) := by exact_mod_cast show s ≤ 2 * (s - r) by omega
  have h2s1_half : (s : ℚ) ≤ 2 * ((s : ℚ) - 1) := by
    have : (4 : ℚ) ≤ s := by exact_mod_cast show 4 ≤ s by omega
    linarith
  have hmain1 : rho - 2 * (r : ℚ) / ((s : ℚ) - 1) ≤
      (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0) / ((s : ℚ) * ((s : ℚ) - 1)) := by
    rw [hs_univ] at hdel
    have hdel' : rho * ((s : ℚ) * ((s : ℚ) - 1)) - 2 * (r : ℚ) * (s : ℚ) ≤
        ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0 := by linarith
    have hdiv := div_le_div_of_nonneg_right hdel' hden_s_pos.le
    calc rho - 2 * (r : ℚ) / ((s : ℚ) - 1)
        = (rho * ((s : ℚ) * ((s : ℚ) - 1)) - 2 * (r : ℚ) * (s : ℚ)) / ((s : ℚ) * ((s : ℚ) - 1)) := by
          field_simp
      _ ≤ (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0) / ((s : ℚ) * ((s : ℚ) - 1)) := hdiv
  have hmain2 : (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0) / ((s : ℚ) * ((s : ℚ) - 1)) ≤
      (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0) /
        (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) :=
    div_le_div_of_nonneg_left hsum_nn hden_pos hden_le
  have hsr_le : ((s - r : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast Nat.sub_le s r
  have h4r : 2 * (r : ℚ) / ((s : ℚ) - 1) ≤ 4 * (r : ℚ) / ((s - r : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ hs1_pos hsr_pos]
    calc 2 * (r : ℚ) * ((s - r : ℕ) : ℚ)
        ≤ 2 * (r : ℚ) * (s : ℚ) := mul_le_mul_of_nonneg_left hsr_le (by positivity)
      _ ≤ 2 * (r : ℚ) * (2 * ((s : ℚ) - 1)) := mul_le_mul_of_nonneg_left h2s1_half (by positivity)
      _ = 4 * (r : ℚ) * ((s : ℚ) - 1) := by ring
  unfold embAvg
  rw [hsum2, hsum_srem, hcard2]
  push_cast
  linarith

private lemma edge_rem_avg_hi {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hRN : 3 * R.card + 4 ≤ Fintype.card V - R.card)
    (rho : ℚ) (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hrho : 2 * ((edgesOn G Finset.univ).card : ℚ) ≤
      rho * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))) :
    embAvg (Fin 2) {x : V // x ∉ R} (fun e => if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) ≤
      rho + 4 * (R.card : ℚ) / ((Fintype.card V - R.card : ℕ) : ℚ) := by
  classical
  let s := Fintype.card V
  let r := R.card
  let Vrem := {x : V // x ∉ R}
  have hVrem : Fintype.card Vrem = s - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard2 : Fintype.card (Fin 2 ↪ Vrem) = (s - r) * (s - r - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  let f : Vrem → Vrem → ℚ := fun u v => if G.Adj u.1 v.1 then (1 : ℚ) else 0
  have hf_diag : ∀ u : Vrem, f u u = 0 := fun u => by simp [f, G.loopless.irrefl]
  have hsum2 : ∑ e : Fin 2 ↪ Vrem, f (e 0) (e 1) = ∑ u : Vrem, ∑ v : Vrem, f u v :=
    sum_fin2_emb f hf_diag
  let Srem : Finset V := Finset.univ \ R
  let eqv_rem : Vrem ≃ ↥Srem :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_srem : ∑ u : Vrem, ∑ v : Vrem, f u v =
      ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0 := by
    rw [Fintype.sum_equiv eqv_rem (fun u => ∑ v : Vrem, f u v)
      (fun u => ∑ v : Vrem, f (eqv_rem.symm u) v) (fun _ => rfl)]
    have hinner : ∀ u : ↥Srem, ∑ v : Vrem, f (eqv_rem.symm u) v =
        ∑ v ∈ Srem, if G.Adj u.1 v then (1 : ℚ) else 0 := fun u => by
      rw [Fintype.sum_equiv eqv_rem (fun v => f (eqv_rem.symm u) v)
        (fun v => if G.Adj u.1 v.1 then (1 : ℚ) else 0) (fun _ => rfl)]
      exact Finset.sum_coe_sort Srem (fun v => if G.Adj u.1 v then (1 : ℚ) else 0)
    simp_rw [hinner]
    exact Finset.sum_coe_sort Srem (fun u => ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0)
  have hdel := edge_deleted_vertices_hi G Finset.univ R (Finset.subset_univ _)
  have hsr_pos : (0 : ℚ) < ((s - r : ℕ) : ℚ) := by exact_mod_cast show 0 < s - r by omega
  have hsr1_pos : (0 : ℚ) < ((s - r - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < s - r - 1 by omega
  have hden_pos : (0 : ℚ) < ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) := mul_pos hsr_pos hsr1_pos
  have hdiff_den : (s : ℚ) * ((s : ℚ) - 1) - ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) ≤
      2 * (r : ℚ) * (s : ℚ) := by
    have hsr_cast : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := by rw [Nat.cast_sub (by omega)]
    have hsr1_cast : ((s - r - 1 : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) - 1 := by
      rw [show s - r - 1 = s - (r + 1) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hsr_cast, hsr1_cast]
    nlinarith [sq_nonneg (r : ℚ), (Nat.cast_nonneg r : (0 : ℚ) ≤ r)]
  have h2sr1 : (s : ℚ) ≤ 2 * ((s - r - 1 : ℕ) : ℚ) := by
    exact_mod_cast show s ≤ 2 * (s - r - 1) by omega
  have hnum_le : (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0) ≤
      rho * ((s : ℚ) * ((s : ℚ) - 1)) := by linarith
  have hdiv1 : (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 : ℚ) else 0) /
      (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) ≤
      rho * ((s : ℚ) * ((s : ℚ) - 1)) / (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) :=
    div_le_div_of_nonneg_right hnum_le hden_pos.le
  have hdiv2 : rho * ((s : ℚ) * ((s : ℚ) - 1)) / (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) - rho ≤
      4 * (r : ℚ) / ((s - r : ℕ) : ℚ) := by
    have h1 : rho * ((s : ℚ) * ((s : ℚ) - 1)) / (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) - rho =
        rho * (((s : ℚ) * ((s : ℚ) - 1) - ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) /
          (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ))) := by
      field_simp
    rw [h1]
    have h2 : (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) > 0 := hden_pos
    have hq_le : ((s : ℚ) * ((s : ℚ) - 1) - ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) /
        (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) ≤ 4 * (r : ℚ) / ((s - r : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ hden_pos hsr_pos]
      calc ((s : ℚ) * ((s : ℚ) - 1) - ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) * ((s - r : ℕ) : ℚ)
          ≤ (2 * (r : ℚ) * (s : ℚ)) * ((s - r : ℕ) : ℚ) := mul_le_mul_of_nonneg_right hdiff_den hsr_pos.le
        _ ≤ (2 * (r : ℚ) * (2 * ((s - r - 1 : ℕ) : ℚ))) * ((s - r : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2sr1 (by positivity)) hsr_pos.le
        _ = 4 * (r : ℚ) * (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) := by ring
    have hrhs_nn : 0 ≤ 4 * (r : ℚ) / ((s - r : ℕ) : ℚ) := div_nonneg (by positivity) hsr_pos.le
    calc rho * (((s : ℚ) * ((s : ℚ) - 1) - ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) /
          (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)))
        ≤ 1 * (((s : ℚ) * ((s : ℚ) - 1) - ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) /
          (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ))) := by
          refine mul_le_mul_of_nonneg_right hrho1 ?_
          have : ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) ≤ (s : ℚ) * ((s : ℚ) - 1) := by
            have hsr_cast : ((s - r : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast Nat.sub_le s r
            have hsr1_cast : ((s - r - 1 : ℕ) : ℚ) ≤ (s : ℚ) - 1 := by
              have : (s - r - 1 : ℕ) ≤ s - 1 := by omega
              have hcast : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
              rw [← hcast]; exact_mod_cast this
            exact mul_le_mul hsr_cast hsr1_cast hsr1_pos.le (by positivity)
          exact div_nonneg (sub_nonneg.mpr this) hden_pos.le
      _ ≤ 4 * (r : ℚ) / ((s - r : ℕ) : ℚ) := by simpa using hq_le
  unfold embAvg
  rw [hsum2, hsum_srem, hcard2]
  push_cast
  linarith

private lemma cut_rem_avg_lo {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (hRN : 3 * R.card + 4 ≤ Fintype.card V - R.card)
    (q : V → ℚ) (hq : ∀ v ∈ Finset.univ \ R, -1 ≤ q v ∧ q v ≤ 1)
    (t : ℚ) (ht : t * ((Fintype.card V : ℚ) ^ 2) ≤ 2 * (minBipDelOn G Finset.univ : ℚ)) :
    t - 4 * (R.card : ℚ) / ((Fintype.card V - R.card : ℕ) : ℚ) ≤
      embAvg (Fin 2) {x : V // x ∉ R} (fun e =>
        if G.Adj (e 0).1 (e 1).1 then (1 + q (e 0).1 * q (e 1).1) / 2 else 0) := by
  classical
  let s := Fintype.card V
  let r := R.card
  let Vrem := {x : V // x ∉ R}
  have hVrem : Fintype.card Vrem = s - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hcard2 : Fintype.card (Fin 2 ↪ Vrem) = (s - r) * (s - r - 1) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  let f : Vrem → Vrem → ℚ := fun u v =>
    if G.Adj u.1 v.1 then (1 + q u.1 * q v.1) / 2 else 0
  have hf_diag : ∀ u : Vrem, f u u = 0 := fun u => by simp [f, G.loopless.irrefl]
  have hsum2 : ∑ e : Fin 2 ↪ Vrem, f (e 0) (e 1) = ∑ u : Vrem, ∑ v : Vrem, f u v :=
    sum_fin2_emb f hf_diag
  let Srem : Finset V := Finset.univ \ R
  let eqv_rem : Vrem ≃ ↥Srem :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_sdiff.mp hx).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum_srem : ∑ u : Vrem, ∑ v : Vrem, f u v =
      ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0 := by
    rw [Fintype.sum_equiv eqv_rem (fun u => ∑ v : Vrem, f u v)
      (fun u => ∑ v : Vrem, f (eqv_rem.symm u) v) (fun _ => rfl)]
    have hinner : ∀ u : ↥Srem, ∑ v : Vrem, f (eqv_rem.symm u) v =
        ∑ v ∈ Srem, if G.Adj u.1 v then (1 + q u.1 * q v) / 2 else 0 := fun u => by
      rw [Fintype.sum_equiv eqv_rem (fun v => f (eqv_rem.symm u) v)
        (fun v => if G.Adj u.1 v.1 then (1 + q u.1 * q v.1) / 2 else 0) (fun _ => rfl)]
      exact Finset.sum_coe_sort Srem (fun v => if G.Adj u.1 v then (1 + q u.1 * q v) / 2 else 0)
    simp_rw [hinner]
    exact Finset.sum_coe_sort Srem (fun u => ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0)
  have hdel := cut_deleted_vertices_bound G Finset.univ R (Finset.subset_univ _) q hq
  have hs_univ : (Finset.univ : Finset V).card = s := Finset.card_univ
  rw [hs_univ] at hdel
  have hsr_pos : (0 : ℚ) < ((s - r : ℕ) : ℚ) := by exact_mod_cast show 0 < s - r by omega
  have hsr1_pos : (0 : ℚ) < ((s - r - 1 : ℕ) : ℚ) := by exact_mod_cast show 0 < s - r - 1 by omega
  have hden_pos : (0 : ℚ) < ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) := mul_pos hsr_pos hsr1_pos
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast show 0 < s by omega
  have hden_le : ((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ) ≤ (s : ℚ) ^ 2 := by
    have h1 : ((s - r : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast Nat.sub_le s r
    have h2 : ((s - r - 1 : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast show s - r - 1 ≤ s by omega
    nlinarith [hsr_pos.le, hsr1_pos.le]
  have hsum_nn : 0 ≤ ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0 := by
    refine Finset.sum_nonneg fun u hu => Finset.sum_nonneg fun v hv => ?_
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hqu := hq u hu
      have hqv := hq v hv
      have : -1 ≤ q u * q v := by nlinarith [abs_le.mpr hqu, abs_le.mpr hqv]
      linarith
    · simp [hadj]
  have h2sr : (s : ℚ) ≤ 2 * ((s - r : ℕ) : ℚ) := by exact_mod_cast show s ≤ 2 * (s - r) by omega
  have hsum_half : 2 * (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0) =
      ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hdel2 : t * (s : ℚ) ^ 2 - (r : ℚ) * (s : ℚ) ≤
      ∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0 := by linarith
  have hmain1 : t - (r : ℚ) / (s : ℚ) ≤
      (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0) / (s : ℚ) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hdel2 (sq_nonneg (s : ℚ))
    calc t - (r : ℚ) / (s : ℚ)
        = (t * (s : ℚ) ^ 2 - (r : ℚ) * (s : ℚ)) / (s : ℚ) ^ 2 := by field_simp
      _ ≤ (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0) / (s : ℚ) ^ 2 := hdiv
  have hmain2 : (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0) / (s : ℚ) ^ 2 ≤
      (∑ u ∈ Srem, ∑ v ∈ Srem, if G.Adj u v then (1 + q u * q v) / 2 else 0) /
        (((s - r : ℕ) : ℚ) * ((s - r - 1 : ℕ) : ℚ)) :=
    div_le_div_of_nonneg_left hsum_nn hden_pos hden_le
  have hsr_le : ((s - r : ℕ) : ℚ) ≤ (s : ℚ) := by exact_mod_cast Nat.sub_le s r
  have h4r : (r : ℚ) / (s : ℚ) ≤ 4 * (r : ℚ) / ((s - r : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ hs_pos hsr_pos]
    calc (r : ℚ) * ((s - r : ℕ) : ℚ)
        ≤ (r : ℚ) * (s : ℚ) := mul_le_mul_of_nonneg_left hsr_le (Nat.cast_nonneg _)
      _ ≤ 4 * (r : ℚ) * (s : ℚ) := by
          have : 0 ≤ (r : ℚ) * (s : ℚ) := mul_nonneg (Nat.cast_nonneg _) hs_pos.le
          linarith
  unfold embAvg
  rw [hsum2, hsum_srem, hcard2]
  push_cast
  linarith

theorem sound_lin_edge_lo (m N : ℕ) (hmN : m ≤ N) (f : ℕ → ℚ) (F_max : ℚ)
    (hf0 : ∀ c, 0 ≤ f c) (hfB : ∀ c, f c ≤ F_max)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rho_lo : ℚ) (hrho : rho_lo * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) ≤
      2 * ((edgesOn G Finset.univ).card : ℚ)) :
    -(F_max * (4 * (N : ℚ) / ((Fintype.card V - N : ℕ) : ℚ))) ≤ evalLinEdge m f rho_lo 1 G := by
  classical
  have hF0 : 0 ≤ F_max := (hf0 0).trans (hfB 0)
  let s := Fintype.card V
  have hsplit := embAvg_split_head m 2 (by omega) (fun ψ =>
    f (codeOfEmb G (embTake m (m + 2) (by omega) ψ)) *
      ((if G.Adj (ψ ⟨m, by omega⟩) (ψ ⟨m + 1, by omega⟩) then (1 : ℚ) else 0) - rho_lo))
  have hinner : ∀ Φ : Fin m ↪ V,
      embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
        f (codeOfEmb G (embTake m (m + 2) (by omega) (joinEmb Φ η))) *
          ((if G.Adj ((joinEmb Φ η) (⟨m, by omega⟩ : Fin (m + 2)))
            ((joinEmb Φ η) (⟨m + 1, by omega⟩ : Fin (m + 2))) then (1 : ℚ) else 0) - rho_lo)) =
        f (codeOfEmb G Φ) * (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
          if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_lo) := by
    intro Φ
    have htake : ∀ η : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
        embTake m (m + 2) (by omega) (joinEmb Φ η) = Φ := by
      intro η; ext i; simp [i.isLt]
    have he0 : ∀ η : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
        (joinEmb Φ η) (⟨m, by omega⟩ : Fin (m + 2)) = (η 0).1 := by
      intro η; rw [joinEmb_apply_ge Φ η _ (by dsimp; omega)]
      congr 1; congr 1; ext; simp
    have he1 : ∀ η : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
        (joinEmb Φ η) (⟨m + 1, by omega⟩ : Fin (m + 2)) = (η 1).1 := by
      intro η; rw [joinEmb_apply_ge Φ η _ (by dsimp; omega)]
      congr 1; congr 1; ext; simp
    unfold embAvg
    simp_rw [htake, he0, he1, ← Finset.mul_sum, mul_div_assoc, Finset.sum_sub_distrib, sub_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℚ) ≠ 0 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (descFactorial_pos (by omega : 2 ≤ s - m)).ne'
    rw [mul_div_cancel_left₀ _ hcard_ne]
  have hpt : ∀ Φ : Fin m ↪ V,
      -(F_max * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
        f (codeOfEmb G Φ) * (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
          if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_lo) := by
    intro Φ
    let R := Finset.univ.image Φ
    have hR : R.card = m := by rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
    have hlo := edge_rem_avg_lo G R (by omega) rho_lo hrho
    rw [hR] at hlo
    have hsr_pos : (0 : ℚ) < ((s - m : ℕ) : ℚ) := by exact_mod_cast show 0 < s - m by omega
    have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
    have h4m : 4 * (m : ℚ) / ((s - m : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := by
      have h1 : 4 * (m : ℚ) ≤ 4 * (N : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_left 4 hmN
      have h2 : ((s - N : ℕ) : ℚ) ≤ ((s - m : ℕ) : ℚ) := by exact_mod_cast show s - N ≤ s - m by omega
      calc 4 * (m : ℚ) / ((s - m : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - m : ℕ) : ℚ) :=
            div_le_div_of_nonneg_right h1 hsr_pos.le
        _ ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by positivity) hsN_pos h2
    have hdiff : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
        embAvg (Fin 2) {x : V // x ∉ R} (fun e => if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_lo := by
      linarith
    have hc := hf0 (codeOfEmb G Φ)
    have hcb := hfB (codeOfEmb G Φ)
    have hε : 0 ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := div_nonneg (by positivity) hsN_pos.le
    have h1 : 0 ≤ f (codeOfEmb G Φ) * (embAvg (Fin 2) {x : V // x ∉ R} (fun e =>
        if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_lo + 4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
      mul_nonneg hc (by linarith)
    have h2 : 0 ≤ (F_max - f (codeOfEmb G Φ)) * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
      mul_nonneg (sub_nonneg.mpr hcb) hε
    linarith
  unfold evalLinEdge
  rw [one_mul, hsplit]
  simp_rw [hinner]
  unfold embAvg
  have hcard_pos : (0 : ℚ) < (Fintype.card (Fin m ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos (by omega : m ≤ s)
  rw [le_div_iff₀ hcard_pos]
  calc -(F_max * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) * (Fintype.card (Fin m ↪ V) : ℚ)
      = ∑ _Φ : Fin m ↪ V, -(F_max * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ Φ : Fin m ↪ V, f (codeOfEmb G Φ) *
          (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
            if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_lo) :=
        Finset.sum_le_sum fun Φ _ => hpt Φ

theorem sound_lin_edge_hi (m N : ℕ) (hmN : m ≤ N) (f : ℕ → ℚ) (F_max : ℚ)
    (hf0 : ∀ c, 0 ≤ f c) (hfB : ∀ c, f c ≤ F_max)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rho_hi : ℚ) (hrho0 : 0 ≤ rho_hi) (hrho1 : rho_hi ≤ 1)
    (hrho : 2 * ((edgesOn G Finset.univ).card : ℚ) ≤
      rho_hi * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))) :
    -(F_max * (4 * (N : ℚ) / ((Fintype.card V - N : ℕ) : ℚ))) ≤ evalLinEdge m f rho_hi (-1) G := by
  classical
  have hF0 : 0 ≤ F_max := (hf0 0).trans (hfB 0)
  let s := Fintype.card V
  have hsplit := embAvg_split_head m 2 (by omega) (fun ψ =>
    f (codeOfEmb G (embTake m (m + 2) (by omega) ψ)) *
      ((if G.Adj (ψ ⟨m, by omega⟩) (ψ ⟨m + 1, by omega⟩) then (1 : ℚ) else 0) - rho_hi))
  have hinner : ∀ Φ : Fin m ↪ V,
      embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
        f (codeOfEmb G (embTake m (m + 2) (by omega) (joinEmb Φ η))) *
          ((if G.Adj ((joinEmb Φ η) (⟨m, by omega⟩ : Fin (m + 2)))
            ((joinEmb Φ η) (⟨m + 1, by omega⟩ : Fin (m + 2))) then (1 : ℚ) else 0) - rho_hi)) =
        f (codeOfEmb G Φ) * (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
          if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_hi) := by
    intro Φ
    have htake : ∀ η : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
        embTake m (m + 2) (by omega) (joinEmb Φ η) = Φ := by
      intro η; ext i; simp [i.isLt]
    have he0 : ∀ η : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
        (joinEmb Φ η) (⟨m, by omega⟩ : Fin (m + 2)) = (η 0).1 := by
      intro η; rw [joinEmb_apply_ge Φ η _ (by dsimp; omega)]
      congr 1; congr 1; ext; simp
    have he1 : ∀ η : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
        (joinEmb Φ η) (⟨m + 1, by omega⟩ : Fin (m + 2)) = (η 1).1 := by
      intro η; rw [joinEmb_apply_ge Φ η _ (by dsimp; omega)]
      congr 1; congr 1; ext; simp
    unfold embAvg
    simp_rw [htake, he0, he1, ← Finset.mul_sum, mul_div_assoc, Finset.sum_sub_distrib, sub_div,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_ne : (Fintype.card (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℚ) ≠ 0 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (descFactorial_pos (by omega : 2 ≤ s - m)).ne'
    rw [mul_div_cancel_left₀ _ hcard_ne]
  have hpt : ∀ Φ : Fin m ↪ V,
      -(f (codeOfEmb G Φ) * (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
        if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_hi)) ≥
      -(F_max * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) := by
    intro Φ
    let R := Finset.univ.image Φ
    have hR : R.card = m := by rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
    have hhi := edge_rem_avg_hi G R (by omega) rho_hi hrho0 hrho1 hrho
    rw [hR] at hhi
    have hsr_pos : (0 : ℚ) < ((s - m : ℕ) : ℚ) := by exact_mod_cast show 0 < s - m by omega
    have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
    have h4m : 4 * (m : ℚ) / ((s - m : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := by
      have h1 : 4 * (m : ℚ) ≤ 4 * (N : ℚ) := by exact_mod_cast Nat.mul_le_mul_left 4 hmN
      have h2 : ((s - N : ℕ) : ℚ) ≤ ((s - m : ℕ) : ℚ) := by exact_mod_cast show s - N ≤ s - m by omega
      calc 4 * (m : ℚ) / ((s - m : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - m : ℕ) : ℚ) :=
            div_le_div_of_nonneg_right h1 hsr_pos.le
        _ ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (by positivity) hsN_pos h2
    have hdiff : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
        -(embAvg (Fin 2) {x : V // x ∉ R} (fun e => if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_hi) := by
      linarith
    have hc := hf0 (codeOfEmb G Φ)
    have hcb := hfB (codeOfEmb G Φ)
    have hε : 0 ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := div_nonneg (by positivity) hsN_pos.le
    have h1 : 0 ≤ f (codeOfEmb G Φ) * (-(embAvg (Fin 2) {x : V // x ∉ R} (fun e =>
        if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_hi) + 4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
      mul_nonneg hc (by linarith)
    have h2 : 0 ≤ (F_max - f (codeOfEmb G Φ)) * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
      mul_nonneg (sub_nonneg.mpr hcb) hε
    linarith
  unfold evalLinEdge
  rw [hsplit]
  simp_rw [hinner]
  unfold embAvg
  have hcard_pos : (0 : ℚ) < (Fintype.card (Fin m ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos (by omega : m ≤ s)
  rw [neg_one_mul, ← neg_div, ← Finset.sum_neg_distrib]
  rw [le_div_iff₀ hcard_pos]
  calc -(F_max * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) * (Fintype.card (Fin m ↪ V) : ℚ)
      = ∑ _Φ : Fin m ↪ V, -(F_max * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ Φ : Fin m ↪ V, -(f (codeOfEmb G Φ) *
          (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
            if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0) - rho_hi)) :=
        Finset.sum_le_sum fun Φ _ => hpt Φ

-- Master fiber-product reduction for quadratic terms (c = 0 and c = 2) and linear cut (r + 2)

open Classical in
private lemma sq_prod_c0_bound (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ) (B : ℚ) (hv : ∀ c, |v c| ≤ B)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    |(embAvg (Fin (k + r + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ)) *
           v (codeOfEmb G (embRight k r 0 ψ))))) -
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2)| ≤
      2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ)) := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0)
  let s := Fintype.card V
  let hc0 : k + r + r = k + (r + r) := by ring
  let c0 : Fin (k + r + r) ↪ Fin (k + (r + r)) := finCastEmb hc0
  rw [embAvg_fin_cast hc0, embAvg_split_head k (r + r) (by omega)]
  have hcard_k : (0 : ℚ) < (Fintype.card (Fin k ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos (by omega : k ≤ s)
  have hpt : ∀ Φ : Fin k ↪ V,
      |embAvg (Fin (r + r)) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
          (if G.comap (embTake k (k + r + r) (by omega) (c0.trans (joinEmb Φ η))) = σ then (1 : ℚ) else 0) *
            (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) (c0.trans (joinEmb Φ η)))) *
             v (codeOfEmb G (embRight k r 0 (c0.trans (joinEmb Φ η)))))) -
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2| ≤
      2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    intro Φ
    let Vrem := {x : V // x ∉ Finset.univ.image Φ}
    letI : Fintype Vrem := inferInstanceAs (Fintype {x : V // x ∉ Finset.univ.image Φ})
    have hVrem : Fintype.card Vrem = s - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
    have htake_k : ∀ η : Fin (r + r) ↪ Vrem,
        embTake k (k + r + r) (by omega) (c0.trans (joinEmb Φ η)) = Φ := by
      intro η; ext i
      simp only [embTake_apply, Function.Embedding.trans_apply]
      have hlt : (c0 ⟨i.1, by omega⟩).1 < k := i.isLt
      rw [joinEmb_apply_lt Φ η _ hlt]
      rfl
    have htake_l : ∀ η : Fin (r + r) ↪ Vrem,
        embTake (k + r) (k + r + r) (by omega) (c0.trans (joinEmb Φ η)) =
          joinEmb Φ (embTake r (r + r) (by omega) η) := by
      intro η; ext i
      simp only [embTake_apply, Function.Embedding.trans_apply]
      by_cases hi : i.1 < k
      · have hlt : (c0 ⟨i.1, by omega⟩).1 < k := hi
        rw [joinEmb_apply_lt Φ η _ hlt, joinEmb_apply_lt Φ _ i hi]; rfl
      · have hge : ¬ (c0 ⟨i.1, by omega⟩).1 < k := hi
        rw [joinEmb_apply_ge Φ η _ hge, joinEmb_apply_ge Φ _ i hi]; rfl
    let sliceB : (Fin (r + r) ↪ Vrem) → (Fin r ↪ Vrem) := fun η =>
      { toFun := fun i => η ⟨r + i.1, by omega⟩
        inj' := fun i₁ i₂ h => Fin.ext (by have := Fin.mk.inj (η.injective h); omega) }
    have hright_l : ∀ η : Fin (r + r) ↪ Vrem,
        embRight k r 0 (c0.trans (joinEmb Φ η)) = joinEmb Φ (sliceB η) := by
      intro η; ext i
      simp only [embRight_apply, Function.Embedding.trans_apply]
      by_cases hi : i.1 < k
      · have hlt : (c0 ⟨if i.1 < k then i.1 else i.1 + r, by split_ifs <;> omega⟩).1 < k := by
          dsimp [c0]; simp [hi]
        rw [joinEmb_apply_lt Φ η _ hlt, joinEmb_apply_lt Φ _ i hi]
        dsimp [c0]; simp [hi]
      · have hge : ¬ (c0 ⟨if i.1 < k then i.1 else i.1 + r, by split_ifs <;> omega⟩).1 < k := by
          dsimp [c0]; simp [hi]; omega
        rw [joinEmb_apply_ge Φ η _ hge, joinEmb_apply_ge Φ _ i hi]
        exact congrArg (fun j => (η j).1) (Fin.ext (by dsimp [c0]; simp [hi]; omega))
    simp_rw [htake_k, htake_l, hright_l]
    by_cases hσ : G.comap Φ = σ
    · simp only [hσ, ↓reduceIte, one_mul]
      let ι : (Fin (r + r) ↪ Vrem) ↪ (Fin r ↪ Vrem) × (Fin r ↪ Vrem) :=
        { toFun := fun η => (embTake r (r + r) (by omega) η, sliceB η)
          inj' := fun η₁ η₂ h => by
            ext i
            by_cases hi : i.1 < r
            · have h1 := congrArg (fun p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) => p.1 ⟨i.1, hi⟩) h
              exact congrArg Subtype.val h1
            · have h2 := congrArg (fun p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) => p.2 ⟨i.1 - r, by omega⟩) h
              change η₁ ⟨r + (i.1 - r), by omega⟩ = η₂ ⟨r + (i.1 - r), by omega⟩ at h2
              have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin (r + r)) = i := Fin.ext (by dsimp; omega)
              rw [← hidx]
              exact congrArg Subtype.val h2 }
      let a : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) → ℚ := fun p =>
        v (codeOfEmb G (joinEmb Φ p.1)) * v (codeOfEmb G (joinEmb Φ p.2))
      have ha_bd : ∀ p, |a p| ≤ B ^ 2 := fun p => by
        dsimp only [a]
        rw [abs_mul, sq]
        exact mul_le_mul (hv _) (hv _) (abs_nonneg _) hB0
      have hDpos : 0 < Fintype.card (Fin (r + r) ↪ Vrem) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem]
        exact descFactorial_pos (by omega)
      have hdiff := disj_prod_avg_diff ι a (B ^ 2) ha_bd hDpos
      have hprod_eq : (∑ p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem), a p) /
          (Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem)) : ℚ) =
          (embAvg (Fin r) Vrem (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 := by
        unfold embAvg
        rw [Fintype.sum_prod_type, Fintype.card_prod]
        push_cast
        have hsum_sq : ∑ x : Fin r ↪ Vrem, ∑ y : Fin r ↪ Vrem,
            v (codeOfEmb G (joinEmb Φ x)) * v (codeOfEmb G (joinEmb Φ y)) =
            (∑ x : Fin r ↪ Vrem, v (codeOfEmb G (joinEmb Φ x))) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
        rw [show ∑ x : Fin r ↪ Vrem, ∑ y : Fin r ↪ Vrem, a (x, y) =
            (∑ x : Fin r ↪ Vrem, v (codeOfEmb G (joinEmb Φ x))) ^ 2 from hsum_sq]
        field_simp
      have hcard_D : Fintype.card (Fin (r + r) ↪ Vrem) = (s - k).descFactorial (2 * r + 0) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem, show 2 * r + 0 = r + r by omega]
      have hcard_P : Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem)) =
          (s - k).descFactorial r ^ 2 * (s - k).descFactorial 0 := by
        rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, hVrem,
          Nat.descFactorial_zero, mul_one, sq]
      have hratio := descFactorial_ratio_bound (n := s - k) (r := r) (c := 0) (N := N)
        (by omega) hrN (by omega)
      rw [← hcard_D, ← hcard_P] at hratio
      have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
      have hsk_pos : (0 : ℚ) < ((s - k : ℕ) : ℚ) := by exact_mod_cast show 0 < s - k by omega
      have hratio2 : 10 * (N : ℚ) ^ 2 / ((s - k : ℕ) : ℚ) ≤ 10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hsN_pos (by exact_mod_cast show s - N ≤ s - k by omega)
      have hP_pos : (0 : ℚ) < (Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem)) : ℚ) := by
        rw [hcard_P]
        exact_mod_cast mul_pos (pow_pos (descFactorial_pos (by omega)) 2) (descFactorial_pos (by omega))
      have hbd_fin : 2 * B ^ 2 * ((Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem)) -
          Fintype.card (Fin (r + r) ↪ Vrem) : ℕ) : ℚ) /
          (Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem)) : ℚ) ≤
          2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (hratio.trans hratio2) (by positivity)
      unfold embAvg at hprod_eq ⊢
      rw [hprod_eq] at hdiff
      exact hdiff.trans hbd_fin
    · simp only [hσ, ↓reduceIte, zero_mul, sub_zero]
      unfold embAvg
      simp only [Finset.sum_const_zero, zero_div, abs_zero]
      positivity
  unfold embAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_k, div_le_iff₀ hcard_k]
  calc |∑ Φ : Fin k ↪ V, (embAvg (Fin (r + r)) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
          (if G.comap (embTake k (k + r + r) (by omega) (c0.trans (joinEmb Φ η))) = σ then (1 : ℚ) else 0) *
            (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) (c0.trans (joinEmb Φ η)))) *
             v (codeOfEmb G (embRight k r 0 (c0.trans (joinEmb Φ η)))))) -
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2)|
      ≤ ∑ Φ : Fin k ↪ V, |embAvg (Fin (r + r)) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
          (if G.comap (embTake k (k + r + r) (by omega) (c0.trans (joinEmb Φ η))) = σ then (1 : ℚ) else 0) *
            (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) (c0.trans (joinEmb Φ η)))) *
             v (codeOfEmb G (embRight k r 0 (c0.trans (joinEmb Φ η)))))) -
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Φ : Fin k ↪ V, 2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) :=
        Finset.sum_le_sum fun Φ _ => hpt Φ
    _ = 2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) * (Fintype.card (Fin k ↪ V) : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private def tail2Rem (k r : ℕ) {V : Type*} [DecidableEq V]
    (ψ : Fin (k + r + r + 2) ↪ V) :
    Fin 2 ↪ {x : V // x ∉ Finset.univ.image (embTake k (k + r + r + 2) (by omega) ψ)} where
  toFun i := ⟨ψ ⟨k + r + r + i.1, by have := i.isLt; omega⟩, by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hv := Fin.mk.inj (ψ.injective hj)
    have hjlt := j.isLt
    omega⟩
  inj' i₁ i₂ h := Fin.ext (by
    have hv := Fin.mk.inj (ψ.injective (congrArg Subtype.val h))
    omega)

open Classical in
private lemma sq_prod_c2_bound (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ) (B : ℚ) (hv : ∀ c, |v c| ≤ B)
    {V : Type*} [Fintype V] [DecidableEq V]
    (w_edge : (Φ : Fin k ↪ V) → (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) → ℚ)
    (hw_bd : ∀ Φ e, |w_edge Φ e| ≤ 1)
    (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    |(embAvg (Fin (k + r + r + 2)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r + 2) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          (v (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) ψ)) *
           v (codeOfEmb G (embRight k r 2 ψ))) *
          w_edge (embTake k (k + r + r + 2) (by omega) ψ) (tail2Rem k r ψ))) -
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ))| ≤
      2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ)) := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0)
  let s := Fintype.card V
  let hc2 : k + r + r + 2 = k + (r + r + 2) := by ring
  let c2 : Fin (k + r + r + 2) ↪ Fin (k + (r + r + 2)) := finCastEmb hc2
  rw [embAvg_fin_cast hc2, embAvg_split_head k (r + r + 2) (by omega)]
  have hcard_k : (0 : ℚ) < (Fintype.card (Fin k ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos (by omega : k ≤ s)
  have hpt : ∀ Φ : Fin k ↪ V,
      |embAvg (Fin (r + r + 2)) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
          (if G.comap (embTake k (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η))) = σ then (1 : ℚ) else 0) *
            (v (codeOfEmb G (embTake (k + r) (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η)))) *
             v (codeOfEmb G (embRight k r 2 (c2.trans (joinEmb Φ η))))) *
            w_edge (embTake k (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η)))
              (tail2Rem k r (c2.trans (joinEmb Φ η)))) -
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ)| ≤
      2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    intro Φ
    let Vrem := {x : V // x ∉ Finset.univ.image Φ}
    letI : Fintype Vrem := inferInstanceAs (Fintype {x : V // x ∉ Finset.univ.image Φ})
    have hVrem : Fintype.card Vrem = s - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
    have htake_k : ∀ η : Fin (r + r + 2) ↪ Vrem,
        embTake k (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η)) = Φ := by
      intro η; ext i
      simp only [embTake_apply, Function.Embedding.trans_apply]
      have hlt : (c2 ⟨i.1, by omega⟩).1 < k := i.isLt
      rw [joinEmb_apply_lt Φ η _ hlt]
      rfl
    have htake_l : ∀ η : Fin (r + r + 2) ↪ Vrem,
        embTake (k + r) (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η)) =
          joinEmb Φ (embTake r (r + r + 2) (by omega) η) := by
      intro η; ext i
      simp only [embTake_apply, Function.Embedding.trans_apply]
      by_cases hi : i.1 < k
      · have hlt : (c2 ⟨i.1, by omega⟩).1 < k := hi
        rw [joinEmb_apply_lt Φ η _ hlt, joinEmb_apply_lt Φ _ i hi]; rfl
      · have hge : ¬ (c2 ⟨i.1, by omega⟩).1 < k := hi
        rw [joinEmb_apply_ge Φ η _ hge, joinEmb_apply_ge Φ _ i hi]; rfl
    let sliceB : (Fin (r + r + 2) ↪ Vrem) → (Fin r ↪ Vrem) := fun η =>
      { toFun := fun i => η ⟨r + i.1, by omega⟩
        inj' := fun i₁ i₂ h => Fin.ext (by have := Fin.mk.inj (η.injective h); omega) }
    let sliceE : (Fin (r + r + 2) ↪ Vrem) → (Fin 2 ↪ Vrem) := fun η =>
      { toFun := fun i => η ⟨r + r + i.1, by omega⟩
        inj' := fun i₁ i₂ h => Fin.ext (by have := Fin.mk.inj (η.injective h); omega) }
    have hright_l : ∀ η : Fin (r + r + 2) ↪ Vrem,
        embRight k r 2 (c2.trans (joinEmb Φ η)) = joinEmb Φ (sliceB η) := by
      intro η; ext i
      simp only [embRight_apply, Function.Embedding.trans_apply]
      by_cases hi : i.1 < k
      · have hlt : (c2 ⟨if i.1 < k then i.1 else i.1 + r, by split_ifs <;> omega⟩).1 < k := by
          dsimp [c2]; simp [hi]
        rw [joinEmb_apply_lt Φ η _ hlt, joinEmb_apply_lt Φ _ i hi]
        dsimp [c2]; simp [hi]
      · have hge : ¬ (c2 ⟨if i.1 < k then i.1 else i.1 + r, by split_ifs <;> omega⟩).1 < k := by
          dsimp [c2]; simp [hi]; omega
        rw [joinEmb_apply_ge Φ η _ hge, joinEmb_apply_ge Φ _ i hi]
        exact congrArg (fun j => (η j).1) (Fin.ext (by dsimp [c2]; simp [hi]; omega))
    have hedge_l : ∀ η : Fin (r + r + 2) ↪ Vrem,
        w_edge (embTake k (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η)))
          (tail2Rem k r (c2.trans (joinEmb Φ η))) = w_edge Φ (sliceE η) := by
      intro η
      have heq_f : embTake k (k + r + r + 2) (by omega) (c2.trans (joinEmb Φ η)) = Φ := htake_k η
      have hcongr_fn : ∀ Φ' (hΦ : Φ = Φ') (e' : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ'}),
          (∀ i : Fin 2, (e' i).1 = (sliceE η i).1) →
          w_edge Φ' e' = w_edge Φ (sliceE η) := by
        rintro Φ' rfl e' hi
        exact congrArg (w_edge Φ) (Function.Embedding.ext fun i => Subtype.ext (hi i))
      refine hcongr_fn _ heq_f.symm _ fun i => ?_
      change ((c2.trans (joinEmb Φ η)) ⟨k + r + r + i.1, by have := i.isLt; omega⟩) = (sliceE η i).1
      rw [Function.Embedding.trans_apply]
      have hnot : ¬ (c2 ⟨k + r + r + i.1, by have := i.isLt; omega⟩).1 < k := by
        dsimp [c2]; omega
      rw [joinEmb_apply_ge Φ η _ hnot]
      exact congrArg (fun j => (η j).1) (Fin.ext (by dsimp [c2]; omega))
    simp_rw [htake_k, htake_l, hright_l, hedge_l]
    by_cases hσ : G.comap Φ = σ
    · simp only [hσ, ↓reduceIte, one_mul]
      let ι : (Fin (r + r + 2) ↪ Vrem) ↪ (Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem) :=
        { toFun := fun η => (embTake r (r + r + 2) (by omega) η, sliceB η, sliceE η)
          inj' := fun η₁ η₂ h => by
            ext i
            by_cases hi1 : i.1 < r
            · have h1 := congrArg (fun p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem) =>
                p.1 ⟨i.1, hi1⟩) h
              exact congrArg Subtype.val h1
            · by_cases hi2 : i.1 < r + r
              · have h2 := congrArg (fun p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem) =>
                  p.2.1 ⟨i.1 - r, by omega⟩) h
                change η₁ ⟨r + (i.1 - r), by omega⟩ = η₂ ⟨r + (i.1 - r), by omega⟩ at h2
                have hidx : (⟨r + (i.1 - r), by omega⟩ : Fin (r + r + 2)) = i := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact congrArg Subtype.val h2
              · have h3 := congrArg (fun p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem) =>
                  p.2.2 ⟨i.1 - (r + r), by omega⟩) h
                change η₁ ⟨r + r + (i.1 - (r + r)), by omega⟩ = η₂ ⟨r + r + (i.1 - (r + r)), by omega⟩ at h3
                have hidx : (⟨r + r + (i.1 - (r + r)), by omega⟩ : Fin (r + r + 2)) = i := Fin.ext (by dsimp; omega)
                rw [← hidx]
                exact congrArg Subtype.val h3 }
      let a : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem) → ℚ := fun p =>
        v (codeOfEmb G (joinEmb Φ p.1)) * v (codeOfEmb G (joinEmb Φ p.2.1)) * w_edge Φ p.2.2
      have ha_bd : ∀ p, |a p| ≤ B ^ 2 := fun p => by
        dsimp only [a]
        rw [abs_mul, abs_mul, sq]
        have h12 : |v (codeOfEmb G (joinEmb Φ p.1))| * |v (codeOfEmb G (joinEmb Φ p.2.1))| ≤ B * B :=
          mul_le_mul (hv _) (hv _) (abs_nonneg _) hB0
        calc |v (codeOfEmb G (joinEmb Φ p.1))| * |v (codeOfEmb G (joinEmb Φ p.2.1))| * |w_edge Φ p.2.2|
            ≤ (B * B) * 1 := mul_le_mul h12 (hw_bd Φ p.2.2) (abs_nonneg _) (mul_nonneg hB0 hB0)
          _ = B * B := mul_one _
      have hDpos : 0 < Fintype.card (Fin (r + r + 2) ↪ Vrem) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem]
        exact descFactorial_pos (by omega)
      have hdiff := disj_prod_avg_diff ι a (B ^ 2) ha_bd hDpos
      have hprod_eq : (∑ p : (Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem), a p) /
          (Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem)) : ℚ) =
          (embAvg (Fin r) Vrem (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
            embAvg (Fin 2) Vrem (w_edge Φ) := by
        unfold embAvg
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Fintype.card_prod, Fintype.card_prod]
        push_cast
        have hsum_eq : ∑ x : Fin r ↪ Vrem, ∑ y : Fin r ↪ Vrem, ∑ e : Fin 2 ↪ Vrem,
            v (codeOfEmb G (joinEmb Φ x)) * v (codeOfEmb G (joinEmb Φ y)) * w_edge Φ e =
            (∑ x : Fin r ↪ Vrem, v (codeOfEmb G (joinEmb Φ x))) ^ 2 *
              (∑ e : Fin 2 ↪ Vrem, w_edge Φ e) := by
          have h1 : ∀ x y : Fin r ↪ Vrem, ∑ e : Fin 2 ↪ Vrem,
              v (codeOfEmb G (joinEmb Φ x)) * v (codeOfEmb G (joinEmb Φ y)) * w_edge Φ e =
              (v (codeOfEmb G (joinEmb Φ x)) * v (codeOfEmb G (joinEmb Φ y))) *
                ∑ e : Fin 2 ↪ Vrem, w_edge Φ e := fun x y => by rw [← Finset.mul_sum]
          simp_rw [h1, ← Finset.sum_mul]
          congr 1
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
        rw [hsum_eq]
        field_simp
      have hcard_D : Fintype.card (Fin (r + r + 2) ↪ Vrem) = (s - k).descFactorial (2 * r + 2) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem, show 2 * r + 2 = r + r + 2 by omega]
      have hcard_P : Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem)) =
          (s - k).descFactorial r ^ 2 * (s - k).descFactorial 2 := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_fin, hVrem]
        ring
      have hratio := descFactorial_ratio_bound (n := s - k) (r := r) (c := 2) (N := N)
        (by omega) hrN (by omega)
      rw [← hcard_D, ← hcard_P] at hratio
      have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
      have hsk_pos : (0 : ℚ) < ((s - k : ℕ) : ℚ) := by exact_mod_cast show 0 < s - k by omega
      have hratio2 : 10 * (N : ℚ) ^ 2 / ((s - k : ℕ) : ℚ) ≤ 10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hsN_pos (by exact_mod_cast show s - N ≤ s - k by omega)
      have hbd_fin : 2 * B ^ 2 * ((Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem)) -
          Fintype.card (Fin (r + r + 2) ↪ Vrem) : ℕ) : ℚ) /
          (Fintype.card ((Fin r ↪ Vrem) × (Fin r ↪ Vrem) × (Fin 2 ↪ Vrem)) : ℚ) ≤
          2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (hratio.trans hratio2) (by positivity)
      unfold embAvg at hprod_eq ⊢
      rw [hprod_eq] at hdiff
      exact hdiff.trans hbd_fin
    · simp only [hσ, ↓reduceIte, zero_mul, sub_zero]
      unfold embAvg
      simp only [Finset.sum_const_zero, zero_div, abs_zero]
      positivity
  unfold embAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard_k, div_le_iff₀ hcard_k]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun Φ _ => hpt Φ).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]))

theorem sound_sos_rank1 (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ) (B : ℚ) (hv : ∀ c, |v c| ≤ B)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    -(2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ))) ≤ evalSosRank1 k r σ v G := by
  classical
  have hbd := sq_prod_c0_bound k r N hrN hkN σ v B hv hVN G
  have hsq_nn : 0 ≤ embAvg (Fin k) V (fun Φ =>
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
          (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) := by
    unfold embAvg
    refine div_nonneg (Finset.sum_nonneg fun Φ _ => ?_) (Nat.cast_nonneg _)
    refine mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
  unfold evalSosRank1 evalSosMat
  linarith [(abs_le.mp hbd).1]

theorem sound_sq_edge_lo (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ) (B : ℚ) (hv : ∀ c, |v c| ≤ B)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rho_lo : ℚ) (hrho0 : 0 ≤ rho_lo) (hrho1 : rho_lo ≤ 1)
    (hrho : rho_lo * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) ≤
      2 * ((edgesOn G Finset.univ).card : ℚ)) :
    -(B ^ 2 * (44 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ))) ≤ evalSqEdgeRank1 k r σ v rho_lo 1 G := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0)
  let s := Fintype.card V
  let w_edge : (Φ : Fin k ↪ V) → (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) → ℚ :=
    fun _ e => if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0
  have hw_bd : ∀ Φ e, |w_edge Φ e| ≤ 1 := fun _ _ => by dsimp [w_edge]; split_ifs <;> norm_num
  have hc2 := sq_prod_c2_bound k r N hrN hkN σ v B hv w_edge hw_bd hVN G
  have hc0 := sq_prod_c0_bound k r N hrN hkN σ v B hv hVN G
  have hsum_nn : ∀ Φ : Fin k ↪ V,
      (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
        (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 ≤ B ^ 2 := by
    intro Φ
    have hab : |embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
        (fun A => v (codeOfEmb G (joinEmb Φ A)))| ≤ B := by
      unfold embAvg
      have hpos : (0 : ℚ) < (Fintype.card (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℚ) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast descFactorial_pos (by omega : r ≤ s - k)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ A, v (codeOfEmb G (joinEmb Φ A))|
          ≤ ∑ A, |v (codeOfEmb G (joinEmb Φ A))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _A, B := Finset.sum_le_sum fun A _ => hv _
        _ = B * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hsq := sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
    exact hsq
  have hprod_lo : -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ) - rho_lo)) := by
    unfold embAvg
    have hcard_pos : (0 : ℚ) < (Fintype.card (Fin k ↪ V) : ℚ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact_mod_cast descFactorial_pos (by omega : k ≤ s)
    rw [le_div_iff₀ hcard_pos]
    calc -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) * (Fintype.card (Fin k ↪ V) : ℚ)
        = ∑ _Φ : Fin k ↪ V, -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ Φ : Fin k ↪ V, (if G.comap Φ = σ then (1 : ℚ) else 0) *
            (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
              (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
            (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ) - rho_lo) := by
          refine Finset.sum_le_sum fun Φ _ => ?_
          let R := Finset.univ.image Φ
          have hR : R.card = k := by rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
          have hlo := edge_rem_avg_lo G R (by omega) rho_lo hrho
          rw [hR] at hlo
          have hsk_pos : (0 : ℚ) < ((s - k : ℕ) : ℚ) := by exact_mod_cast show 0 < s - k by omega
          have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
          have h4k : 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := by
            have h1 : 4 * (k : ℚ) ≤ 4 * (N : ℚ) := by exact_mod_cast Nat.mul_le_mul_left 4 hkN
            have h2 : ((s - N : ℕ) : ℚ) ≤ ((s - k : ℕ) : ℚ) := by exact_mod_cast show s - N ≤ s - k by omega
            calc 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - k : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_right h1 hsk_pos.le
              _ ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (by positivity) hsN_pos h2
          have hc_nn : 0 ≤ (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 :=
            mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
          have hc_le : (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 ≤ B ^ 2 := by
            by_cases hσ : G.comap Φ = σ
            · simp only [hσ, ↓reduceIte, one_mul]; exact hsum_nn Φ
            · simp only [hσ, ↓reduceIte, zero_mul]; exact sq_nonneg B
          have hdiff : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
              embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) - rho_lo := by linarith
          have hε : 0 ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := div_nonneg (by positivity) hsN_pos.le
          have h1 : 0 ≤ ((if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) *
              ((embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) - rho_lo) + 4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
            mul_nonneg hc_nn (by linarith)
          have h2 : 0 ≤ (B ^ 2 - (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) *
              (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
            mul_nonneg (sub_nonneg.mpr hc_le) hε
          change -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
            (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
              (embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) - rho_lo)
          linarith
  have hprod_split : embAvg (Fin k) V (fun Φ =>
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
          (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
        (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ) - rho_lo)) =
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ)) -
      rho_lo * embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) := by
    unfold embAvg
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div, ← Finset.sum_mul]
    ring
  have hN_le_N2 : (N : ℚ) ≤ (N : ℚ) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have : (1 : ℚ) ≤ N := by exact_mod_cast hNpos
      nlinarith
  have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
  have herr_cmp : 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
      B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
      B ^ 2 * (44 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    have h4N : 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) ≤ 4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right (by linarith) hsN_pos.le
    have hB4 : B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
        B ^ 2 * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left h4N (sq_nonneg B)
    calc 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))
        ≤ 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          B ^ 2 * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by linarith
      _ = B ^ 2 * (44 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by ring
  have hw_eq : ∀ ψ : Fin (k + r + r + 2) ↪ V,
      w_edge (embTake k (k + r + r + 2) (by omega) ψ) (tail2Rem k r ψ) =
        (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0) := by
    intro ψ; dsimp only [w_edge, tail2Rem]; rfl
  simp_rw [hw_eq] at hc2
  unfold evalSqEdgeRank1 evalSqEdgeMat
  dsimp only
  rw [one_mul]
  have h2_lo := (abs_le.mp hc2).1
  have h0_hi := (abs_le.mp hc0).2
  have hrho_mul : rho_lo * embAvg (Fin (k + r + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ)) *
           v (codeOfEmb G (embRight k r 0 ψ)))) ≤
      rho_lo * embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) +
        2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    have hle := mul_le_mul_of_nonneg_left h0_hi hrho0
    nlinarith [mul_le_mul_of_nonneg_right hrho1 (show 0 ≤ 2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) by positivity)]
  linarith [hprod_lo, hprod_split, h2_lo, hrho_mul, herr_cmp]

theorem sound_sq_edge_hi (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (v : ℕ → ℚ) (B : ℚ) (hv : ∀ c, |v c| ≤ B)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rho_hi : ℚ) (hrho0 : 0 ≤ rho_hi) (hrho1 : rho_hi ≤ 1)
    (hrho : 2 * ((edgesOn G Finset.univ).card : ℚ) ≤
      rho_hi * ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))) :
    -(B ^ 2 * (44 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ))) ≤ evalSqEdgeRank1 k r σ v rho_hi (-1) G := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0)
  let s := Fintype.card V
  let w_edge : (Φ : Fin k ↪ V) → (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) → ℚ :=
    fun _ e => if G.Adj (e 0).1 (e 1).1 then (1 : ℚ) else 0
  have hw_bd : ∀ Φ e, |w_edge Φ e| ≤ 1 := fun _ _ => by dsimp [w_edge]; split_ifs <;> norm_num
  have hc2 := sq_prod_c2_bound k r N hrN hkN σ v B hv w_edge hw_bd hVN G
  have hc0 := sq_prod_c0_bound k r N hrN hkN σ v B hv hVN G
  have hsum_nn : ∀ Φ : Fin k ↪ V,
      (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
        (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 ≤ B ^ 2 := by
    intro Φ
    have hab : |embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
        (fun A => v (codeOfEmb G (joinEmb Φ A)))| ≤ B := by
      unfold embAvg
      have hpos : (0 : ℚ) < (Fintype.card (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℚ) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast descFactorial_pos (by omega : r ≤ s - k)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ A, v (codeOfEmb G (joinEmb Φ A))|
          ≤ ∑ A, |v (codeOfEmb G (joinEmb Φ A))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _A, B := Finset.sum_le_sum fun A _ => hv _
        _ = B * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
  have hprod_lo : -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          (rho_hi - embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ))) := by
    unfold embAvg
    have hcard_pos : (0 : ℚ) < (Fintype.card (Fin k ↪ V) : ℚ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact_mod_cast descFactorial_pos (by omega : k ≤ s)
    rw [le_div_iff₀ hcard_pos]
    calc -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) * (Fintype.card (Fin k ↪ V) : ℚ)
        = ∑ _Φ : Fin k ↪ V, -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ Φ : Fin k ↪ V, (if G.comap Φ = σ then (1 : ℚ) else 0) *
            (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
              (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
            (rho_hi - embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ)) := by
          refine Finset.sum_le_sum fun Φ _ => ?_
          let R := Finset.univ.image Φ
          have hR : R.card = k := by rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
          have hhi := edge_rem_avg_hi G R (by omega) rho_hi hrho0 hrho1 hrho
          rw [hR] at hhi
          have hsk_pos : (0 : ℚ) < ((s - k : ℕ) : ℚ) := by exact_mod_cast show 0 < s - k by omega
          have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
          have h4k : 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := by
            have h1 : 4 * (k : ℚ) ≤ 4 * (N : ℚ) := by exact_mod_cast Nat.mul_le_mul_left 4 hkN
            have h2 : ((s - N : ℕ) : ℚ) ≤ ((s - k : ℕ) : ℚ) := by exact_mod_cast show s - N ≤ s - k by omega
            calc 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - k : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_right h1 hsk_pos.le
              _ ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (by positivity) hsN_pos h2
          have hc_nn : 0 ≤ (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 :=
            mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
          have hc_le : (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 ≤ B ^ 2 := by
            by_cases hσ : G.comap Φ = σ
            · simp only [hσ, ↓reduceIte, one_mul]; exact hsum_nn Φ
            · simp only [hσ, ↓reduceIte, zero_mul]; exact sq_nonneg B
          have hdiff : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
              rho_hi - embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) := by linarith
          have hε : 0 ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := div_nonneg (by positivity) hsN_pos.le
          have h1 : 0 ≤ ((if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) *
              ((rho_hi - embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ)) + 4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
            mul_nonneg hc_nn (by linarith)
          have h2 : 0 ≤ (B ^ 2 - (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) *
              (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
            mul_nonneg (sub_nonneg.mpr hc_le) hε
          change -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
            (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
              (rho_hi - embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ))
          linarith
  have hprod_split : embAvg (Fin k) V (fun Φ =>
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
          (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
        (rho_hi - embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ))) =
      rho_hi * embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) -
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ)) := by
    unfold embAvg
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div, ← Finset.sum_mul]
    ring
  have hN_le_N2 : (N : ℚ) ≤ (N : ℚ) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have : (1 : ℚ) ≤ N := by exact_mod_cast hNpos
      nlinarith
  have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
  have herr_cmp : 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
      B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
      B ^ 2 * (44 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    have h4N : 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) ≤ 4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right (by linarith) hsN_pos.le
    have hB4 : B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
        B ^ 2 * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left h4N (sq_nonneg B)
    calc 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))
        ≤ 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          B ^ 2 * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by linarith
      _ = B ^ 2 * (44 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by ring
  have hw_eq : ∀ ψ : Fin (k + r + r + 2) ↪ V,
      w_edge (embTake k (k + r + r + 2) (by omega) ψ) (tail2Rem k r ψ) =
        (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then (1 : ℚ) else 0) := by
    intro ψ; dsimp only [w_edge, tail2Rem]; rfl
  simp_rw [hw_eq] at hc2
  unfold evalSqEdgeRank1 evalSqEdgeMat
  dsimp only
  have h2_hi := (abs_le.mp hc2).2
  have h0_lo := (abs_le.mp hc0).1
  have hrho_mul : rho_hi * embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) -
        2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) ≤
      rho_hi * embAvg (Fin (k + r + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ)) *
           v (codeOfEmb G (embRight k r 0 ψ)))) := by
    have hle := mul_le_mul_of_nonneg_left h0_lo hrho0
    nlinarith [mul_le_mul_of_nonneg_right hrho1 (show 0 ≤ 2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) by positivity)]
  linarith [hprod_lo, hprod_split, h2_hi, hrho_mul, herr_cmp]

theorem sound_sq_cut (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (v q_pat : ℕ → ℚ) (B : ℚ)
    (hv : ∀ c, |v c| ≤ B) (hq : ∀ p, -1 ≤ q_pat p ∧ q_pat p ≤ 1)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : t * ((Fintype.card V : ℚ) ^ 2) ≤ 2 * (minBipDelOn G Finset.univ : ℚ)) :
    -(B ^ 2 * (44 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ))) ≤
      evalSqCutRank1 k r σ v q_pat t G := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg (v 0)).trans (hv 0)
  let s := Fintype.card V
  let w_edge : (Φ : Fin k ↪ V) → (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) → ℚ :=
    fun Φ e => if G.Adj (e 0).1 (e 1).1 then
      (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0
  have hw_bd : ∀ Φ e, |w_edge Φ e| ≤ 1 := fun Φ e => by
    dsimp [w_edge]
    split_ifs
    · have hq1 := abs_le.mpr (hq (patMask G Φ (e 0).1))
      have hq2 := abs_le.mpr (hq (patMask G Φ (e 1).1))
      have hmul : |q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ hq1 (abs_nonneg _) hq2
      have h12 := abs_le.mp hmul
      rw [abs_le]; constructor <;> linarith
    · norm_num
  have hc2 := sq_prod_c2_bound k r N hrN hkN σ v B hv w_edge hw_bd hVN G
  have hc0 := sq_prod_c0_bound k r N hrN hkN σ v B hv hVN G
  have hsum_nn : ∀ Φ : Fin k ↪ V,
      (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
        (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 ≤ B ^ 2 := by
    intro Φ
    have hab : |embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
        (fun A => v (codeOfEmb G (joinEmb Φ A)))| ≤ B := by
      unfold embAvg
      have hpos : (0 : ℚ) < (Fintype.card (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℚ) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_coe, Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast descFactorial_pos (by omega : r ≤ s - k)
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      calc |∑ A, v (codeOfEmb G (joinEmb Φ A))|
          ≤ ∑ A, |v (codeOfEmb G (joinEmb Φ A))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _A, B := Finset.sum_le_sum fun A _ => hv _
        _ = B * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
  have hprod_lo : -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ) - t)) := by
    unfold embAvg
    have hcard_pos : (0 : ℚ) < (Fintype.card (Fin k ↪ V) : ℚ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact_mod_cast descFactorial_pos (by omega : k ≤ s)
    rw [le_div_iff₀ hcard_pos]
    calc -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) * (Fintype.card (Fin k ↪ V) : ℚ)
        = ∑ _Φ : Fin k ↪ V, -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ Φ : Fin k ↪ V, (if G.comap Φ = σ then (1 : ℚ) else 0) *
            (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
              (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
            (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ) - t) := by
          refine Finset.sum_le_sum fun Φ _ => ?_
          let R := Finset.univ.image Φ
          have hR : R.card = k := by rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
          have hlo := cut_rem_avg_lo G R (by omega) (fun u => q_pat (patMask G Φ u))
            (fun u _ => hq _) t ht
          rw [hR] at hlo
          have hsk_pos : (0 : ℚ) < ((s - k : ℕ) : ℚ) := by exact_mod_cast show 0 < s - k by omega
          have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
          have h4k : 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := by
            have h1 : 4 * (k : ℚ) ≤ 4 * (N : ℚ) := by exact_mod_cast Nat.mul_le_mul_left 4 hkN
            have h2 : ((s - N : ℕ) : ℚ) ≤ ((s - k : ℕ) : ℚ) := by exact_mod_cast show s - N ≤ s - k by omega
            calc 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - k : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_right h1 hsk_pos.le
              _ ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (by positivity) hsN_pos h2
          have hc_nn : 0 ≤ (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 :=
            mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
          have hc_le : (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 ≤ B ^ 2 := by
            by_cases hσ : G.comap Φ = σ
            · simp only [hσ, ↓reduceIte, one_mul]; exact hsum_nn Φ
            · simp only [hσ, ↓reduceIte, zero_mul]; exact sq_nonneg B
          have hdiff : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
              embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) - t := by linarith
          have hε : 0 ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := div_nonneg (by positivity) hsN_pos.le
          have h1 : 0 ≤ ((if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) *
              ((embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) - t) + 4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
            mul_nonneg hc_nn (by linarith)
          have h2 : 0 ≤ (B ^ 2 - (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) *
              (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) :=
            mul_nonneg (sub_nonneg.mpr hc_le) hε
          change -(B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))) ≤
            (if G.comap Φ = σ then (1 : ℚ) else 0) *
              (embAvg (Fin r) {x : V // x ∉ R} (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
              (embAvg (Fin 2) {x : V // x ∉ R} (w_edge Φ) - t)
          linarith
  have hprod_split : embAvg (Fin k) V (fun Φ =>
      (if G.comap Φ = σ then (1 : ℚ) else 0) *
        (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
          (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
        (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ) - t)) =
      embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2 *
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (w_edge Φ)) -
      t * embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) := by
    unfold embAvg
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div, ← Finset.sum_mul]
    ring
  have hN_le_N2 : (N : ℚ) ≤ (N : ℚ) ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have : (1 : ℚ) ≤ N := by exact_mod_cast hNpos
      nlinarith
  have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
  have herr_cmp : 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
      B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
      B ^ 2 * (44 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    have h4N : 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) ≤ 4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right (by linarith) hsN_pos.le
    have hB4 : B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
        B ^ 2 * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) :=
      mul_le_mul_of_nonneg_left h4N (sq_nonneg B)
    calc 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          B ^ 2 * (4 * (N : ℚ) / ((s - N : ℕ) : ℚ))
        ≤ 4 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          B ^ 2 * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by linarith
      _ = B ^ 2 * (44 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by ring
  have hw_eq : ∀ ψ : Fin (k + r + r + 2) ↪ V,
      w_edge (embTake k (k + r + r + 2) (by omega) ψ) (tail2Rem k r ψ) =
        (if G.Adj (ψ ⟨k + r + r, by omega⟩) (ψ ⟨k + r + r + 1, by omega⟩) then
          (1 + q_pat (patMask G (embTake k (k + r + r + 2) (by omega) ψ) (ψ ⟨k + r + r, by omega⟩)) *
            q_pat (patMask G (embTake k (k + r + r + 2) (by omega) ψ) (ψ ⟨k + r + r + 1, by omega⟩))) / 2 else 0) := by
    intro ψ; dsimp only [w_edge, tail2Rem]; rfl
  simp_rw [hw_eq] at hc2
  unfold evalSqCutRank1 evalSqCutMat
  dsimp only
  have h2_lo := (abs_le.mp hc2).1
  have h0_hi := (abs_le.mp hc0).2
  have ht_mul : t * embAvg (Fin (k + r + r)) V (fun ψ =>
        (if G.comap (embTake k (k + r + r) (by omega) ψ) = σ then (1 : ℚ) else 0) *
          (v (codeOfEmb G (embTake (k + r) (k + r + r) (by omega) ψ)) *
           v (codeOfEmb G (embRight k r 0 ψ)))) ≤
      t * embAvg (Fin k) V (fun Φ =>
        (if G.comap Φ = σ then (1 : ℚ) else 0) *
          (embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
            (fun A => v (codeOfEmb G (joinEmb Φ A)))) ^ 2) +
        2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
    have hle := mul_le_mul_of_nonneg_left h0_hi ht0
    nlinarith [mul_le_mul_of_nonneg_right ht1 (show 0 ≤ 2 * B ^ 2 * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) by positivity)]
  linarith [hprod_lo, hprod_split, h2_lo, ht_mul, herr_cmp]

theorem sound_lin_cut (k r N : ℕ) (hrN : r ≤ N) (hkN : k ≤ N)
    (σ : SimpleGraph (Fin k)) (f q_pat : ℕ → ℚ) (F_max : ℚ)
    (hf0 : ∀ c, 0 ≤ f c) (hfB : ∀ c, f c ≤ F_max)
    (hq : ∀ p, -1 ≤ q_pat p ∧ q_pat p ≤ 1)
    {V : Type*} [Fintype V] [DecidableEq V] (hVN : 3 * N + 4 ≤ Fintype.card V - N)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : t * ((Fintype.card V : ℚ) ^ 2) ≤ 2 * (minBipDelOn G Finset.univ : ℚ)) :
    -(F_max * (24 * (N : ℚ) ^ 2 / ((Fintype.card V - N : ℕ) : ℚ))) ≤
      evalLinCut k r σ f q_pat t G := by
  classical
  have hF0 : 0 ≤ F_max := (hf0 0).trans (hfB 0)
  let s := Fintype.card V
  have hcard_k : (0 : ℚ) < (Fintype.card (Fin k ↪ V) : ℚ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    exact_mod_cast descFactorial_pos (by omega : k ≤ s)
  let hc1 : k + r + 2 = k + (r + 2) := by ring
  let c1 : Fin (k + r + 2) ↪ Fin (k + (r + 2)) := finCastEmb hc1
  have hpt : ∀ Φ : Fin k ↪ V,
      -(F_max * (24 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ))) ≤
        embAvg (Fin (r + 2)) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
          let Φ' := embTake k (k + r + 2) (by omega) (c1.trans (joinEmb Φ η))
          let u := (c1.trans (joinEmb Φ η)) (⟨k + r, by omega⟩ : Fin (k + r + 2))
          let v := (c1.trans (joinEmb Φ η)) (⟨k + r + 1, by omega⟩ : Fin (k + r + 2))
          (if G.comap Φ' = σ then (1 : ℚ) else 0) *
            f (codeOfEmb G (embTake (k + r) (k + r + 2) (by omega) (c1.trans (joinEmb Φ η)))) *
            (if G.Adj u v then (1 + q_pat (patMask G Φ' u) * q_pat (patMask G Φ' v)) / 2 else 0)) -
        t * embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ} (fun η =>
          (if G.comap (embTake k (k + r) (by omega) (joinEmb Φ η)) = σ then (1 : ℚ) else 0) *
            f (codeOfEmb G (joinEmb Φ η))) := by
    intro Φ
    dsimp only
    have hVrem : Fintype.card {x : V // x ∉ Finset.univ.image Φ} = s - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_image_of_injective _ Φ.injective, Finset.card_univ, Fintype.card_fin]
    have htake_k2 : ∀ η : Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ},
        embTake k (k + r + 2) (by omega) (c1.trans (joinEmb Φ η)) = Φ := by
      intro η; ext i
      simp only [embTake_apply, Function.Embedding.trans_apply]
      have hlt : (c1 ⟨i.1, by omega⟩).1 < k := i.isLt
      rw [joinEmb_apply_lt Φ η _ hlt]
      rfl
    have htake_kr : ∀ η : Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ},
        embTake (k + r) (k + r + 2) (by omega) (c1.trans (joinEmb Φ η)) =
          joinEmb Φ (embTake r (r + 2) (by omega) η) := by
      intro η; ext i
      simp only [embTake_apply, Function.Embedding.trans_apply]
      by_cases hi : i.1 < k
      · have hlt : (c1 ⟨i.1, by omega⟩).1 < k := hi
        rw [joinEmb_apply_lt Φ η _ hlt, joinEmb_apply_lt Φ _ i hi]; rfl
      · have hge : ¬ (c1 ⟨i.1, by omega⟩).1 < k := hi
        rw [joinEmb_apply_ge Φ η _ hge, joinEmb_apply_ge Φ _ i hi]; rfl
    have htake_k1 : ∀ η : Fin r ↪ {x : V // x ∉ Finset.univ.image Φ},
        embTake k (k + r) (by omega) (joinEmb Φ η) = Φ := by
      intro η; ext i; simp [i.isLt]
    have hu_eq : ∀ η : Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ},
        (c1.trans (joinEmb Φ η)) (⟨k + r, by omega⟩ : Fin (k + r + 2)) = (embTail2 r η 0).1 := by
      intro η
      rw [Function.Embedding.trans_apply]
      have hnot : ¬ (c1 ⟨k + r, by omega⟩).1 < k := by dsimp [c1]; omega
      rw [joinEmb_apply_ge Φ η _ hnot]
      exact congrArg (fun j => (η j).1) (Fin.ext (by dsimp [c1]; omega))
    have hv_eq : ∀ η : Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ},
        (c1.trans (joinEmb Φ η)) (⟨k + r + 1, by omega⟩ : Fin (k + r + 2)) = (embTail2 r η 1).1 := by
      intro η
      rw [Function.Embedding.trans_apply]
      have hnot : ¬ (c1 ⟨k + r + 1, by omega⟩).1 < k := by dsimp [c1]; omega
      rw [joinEmb_apply_ge Φ η _ hnot]
      exact congrArg (fun j => (η j).1) (Fin.ext (by dsimp [c1]; omega))
    simp_rw [htake_k2, htake_kr, htake_k1, hu_eq, hv_eq]
    by_cases hσ : G.comap Φ = σ
    · simp only [hσ, ↓reduceIte, one_mul]
      let ι : (Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ}) ↪
          (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) × (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) :=
        { toFun := fun η => (embTake r (r + 2) (by omega) η, embTail2 r η)
          inj' := fun η₁ η₂ h => by
            ext i
            by_cases hi : i.1 < r
            · exact congrArg Subtype.val (congrArg (fun p => p.1 ⟨i.1, hi⟩) h)
            · have h2 := congrArg (fun p => p.2 ⟨i.1 - r, by have := i.isLt; omega⟩) h
              dsimp only [embTail2_apply] at h2
              have : r + (i.1 - r) = i.1 := by omega
              rw [show η₁ i = η₁ ⟨r + (i.1 - r), by omega⟩ from congrArg η₁ (Fin.ext this.symm),
                show η₂ i = η₂ ⟨r + (i.1 - r), by omega⟩ from congrArg η₂ (Fin.ext this.symm)]
              exact congrArg Subtype.val h2 }
      let a : (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) × (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}) → ℚ :=
        fun p => f (codeOfEmb G (joinEmb Φ p.1)) *
          (if G.Adj (p.2 0).1 (p.2 1).1 then
            (1 + q_pat (patMask G Φ (p.2 0).1) * q_pat (patMask G Φ (p.2 1).1)) / 2 else 0)
      have ha_bd : ∀ p, |a p| ≤ F_max := fun p => by
        dsimp only [a]
        rw [abs_mul]
        have hf1 : |f (codeOfEmb G (joinEmb Φ p.1))| ≤ F_max := by
          rw [abs_of_nonneg (hf0 _)]; exact hfB _
        have hw1 : |(if G.Adj (p.2 0).1 (p.2 1).1 then
            (1 + q_pat (patMask G Φ (p.2 0).1) * q_pat (patMask G Φ (p.2 1).1)) / 2 else 0)| ≤ 1 := by
          split_ifs
          · have hq1 := abs_le.mpr (hq (patMask G Φ (p.2 0).1))
            have hq2 := abs_le.mpr (hq (patMask G Φ (p.2 1).1))
            have hmul : |q_pat (patMask G Φ (p.2 0).1) * q_pat (patMask G Φ (p.2 1).1)| ≤ 1 := by
              rw [abs_mul]; exact mul_le_one₀ hq1 (abs_nonneg _) hq2
            have := abs_le.mp hmul
            rw [abs_le]; constructor <;> linarith
          · norm_num
        calc |f (codeOfEmb G (joinEmb Φ p.1))| * _ ≤ F_max * 1 :=
              mul_le_mul hf1 hw1 (abs_nonneg _) hF0
          _ = F_max := mul_one _
      have hDpos : 0 < Fintype.card (Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ}) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem]
        exact descFactorial_pos (by omega)
      have hdiff := disj_prod_avg_diff ι a F_max ha_bd hDpos
      have hprod_eq : (∑ p : (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) × (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}), a p) /
          (Fintype.card ((Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) × (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ})) : ℚ) =
          embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ} (fun A => f (codeOfEmb G (joinEmb Φ A))) *
            embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e =>
              if G.Adj (e 0).1 (e 1).1 then (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) := by
        unfold embAvg
        rw [Fintype.sum_prod_type, Fintype.card_prod]
        push_cast
        have hsum : ∑ A : Fin r ↪ {x : V // x ∉ Finset.univ.image Φ},
              ∑ e : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}, a (A, e) =
            (∑ A : Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}, f (codeOfEmb G (joinEmb Φ A))) *
              (∑ e : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}, if G.Adj (e 0).1 (e 1).1 then
                (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) := by
          have h1 : ∀ A : Fin r ↪ {x : V // x ∉ Finset.univ.image Φ},
              ∑ e : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ}, a (A, e) =
              f (codeOfEmb G (joinEmb Φ A)) * ∑ e : Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ},
                if G.Adj (e 0).1 (e 1).1 then
                  (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0 :=
            fun A => by dsimp [a]; rw [← Finset.mul_sum]
          simp_rw [h1, ← Finset.sum_mul]
        rw [hsum]; field_simp
      have hcard_D : Fintype.card (Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ}) =
          (s - k).descFactorial (r + 2) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem]
      have hcard_P : Fintype.card ((Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) ×
          (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ})) =
          (s - k).descFactorial r * (s - k).descFactorial 2 := by
        rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_fin, hVrem]
      have hratio := descFactorial_ratio_lin_bound (n := s - k) (r := r) (N := N) hrN (by omega)
      rw [← hcard_D, ← hcard_P] at hratio
      have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
      have hsk_pos : (0 : ℚ) < ((s - k : ℕ) : ℚ) := by exact_mod_cast show 0 < s - k by omega
      have hratio2 : 10 * (N : ℚ) ^ 2 / ((s - k : ℕ) : ℚ) ≤ 10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (by positivity) hsN_pos (by exact_mod_cast show s - N ≤ s - k by omega)
      have hbd_fin : 2 * F_max * ((Fintype.card ((Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) ×
            (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ})) -
          Fintype.card (Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℕ) : ℚ) /
          (Fintype.card ((Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) ×
            (Fin 2 ↪ {x : V // x ∉ Finset.univ.image Φ})) : ℚ) ≤
          2 * F_max * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left (hratio.trans hratio2) (by positivity)
      have hdiff_lo : embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ} (fun A => f (codeOfEmb G (joinEmb Φ A))) *
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e => if G.Adj (e 0).1 (e 1).1 then
            (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) -
          2 * F_max * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) ≤
          embAvg (Fin (r + 2)) {x : V // x ∉ Finset.univ.image Φ}
            (fun η => f (codeOfEmb G (joinEmb Φ (embTake r (r + 2) (by omega) η))) *
              (if G.Adj (embTail2 r η 0).1 (embTail2 r η 1).1 then
                (1 + q_pat (patMask G Φ (embTail2 r η 0).1) * q_pat (patMask G Φ (embTail2 r η 1).1)) / 2 else 0)) := by
        have hdiff' := hdiff
        rw [hprod_eq] at hdiff'
        unfold embAvg at hdiff' ⊢
        have hsum_ι : ∑ η : Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ},
            f (codeOfEmb G (joinEmb Φ (embTake r (r + 2) (by omega) η))) *
              (if G.Adj (embTail2 r η 0).1 (embTail2 r η 1).1 then
                (1 + q_pat (patMask G Φ (embTail2 r η 0).1) * q_pat (patMask G Φ (embTail2 r η 1).1)) / 2 else 0) =
            ∑ η : Fin (r + 2) ↪ {x : V // x ∉ Finset.univ.image Φ}, a (ι η) := rfl
        rw [hsum_ι]
        linarith [(abs_le.mp hdiff').1]
      let R := Finset.univ.image Φ
      have hR : R.card = k := by rw [Finset.card_image_of_injective _ Φ.injective, Finset.card_fin]
      have hcut_lo := cut_rem_avg_lo G R (by omega) (fun u => q_pat (patMask G Φ u))
        (fun u _ => hq _) t ht
      rw [hR] at hcut_lo
      have h4k : 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) := by
        have h1 : 4 * (k : ℚ) ≤ 4 * (N : ℚ) := by exact_mod_cast Nat.mul_le_mul_left 4 hkN
        have h2 : ((s - N : ℕ) : ℚ) ≤ ((s - k : ℕ) : ℚ) := by exact_mod_cast show s - N ≤ s - k by omega
        calc 4 * (k : ℚ) / ((s - k : ℕ) : ℚ) ≤ 4 * (N : ℚ) / ((s - k : ℕ) : ℚ) :=
              div_le_div_of_nonneg_right h1 hsk_pos.le
          _ ≤ 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) :=
              div_le_div_of_nonneg_left (by positivity) hsN_pos h2
      have havg_f_nn : 0 ≤ embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
          (fun A => f (codeOfEmb G (joinEmb Φ A))) := by
        unfold embAvg; exact div_nonneg (Finset.sum_nonneg fun _ _ => hf0 _) (Nat.cast_nonneg _)
      have havg_f_le : embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ}
          (fun A => f (codeOfEmb G (joinEmb Φ A))) ≤ F_max := by
        unfold embAvg
        have hpos : (0 : ℚ) < (Fintype.card (Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}) : ℚ) := by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, hVrem]
          exact_mod_cast descFactorial_pos (by omega : r ≤ s - k)
        rw [div_le_iff₀ hpos]
        calc ∑ A : Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}, f (codeOfEmb G (joinEmb Φ A))
            ≤ ∑ _A : Fin r ↪ {x : V // x ∉ Finset.univ.image Φ}, F_max := Finset.sum_le_sum fun _ _ => hfB _
          _ = F_max * _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have hcut_diff : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
          embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e => if G.Adj (e 0).1 (e 1).1 then
            (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) - t := by
        exact (by linarith : -(4 * (N : ℚ) / ((s - N : ℕ) : ℚ)) ≤
          embAvg (Fin 2) {x : V // x ∉ R} (fun e => if G.Adj (e 0).1 (e 1).1 then
            (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) - t)
      have hN_le_N2 : (N : ℚ) ≤ (N : ℚ) ^ 2 := by
        rcases Nat.eq_zero_or_pos N with rfl | hNpos
        · simp
        · have : (1 : ℚ) ≤ N := by exact_mod_cast hNpos
          nlinarith
      have h4N : 4 * (N : ℚ) / ((s - N : ℕ) : ℚ) ≤ 4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (by linarith) hsN_pos.le
      have hmul_lo : -(F_max * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ))) ≤
          embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ} (fun A => f (codeOfEmb G (joinEmb Φ A))) *
            (embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e => if G.Adj (e 0).1 (e 1).1 then
              (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) - t) := by
        have hε : 0 ≤ 4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ) := div_nonneg (by positivity) hsN_pos.le
        have h1 : 0 ≤ embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ} (fun A => f (codeOfEmb G (joinEmb Φ A))) *
            ((embAvg (Fin 2) {x : V // x ∉ Finset.univ.image Φ} (fun e => if G.Adj (e 0).1 (e 1).1 then
              (1 + q_pat (patMask G Φ (e 0).1) * q_pat (patMask G Φ (e 1).1)) / 2 else 0) - t) +
              4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) :=
          mul_nonneg havg_f_nn (by linarith)
        have h2 : 0 ≤ (F_max - embAvg (Fin r) {x : V // x ∉ Finset.univ.image Φ} (fun A => f (codeOfEmb G (joinEmb Φ A)))) *
            (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) :=
          mul_nonneg (sub_nonneg.mpr havg_f_le) hε
        linarith
      rw [mul_sub, mul_comm _ t] at hmul_lo
      have herr_eq : 2 * F_max * (10 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) +
          F_max * (4 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) =
          F_max * (24 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by ring
      linarith [hdiff_lo, hmul_lo, herr_eq]
    · simp only [hσ, ↓reduceIte, zero_mul]
      unfold embAvg
      simp only [Finset.sum_const_zero, zero_div, mul_zero, sub_zero]
      have hsN_pos : (0 : ℚ) < ((s - N : ℕ) : ℚ) := by exact_mod_cast show 0 < s - N by omega
      have : 0 ≤ F_max * (24 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)) := by positivity
      linarith
  unfold evalLinCut
  dsimp only
  rw [embAvg_fin_cast hc1, embAvg_split_head k (r + 2) (by omega), embAvg_split_head k r (by omega)]
  unfold embAvg
  conv_rhs => rw [mul_div_assoc', Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib]
  rw [le_div_iff₀ hcard_k]
  exact (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring :
      -(F_max * (24 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ))) * (Fintype.card (Fin k ↪ V) : ℚ) =
      ∑ _Φ : Fin k ↪ V, -(F_max * (24 * (N : ℚ) ^ 2 / ((s - N : ℕ) : ℚ)))).trans_le
    (Finset.sum_le_sum fun Φ _ => hpt Φ)

end FlagSoundness

end Erdos23
