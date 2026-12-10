import Submission.SparseCase
import Submission.CoreSelect
import Submission.PreClean
import Submission.CompressionLaw
import Submission.CostBasic
import Submission.CostBridge

/-! # Closing the order induction, conditional on compression

The induction bounds the cost by `C * n * orderPhi n`. The sparse case uses the
increase in `orderPhi`; in the dense case the decrease in vertex count alone
pays for both preparing and compressing the core.
-/

namespace EG184

universe u

private theorem cost_le_square {V : Type u} [Fintype V] (G : SimpleGraph V) :
    cost G ≤ (Fintype.card V)^2 := by
  classical
  exact (Sep.cost_le_edges G).trans (SimpleGraph.card_edgeFinset_le_card_choose_two.trans
    (Nat.choose_le_pow _ 2))

/-- Replacing `K` by the palette saves at least `3*k/8` vertices, without rounding. -/
private theorem compressed_order {V : Type u} [Fintype V] [DecidableEq V]
    {P : SimpleGraph V} {K : Finset V} {k t q : ℕ} {col : V → Fin q}
    (ht : 100 ≤ t) (h : ReadyCore P K k t q col) :
    8 * Fintype.card (↥(Kᶜ : Finset V) ⊕ Fin q) + 3*k ≤ 8 * Fintype.card V := by
  have h16 : 16 ≤ t^24 := (by omega : 16 ≤ t).trans (Nat.le_pow (by decide))
  have hq : q * 16 ≤ 2*k := (Nat.mul_le_mul_left q h16).trans h.palette
  have hhalf := h.half
  have hcompl := K.card_compl_add_card
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  omega

/-- A size saving pays a linear fee. Monotonicity then transports the induction weight. -/
private theorem dense_budget {C D s n k : ℕ} (hC : 8*D ≤ C) (hdrop : 8*s + 3*k ≤ 8*n) :
    (C : ℝ)*s*orderPhi s + (D : ℝ)*k ≤ (C : ℝ)*n*orderPhi n := by
  have hpay : C*s + D*k ≤ C*n := by
    apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
    calc
      8 * (C*s + D*k) = C*(8*s) + (8*D)*k := by ring
      _ ≤ C*(8*s) + C*k := Nat.add_le_add_left (Nat.mul_le_mul_right k hC) _
      _ = C*(8*s + k) := (Nat.mul_add ..).symm
      _ ≤ C*(8*n) := Nat.mul_le_mul_left C (by omega)
      _ = 8*(C*n) := by ring
  have hpay' : (C : ℝ)*s + (D : ℝ)*k ≤ (C : ℝ)*n := by exact_mod_cast hpay
  have hphi := (orderPhi_bounds n).1
  calc
    _ ≤ (C : ℝ)*s*orderPhi n + (D : ℝ)*k*orderPhi n := add_le_add
      (mul_le_mul_of_nonneg_left (orderPhi_mono (by omega : s ≤ n)) (by positivity))
      (le_mul_of_one_le_right (by positivity) hphi)
    _ = ((C : ℝ)*s + (D : ℝ)*k)*orderPhi n := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hpay' (zero_le_one.trans hphi)

/-- A bipartite cost bound and a compression kernel suffice for a uniform linear
cost bound on all finite graphs in the same universe. -/
theorem linear_cost_of_compress (B Nmin K0 : ℕ) (law : BipCostLaw.{u})
    (kernel : CompressionLaw.{u} B K0 Nmin) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (cost G : ℝ) ≤ c * Fintype.card V := by
  classical
  obtain ⟨Nsel, hselect⟩ := select_core.{u} (max K0 100) Nmin
  obtain ⟨Nscale, hscale⟩ := eventually_scale_pow 8
  let N := max Nsel Nscale
  let A : ℕ := 200 ^ 1024
  let D := 2*A + 20 + B
  let C := max (N+1) (8*D)
  have hNC : N+1 ≤ C := le_max_left ..
  have hDC : 8*D ≤ C := le_max_right ..
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have bound (n : ℕ) : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → (cost G : ℝ) ≤ (C : ℝ)*n*orderPhi n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G hn
      subst n
      -- Before either threshold, the singleton-edge partition suffices (also at order zero).
      by_cases hsmall : Fintype.card V < N
      · have hle : (Fintype.card V : ℝ) ≤ C := by exact_mod_cast (by omega : Fintype.card V ≤ C)
        calc
          (cost G : ℝ) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast cost_le_square G
          _ ≤ (C : ℝ) * Fintype.card V := by rw [pow_two]; gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) (orderPhi_bounds _).1
      have hn : N ≤ Fintype.card V := Nat.le_of_not_gt hsmall
      by_cases hs : G.edgeFinset.card * orderScale (Fintype.card V)^8 ≤ (Fintype.card V)^2
      · apply sparse_case G C hC (hscale _ ((le_max_right Nsel Nscale).trans hn)) hs
        intro W _ _ J hJ
        exact ih _ hJ J rfl
      -- The enlarged selector exponent supplies both the kernel and the cleaning threshold.
      have hd : (Fintype.card V)^2 ≤ orderScale (Fintype.card V)^8 * G.edgeFinset.card := by
        rw [Nat.mul_comm]; exact (lt_of_not_ge hs).le
      obtain ⟨S, H, t, ht, hbudget, hsize, hcore, hH, hHc, hfront⟩ :=
        hselect G ((le_max_left Nsel Nscale).trans hn) hd
      have htpos : 0 < t := by omega
      have hbpos : 0 < 100*t := Nat.mul_pos (by decide) htpos
      have hK0 : Nmin + (100*t)^K0 ≤ S.card :=
        (Nat.add_le_add_left (Nat.pow_le_pow_right hbpos (le_max_left K0 100)) _).trans hbudget
      have h80 : t^80 ≤ S.card := calc
        t^80 ≤ (100*t)^80 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _
        _ ≤ (100*t)^max K0 100 := Nat.pow_le_pow_right hbpos ((by decide : 80 ≤ 100).trans
          (le_max_right K0 100))
        _ ≤ _ := (Nat.le_add_left _ Nmin).trans hbudget
      obtain ⟨P, K, q, col, _, _, hready, hpre⟩ := pre_clean law G S H A t ht h80 hcore hH hHc hfront
      obtain ⟨J, hcomp⟩ := kernel P K S.card t q col ht hK0 hsize hready
      let s := Fintype.card (↥(Kᶜ : Finset V) ⊕ Fin q)
      have hdrop : 8*s + 3*S.card ≤ 8 * Fintype.card V := compressed_order ht hready
      have hkpos : 0 < S.card := (Nat.pow_pos htpos).trans_le h80
      have hlt : s < Fintype.card V := by omega
      have hrec := ih s hlt J rfl
      have hfee : cost G ≤ cost J + D*S.card := calc
        cost G ≤ cost P + (2*A+20)*S.card := hpre
        _ ≤ (cost J + B*S.card) + (2*A+20)*S.card := Nat.add_le_add_right hcomp _
        _ = cost J + D*S.card := by rw [Nat.add_assoc, Nat.add_comm (B*S.card), ← Nat.add_mul]
      calc
        (cost G : ℝ) ≤ (cost J : ℝ) + (D : ℝ)*S.card := by exact_mod_cast hfee
        _ ≤ (C : ℝ)*s*orderPhi s + (D : ℝ)*S.card := add_le_add hrec le_rfl
        _ ≤ _ := dense_budget hDC hdrop
  refine ⟨2 * (C : ℝ), by linarith only [hC], ?_⟩
  intro V _ _ G
  calc
    (cost G : ℝ) ≤ (C : ℝ) * Fintype.card V * orderPhi (Fintype.card V) := bound _ G rfl
    _ ≤ (C : ℝ) * Fintype.card V * 2 := mul_le_mul_of_nonneg_left (orderPhi_bounds _).2 (by positivity)
    _ = _ := by ring

open Classical in
/-- The corresponding cycle-or-edge decomposition statement, with bounding function `n ↦ c * n`.
Like the cost bound, this theorem takes the compression law as a hypothesis. -/
theorem decomposition_bigO_of_compress (B Nmin K0 : ℕ) (law : BipCostLaw.{u})
    (kernel : CompressionLaw.{u} B K0 Nmin) :
    ∃ f : ℕ → ℝ, (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, CostBridge.CycleOrEdge H.coe) ∧
          SimpleGraph.IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨c, _, hc⟩ := linear_cost_of_compress B Nmin K0 law kernel
  refine ⟨fun n ↦ c * n, (Asymptotics.isBigO_refl _ _).const_mul_left c, ?_⟩
  intro V _ _ G
  obtain ⟨E, hE, hcost⟩ := exists_parts_cost G
  obtain ⟨D, hgood, hD, hcard⟩ := (exists_parts_card_le_iff G (cost G)).mp ⟨E, hE, hcost.le⟩
  exact ⟨D, hgood, hD, (Nat.cast_le.mpr hcard).trans (hc G)⟩

end EG184
