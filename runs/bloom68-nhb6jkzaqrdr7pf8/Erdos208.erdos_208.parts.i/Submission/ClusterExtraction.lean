import FormalConjecturesUtil
import Submission.SieveReduction
import Submission.LacunaryDichotomy
import Submission.VernierCaliper
import Submission.MultiscaleInduction

/-!
# Multiscale Cluster Extraction and Iterative Gap Thinning for Erdős Problem 208
-/

open Finset

namespace Erdos208

/-- Negating the weight vector negates all moments. -/
lemma moment_neg {α : Type*} (A : Finset α) (v n : α → ℤ) (n₀ : ℤ) (d : ℕ) :
    moment A (fun i => -v i) n n₀ d = -moment A v n n₀ d := by
  unfold moment
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => by ring

/-- Trivial upper bound on the `d`-th moment from diameter `B` and `ℓ¹` weight norm. -/
lemma abs_moment_le_sum_abs_mul_pow {α : Type*} (A : Finset α) (v n : α → ℤ) (n₀ B : ℤ) (d : ℕ)
    (hdist : ∀ i ∈ A, |n i - n₀| ≤ B) :
    |moment A v n n₀ d| ≤ (∑ i ∈ A, |v i|) * B ^ d := by
  unfold moment
  calc |∑ i ∈ A, v i * (n i - n₀) ^ d|
    _ ≤ ∑ i ∈ A, |v i * (n i - n₀) ^ d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ A, |v i| * B ^ d := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hdist i hi) d) (abs_nonneg _)
    _ = (∑ i ∈ A, |v i|) * B ^ d := by rw [← sum_mul]

/-- **Dyadic Pigeonhole Filter on an Arbitrary `Finset ℕ`**:
Given `S : Finset ℕ` and `w : ℕ → ℤ` with `1 ≤ w j ≤ W_max` for all `j ∈ S` (where `1 ≤ W_max`),
there exists a dyadic scale `W₀ = 2^k ∈ [1, W_max]` and a subset `S' ⊆ S` such that
`S.card ≤ (Nat.log 2 W_max + 1) * S'.card` and `W₀ ≤ w j ≤ 2 * W₀` for all `j ∈ S'`. -/
lemma exists_dyadic_filter (S : Finset ℕ) (W_max : ℕ) (w : ℕ → ℤ)
    (hW_max : 1 ≤ W_max) (hw : ∀ j ∈ S, 1 ≤ w j ∧ w j ≤ W_max) :
    ∃ (W₀ : ℤ) (S' : Finset ℕ),
      1 ≤ W₀ ∧ W₀ ≤ W_max ∧
      S' ⊆ S ∧
      S.card ≤ (Nat.log 2 W_max + 1) * S'.card ∧
      ∀ j ∈ S', W₀ ≤ w j ∧ w j ≤ 2 * W₀ := by
  let K := Nat.log 2 W_max + 1
  let F : ℕ → Finset ℕ := fun k => S.filter (fun j => (2 ^ k : ℤ) ≤ w j ∧ w j ≤ 2 * (2 ^ k : ℤ))
  have hsub : S ⊆ (range K).biUnion F := by
    intro j hj
    rw [mem_biUnion]
    have hj_b := hw j hj
    let p := (w j).toNat
    have hp_eq : (p : ℤ) = w j := Int.toNat_of_nonneg (by linarith)
    have hp1 : 1 ≤ p := by omega
    have hp2 : p ≤ W_max := by omega
    refine ⟨Nat.log 2 p, ?_, ?_⟩
    · rw [mem_range]
      have : Nat.log 2 p ≤ Nat.log 2 W_max := Nat.log_mono_right hp2
      omega
    · rw [mem_filter]
      refine ⟨hj, ?_, ?_⟩
      · have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
        have hle_z : ((2 ^ Nat.log 2 p : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hle
        rw [Nat.cast_pow, Nat.cast_ofNat, hp_eq] at hle_z
        exact hle_z
      · have hlt : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
        have hle : p ≤ 2 * 2 ^ Nat.log 2 p := by
          rw [pow_succ'] at hlt
          omega
        have hle_z : (p : ℤ) ≤ ((2 * 2 ^ Nat.log 2 p : ℕ) : ℤ) := by exact_mod_cast hle
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp_eq] at hle_z
        exact hle_z
  have hne : (range K).Nonempty := nonempty_range_iff.2 (by omega)
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range K) (fun k => (F k).card) hne
  have hk_le : k ≤ Nat.log 2 W_max := by
    rw [mem_range] at hk
    omega
  have hpow_le : 2 ^ k ≤ W_max :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hk_le) (Nat.pow_log_le_self 2 (by omega))
  refine ⟨(2 ^ k : ℤ), F k, ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · exact one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  · exact_mod_cast hpow_le
  · calc S.card
      _ ≤ ((range K).biUnion F).card := card_le_card hsub
      _ ≤ ∑ i ∈ range K, (F i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range K, (F k).card := sum_le_sum fun i hi => hmax i hi
      _ = K * (F k).card := by rw [sum_const, card_range, smul_eq_mul]
  · intro j hj
    exact (mem_filter.1 hj).2

/-- **Two-Stage Dyadic & Spacer Subsequence Extraction**:
Given `M_in` ordered intervals `[L j, R j]` with centers `n_c j ∈ [L j, R j]`, diameters
`R j - L j ∈ [1, D_max]`, and moments `w j ∈ [1, W_max]`, if
`2 * M * (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) ≤ M_in`, there exist dyadic scales
`D₀ ∈ [1, D_max]` and `W₀ ∈ [1, W_max]` and a strictly increasing index map `idx : ℕ → ℕ` such that
the first `M` selected blocks have diameter in `[D₀, 2 * D₀]`, moment in `[W₀, 2 * W₀]`, and
adjacent centers separated by at least `D₀` (`D₀ ≤ n_c (idx (i + 1)) - n_c (idx i)`). -/
lemma exists_dyadic_spacer_subsequence (M M_in D_max W_max : ℕ)
    (L R n_c w : ℕ → ℤ)
    (hD_max : 1 ≤ D_max) (hW_max : 1 ≤ W_max)
    (hM_in : 2 * M * (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) ≤ M_in)
    (hcenter : ∀ j < M_in, L j ≤ n_c j ∧ n_c j ≤ R j)
    (hdiam : ∀ j < M_in, 1 ≤ R j - L j ∧ R j - L j ≤ D_max)
    (hw : ∀ j < M_in, 1 ≤ w j ∧ w j ≤ W_max)
    (hord : ∀ j₁ j₂, j₁ < j₂ → j₂ < M_in → R j₁ ≤ L j₂) :
    ∃ (D₀ W₀ : ℤ) (idx : ℕ → ℕ),
      1 ≤ D₀ ∧ D₀ ≤ D_max ∧
      1 ≤ W₀ ∧ W₀ ≤ W_max ∧
      StrictMono idx ∧
      (∀ i < M, idx i < M_in) ∧
      (∀ i < M, D₀ ≤ R (idx i) - L (idx i) ∧ R (idx i) - L (idx i) ≤ 2 * D₀) ∧
      (∀ i < M, W₀ ≤ w (idx i) ∧ w (idx i) ≤ 2 * W₀) ∧
      (∀ i, i + 1 < M → D₀ ≤ n_c (idx (i + 1)) - n_c (idx i)) := by
  obtain ⟨D₀, S₁, hD₀_1, hD₀_max, hS₁_sub, hS₁_card, hS₁_diam⟩ :=
    exists_dyadic_filter (range M_in) D_max (fun j => R j - L j) hD_max
      (fun j hj => hdiam j (mem_range.1 hj))
  obtain ⟨W₀, S₂, hW₀_1, hW₀_max, hS₂_sub, hS₂_card, hS₂_w⟩ :=
    exists_dyadic_filter S₁ W_max w hW_max
      (fun j hj => hw j (mem_range.1 (hS₁_sub hj)))
  have h2M_le : 2 * M ≤ S₂.card := by
    have hcard_range : (range M_in).card = M_in := card_range M_in
    rw [hcard_range] at hS₁_card
    have hcomb : M_in ≤ (Nat.log 2 D_max + 1) * ((Nat.log 2 W_max + 1) * S₂.card) :=
      le_trans hS₁_card (Nat.mul_le_mul_left _ hS₂_card)
    have hmul_eq : 2 * M * (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) =
        (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) * (2 * M) := by ring
    have hcomb' : (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) * (2 * M) ≤
        (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) * S₂.card := by
      calc (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) * (2 * M)
        _ = 2 * M * (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) := by ring
        _ ≤ M_in := hM_in
        _ ≤ (Nat.log 2 D_max + 1) * ((Nat.log 2 W_max + 1) * S₂.card) := hcomb
        _ = (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) * S₂.card := by ring
    exact Nat.le_of_mul_le_mul_left hcomb' (by positivity)
  obtain ⟨idx₀, hmono₀, hmem₀⟩ := exists_strictMono_mem_of_le_card (2 * M) S₂ h2M_le
  let idx : ℕ → ℕ := fun i => idx₀ (2 * i)
  have hmono : StrictMono idx := fun a b hab => hmono₀ (by omega)
  have hmem_S₂ : ∀ i < M, idx i ∈ S₂ := fun i hi => hmem₀ (2 * i) (by omega)
  refine ⟨D₀, W₀, idx, hD₀_1, hD₀_max, hW₀_1, hW₀_max, hmono, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact mem_range.1 (hS₁_sub (hS₂_sub (hmem_S₂ i hi)))
  · intro i hi
    exact hS₁_diam (idx i) (hS₂_sub (hmem_S₂ i hi))
  · intro i hi
    exact hS₂_w (idx i) (hmem_S₂ i hi)
  · intro i hi
    let u := idx₀ (2 * i + 1)
    have hu_mem : u ∈ S₂ := hmem₀ (2 * i + 1) (by omega)
    have hu_diam : D₀ ≤ R u - L u := (hS₁_diam u (hS₂_sub hu_mem)).1
    have hlt1 : idx i < u := hmono₀ (by omega)
    have hlt2 : u < idx (i + 1) := hmono₀ (by omega)
    have hi1_lt : idx (i + 1) < M_in := mem_range.1 (hS₁_sub (hS₂_sub (hmem_S₂ (i + 1) hi)))
    have hu_lt : u < M_in := mem_range.1 (hS₁_sub (hS₂_sub hu_mem))
    have hord1 : R (idx i) ≤ L u := hord (idx i) u hlt1 hu_lt
    have hord2 : R u ≤ L (idx (i + 1)) := hord u (idx (i + 1)) hlt2 hi1_lt
    have hc1 : n_c (idx i) ≤ R (idx i) := (hcenter (idx i) (by omega)).2
    have hc2 : L (idx (i + 1)) ≤ n_c (idx (i + 1)) := (hcenter (idx (i + 1)) hi1_lt).1
    linarith

/-- **Level-`r` Multiscale Cluster Structure**:
Packages a cluster `(A, v)` supported in `S₀` inside interval `[L, R]` with center `n_c ∈ [L, R]`,
`ℓ¹` weight norm `≤ V_max`, vanishing moments `< r`, `r`-th moment `≥ M_min`, and linear-diameter
higher moment bounds `|moment d| ≤ C_mom d * moment r * (R - L)^(d - r)` for all `d ≥ r`. -/
structure IsCluster {α : Type*} (S₀ : Finset α) (n : α → ℤ)
    (r : ℕ) (V_max M_min : ℤ) (C_mom : ℕ → ℤ)
    (A : Finset α) (v : α → ℤ) (n_c L R : ℤ) : Prop where
  sub : A ⊆ S₀
  center_mem : L ≤ n_c ∧ n_c ≤ R
  pts_mem : ∀ i ∈ A, L ≤ n i ∧ n i ≤ R
  sum_abs_le : ∑ i ∈ A, |v i| ≤ V_max
  vanish : ∀ d < r, moment A v n n_c d = 0
  mom_r_ge : M_min ≤ moment A v n n_c r
  mom_gt_le : ∀ d ≥ r, |moment A v n n_c d| ≤ C_mom d * moment A v n n_c r * (R - L) ^ (d - r)

/-- **Base Case (`r = 1`) Two-Point Cluster Construction**:
Any two points `i₀, i₁ ∈ S₀` with `1 ≤ Δ₁ ≤ n i₁ - n i₀` form a level-`1` cluster
with `V_max = 2`, `M_min = Δ₁`, and `C_mom = fun _ => 1`. -/
lemma isCluster_pair {α : Type*} [DecidableEq α] (S₀ : Finset α) (n : α → ℤ)
    (i₀ i₁ : α) (Δ₁ : ℤ) (hΔ₁ : 1 ≤ Δ₁)
    (hi₀ : i₀ ∈ S₀) (hi₁ : i₁ ∈ S₀) (hgap : Δ₁ ≤ n i₁ - n i₀) :
    IsCluster S₀ n 1 2 Δ₁ (fun _ => 1)
      {i₀, i₁} (fun i => if i = i₁ then 1 else -1) (n i₀) (n i₀) (n i₁) := by
  have hne : i₀ ≠ i₁ := by
    intro heq
    rw [heq] at hgap
    linarith
  have hmom_d : ∀ d ≥ 1,
      moment {i₀, i₁} (fun i => if i = i₁ then 1 else -1) n (n i₀) d = (n i₁ - n i₀) ^ d := by
    intro d hd
    unfold moment
    rw [sum_pair hne]
    dsimp
    rw [if_neg hne, if_pos rfl, sub_self, zero_pow (by omega : d ≠ 0)]
    ring
  refine ⟨?_, ⟨le_rfl, by linarith⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> assumption
  · intro i hi
    rw [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> constructor <;> linarith
  · rw [sum_pair hne, if_neg hne, if_pos rfl]
    norm_num
  · intro d hd
    have hd0 : d = 0 := by omega
    subst hd0
    unfold moment
    rw [sum_pair hne]
    dsimp
    rw [if_neg hne, if_pos rfl]
    ring
  · rw [hmom_d 1 le_rfl, pow_one]
    exact hgap
  · intro d hd
    rw [hmom_d d hd, hmom_d 1 le_rfl, pow_one, one_mul,
      abs_of_nonneg (pow_nonneg (by linarith) d)]
    have hsplit : d = 1 + (d - 1) := by omega
    conv_lhs => rw [hsplit, pow_add, pow_one]

/-- **Inductive Cluster Extraction Step (`r - 1 ⟹ r`)**:
Combines `M_in` ordered level-`(r - 1)` clusters into a single level-`r` cluster inside
`[L 0, R (M_in - 1)]` with `M_min = M_prev * Δ_prev` and `V_max = (k + 1) * L₀ * V_prev`. -/
theorem extract_next_level_cluster {α : Type*} [DecidableEq α]
    (S₀ : Finset α) (n : α → ℤ) (r k D_max W_max K M_in : ℕ)
    (V_prev M_prev Δ_prev L₀ : ℤ) (C_prev : ℕ → ℤ)
    (A : ℕ → Finset α) (v : ℕ → α → ℤ) (n_c L R : ℕ → ℤ)
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hD_max : 1 ≤ D_max) (hW_max : 1 ≤ W_max) (hK : 1 ≤ K)
    (hV_prev : 1 ≤ V_prev) (hM_prev : 1 ≤ M_prev) (hΔ_prev : 1 ≤ Δ_prev) (hL₀ : 1 ≤ L₀)
    (hC_prev : ∀ d, 0 ≤ C_prev d)
    (hbox : ((k : ℤ) + 1) * (2 * (W_max : ℤ)) * L₀ + 1 < (L₀ + 1) ^ (k + 1))
    (hK_ge : 16 + 8 * (k : ℤ) * L₀ + 16 * C_prev r * ((k : ℤ) + 1) * L₀ ≤ K)
    (hM_in : 2 * ((2 * K + 1) ^ k + 1) * (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1) ≤ M_in)
    (hclus : ∀ j < M_in, IsCluster S₀ n (r - 1) V_prev M_prev C_prev (A j) (v j) (n_c j) (L j) (R j))
    (hΔ : ∀ j < M_in, Δ_prev ≤ R j - L j ∧ R j - L j ≤ D_max)
    (hw_max : ∀ j < M_in, moment (A j) (v j) n (n_c j) (r - 1) ≤ W_max)
    (hord : ∀ j₁ j₂, j₁ < j₂ → j₂ < M_in → R j₁ ≤ L j₂) :
    let C_next := fun d => 8 * ((k : ℤ) + 1) * L₀ *
      ∑ m ∈ Ico (r - 1) (d + 1), (d.choose m : ℤ) * C_prev m
    ∃ (A_new : Finset α) (v_new : α → ℤ) (n_c_new : ℤ),
      IsCluster S₀ n r (((k : ℤ) + 1) * L₀ * V_prev) (M_prev * Δ_prev) C_next
        A_new v_new n_c_new (L 0) (R (M_in - 1)) := by
  intro C_next
  let M := (2 * K + 1) ^ k + 1
  have hM_pos : 1 ≤ M := by dsimp [M]; omega
  let w : ℕ → ℤ := fun j => moment (A j) (v j) n (n_c j) (r - 1)
  obtain ⟨D₀, W₀, idx, hD₀_1, hD₀_max, hW₀_1, hW₀_max, hmono_idx, hidx_lt, hidx_diam, hidx_w, hidx_sep⟩ :=
    exists_dyadic_spacer_subsequence M M_in D_max W_max L R n_c w hD_max hW_max hM_in
      (fun j hj => (hclus j hj).center_mem)
      (fun j hj => ⟨le_trans hΔ_prev (hΔ j hj).1, (hΔ j hj).2⟩)
      (fun j hj => ⟨le_trans hM_prev (hclus j hj).mom_r_ge, hw_max j hj⟩)
      hord
  have hΔ_le_2D₀ : Δ_prev ≤ 2 * D₀ := by
    have h0 : idx 0 < M_in := hidx_lt 0 hM_pos
    exact le_trans (hΔ (idx 0) h0).1 (hidx_diam 0 hM_pos).2
  have hM_le_2W₀ : M_prev ≤ 2 * W₀ := by
    have h0 : idx 0 < M_in := hidx_lt 0 hM_pos
    exact le_trans (hclus (idx 0) h0).mom_r_ge (hidx_w 0 hM_pos).2
  let f : ℕ → ℤ := fun i =>
    if i < M then n_c (idx i) else n_c (idx (M - 1)) + D₀ * ((i : ℤ) - ((M - 1 : ℕ) : ℤ))
  have hf_step : ∀ i : ℕ, D₀ ≤ f (i + 1) - f i := by
    intro i
    dsimp [f]
    split_ifs with h1 h2 h2
    · exact hidx_sep i h1
    · omega
    · have hi_eq : i = M - 1 := by omega
      rw [hi_eq]
      linarith
    · linarith
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun i => by linarith [hf_step i]
  obtain ⟨e, D, he_bounds, _he_inj, he0_add, hD_spec⟩ :=
    exists_nested_two_scale_chain f hf_mono K hK k 0
  have he_lt_M : ∀ s ≤ k, e s < M := by
    intro s hs
    have h1 := (he_bounds s hs).2
    dsimp [M]
    omega
  have hf_eq : ∀ s ≤ k, f (e s) = n_c (idx (e s)) := by
    intro s hs
    dsimp [f]
    rw [if_pos (he_lt_M s hs)]
  let A' : ℕ → Finset α := fun s => A (idx (e s))
  let v' : ℕ → α → ℤ := fun s => v (idx (e s))
  let n_c' : ℕ → ℤ := fun s => n_c (idx (e s))
  let μ' : ℕ → ℤ := fun s => w (idx (e s))
  have hμ'_bounds : ∀ s ≤ k, W₀ ≤ μ' s ∧ μ' s ≤ 2 * W₀ :=
    fun s hs => hidx_w (e s) (he_lt_M s hs)
  have hbox_W₀ : ((k : ℤ) + 1) * (2 * W₀) * L₀ + 1 < (L₀ + 1) ^ (k + 1) := by
    refine lt_of_le_of_lt ?_ hbox
    have : (k : ℤ) + 1 ≥ 0 := by positivity
    have : ((k : ℤ) + 1) * (2 * W₀) * L₀ ≤ ((k : ℤ) + 1) * (2 * (W_max : ℤ)) * L₀ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
    linarith
  obtain ⟨c, b, hb_1, hb_k, hc_le, _hc_gt, hcb_1, hsum_cμ⟩ :=
    exists_box_kernel_with_last_nonzero k μ' W₀ L₀ hk hW₀_1 hL₀ hμ'_bounds hbox_W₀
  let D_sub : ℤ := 2 * D₀
  let D_group : ℤ := D (b - 1)
  let B_new : ℤ := R (M_in - 1) - L 0
  have hbt_lt : b - 1 < k := by omega
  obtain ⟨hD_step0, hD_small, hD_far⟩ := hD_spec (b - 1) hbt_lt
  have hD₀_le_D_group : D₀ ≤ D_group := le_trans (hf_step (e 0)) hD_step0
  have hD_le : D_sub ≤ 2 * D_group := by dsimp [D_sub]; linarith
  have hidx_lt_M_in : ∀ s ≤ b, idx (e s) < M_in :=
    fun s hs => hidx_lt (e s) (he_lt_M s (le_trans hs hb_k))
  have hL_le : ∀ j < M_in, L 0 ≤ L j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact le_rfl
    · exact le_trans (by linarith [(hΔ 0 (by omega)).1] : L 0 ≤ R 0) (hord 0 j hj_pos hj)
  have hR_le : ∀ j < M_in, R j ≤ R (M_in - 1) := by
    intro j hj
    rcases lt_or_eq_of_le (by omega : j ≤ M_in - 1) with hlt | rfl
    · exact le_trans (hord j (M_in - 1) hlt (by omega))
        (by linarith [(hΔ (M_in - 1) (by omega)).1] : L (M_in - 1) ≤ R (M_in - 1))
    · exact le_rfl
  have hn_c'_bounds : ∀ s ≤ b, L 0 ≤ n_c' s ∧ n_c' s ≤ R (M_in - 1) := by
    intro s hs
    have hj := hidx_lt_M_in s hs
    have hc_mem := (hclus (idx (e s)) hj).center_mem
    exact ⟨le_trans (hL_le _ hj) hc_mem.1, le_trans hc_mem.2 (hR_le _ hj)⟩
  have hdist_B : |n_c' b - n_c' 0| ≤ B_new := by
    have hb_mem := hn_c'_bounds b le_rfl
    have h0_mem := hn_c'_bounds 0 (by omega)
    rw [abs_le]
    dsimp [B_new]
    constructor <;> linarith
  have hdist_small' : ∀ s < b, |n_c' s - n_c' 0| ≤ D_group := by
    intro s hs
    have h1 := hD_small s (by omega)
    rw [hf_eq s (by omega), hf_eq 0 (by omega)] at h1
    exact h1
  have hK_b_le : 8 * (b : ℤ) * L₀ + 16 * C_prev r * ((b : ℤ) + 1) * L₀ ≤ K := by
    refine le_trans ?_ hK_ge
    have hbk : (b : ℤ) ≤ (k : ℤ) := by exact_mod_cast hb_k
    have hCr : 0 ≤ C_prev r := hC_prev r
    have h1 : 8 * (b : ℤ) * L₀ ≤ 8 * (k : ℤ) * L₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbk (by norm_num)) (by linarith)
    have h2 : 16 * C_prev r * ((b : ℤ) + 1) * L₀ ≤ 16 * C_prev r * ((k : ℤ) + 1) * L₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by linarith)
    linarith
  have hdist_far' : (8 * (b : ℤ) * L₀ + 16 * C_prev r * ((b : ℤ) + 1) * L₀) * D_group ≤ |n_c' b - n_c' 0| := by
    have h1 := hD_far
    have hb1 : b - 1 + 1 = b := by omega
    rw [hb1, hf_eq b hb_k, hf_eq 0 (by omega)] at h1
    exact le_trans (mul_le_mul_of_nonneg_right hK_b_le (by linarith)) h1
  have hmom_sub_le : ∀ s ≤ b, ∀ d ≥ r - 1,
      |moment (A' s) (v' s) n (n_c' s) d| ≤ C_prev d * μ' s * D_sub ^ (d - (r - 1)) := by
    intro s hs d hd
    have hj := hidx_lt_M_in s hs
    have hcl := (hclus (idx (e s)) hj).mom_gt_le d hd
    have hdiam_s : R (idx (e s)) - L (idx (e s)) ≤ D_sub :=
      (hidx_diam (e s) (he_lt_M s (le_trans hs hb_k))).2
    have hdiam_nonneg : 0 ≤ R (idx (e s)) - L (idx (e s)) := by
      linarith [(hidx_diam (e s) (he_lt_M s (le_trans hs hb_k))).1]
    have hpow : (R (idx (e s)) - L (idx (e s))) ^ (d - (r - 1)) ≤ D_sub ^ (d - (r - 1)) :=
      pow_le_pow_left₀ hdiam_nonneg hdiam_s _
    have hμ_nonneg : 0 ≤ μ' s := by linarith [(hμ'_bounds s (le_trans hs hb_k)).1]
    exact le_trans hcl (mul_le_mul_of_nonneg_left hpow (mul_nonneg (hC_prev d) hμ_nonneg))
  obtain ⟨hvan_new, hlower_new, hhigher_new⟩ :=
    inductive_two_scale_moment_step b r A' v' c n_c' μ' n W₀ L₀ D_sub D_group B_new C_prev
      hb_1 (by omega) hW₀_1 hL₀ (by linarith) (by linarith) hD_le
      (fun s hs => hμ'_bounds s (le_trans hs hb_k))
      hc_le hcb_1 hsum_cμ
      (fun s hs => (hclus (idx (e s)) (hidx_lt_M_in s hs)).vanish)
      (fun _ _ => rfl) (hC_prev r)
      (fun s hs => by simpa [Nat.sub_sub_self (by omega : 1 ≤ r)] using hmom_sub_le s hs r (by omega))
      hdist_small' hdist_far' hdist_B
  let A_new := (range (b + 1)).biUnion A'
  let v_raw := fun i => ∑ s ∈ range (b + 1), if i ∈ A' s then c s * v' s i else 0
  let v_new := fun i => if 0 ≤ moment A_new v_raw n (n_c' 0) r then v_raw i else -v_raw i
  have hmom_eq_abs : ∀ d, |moment A_new v_new n (n_c' 0) d| = |moment A_new v_raw n (n_c' 0) d| := by
    intro d
    by_cases hpos : 0 ≤ moment A_new v_raw n (n_c' 0) r
    · have : v_new = v_raw := funext fun i => if_pos hpos
      rw [this]
    · have : v_new = fun i => -v_raw i := funext fun i => if_neg hpos
      rw [this, moment_neg, abs_neg]
  have hmom_r_eq_abs : moment A_new v_new n (n_c' 0) r = |moment A_new v_raw n (n_c' 0) r| := by
    by_cases hpos : 0 ≤ moment A_new v_raw n (n_c' 0) r
    · have : v_new = v_raw := funext fun i => if_pos hpos
      rw [this, abs_of_nonneg hpos]
    · have : v_new = fun i => -v_raw i := funext fun i => if_neg hpos
      rw [this, moment_neg, abs_of_neg (not_le.1 hpos)]
  refine ⟨A_new, v_new, n_c' 0, ?_, hn_c'_bounds 0 (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [mem_biUnion] at hi
    obtain ⟨s, hs, hi_s⟩ := hi
    rw [mem_range] at hs
    exact (hclus (idx (e s)) (hidx_lt_M_in s (by omega))).sub hi_s
  · intro i hi
    rw [mem_biUnion] at hi
    obtain ⟨s, hs, hi_s⟩ := hi
    rw [mem_range] at hs
    have hj := hidx_lt_M_in s (by omega)
    have hpts := (hclus (idx (e s)) hj).pts_mem i hi_s
    exact ⟨le_trans (hL_le _ hj) hpts.1, le_trans hpts.2 (hR_le _ hj)⟩
  · have habs_v : ∀ i, |v_new i| = |v_raw i| := by
      intro i
      dsimp [v_new]
      split_ifs
      · rfl
      · exact abs_neg (v_raw i)
    simp_rw [habs_v]
    refine le_trans (sum_abs_biUnion_linear_comb (b + 1) A' v' c) ?_
    have heach : ∀ s ∈ range (b + 1), |c s| * ∑ i ∈ A' s, |v' s i| ≤ L₀ * V_prev := by
      intro s hs
      rw [mem_range] at hs
      exact mul_le_mul (hc_le s (by omega))
        (hclus (idx (e s)) (hidx_lt_M_in s (by omega))).sum_abs_le (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
    calc ∑ s ∈ range (b + 1), |c s| * ∑ i ∈ A' s, |v' s i|
      _ ≤ ∑ _s ∈ range (b + 1), L₀ * V_prev := sum_le_sum heach
      _ = ((b : ℤ) + 1) * L₀ * V_prev := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ((k : ℤ) + 1) * L₀ * V_prev := by
          have hbk : (b : ℤ) ≤ (k : ℤ) := by exact_mod_cast hb_k
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
  · intro d hd
    by_cases hpos : 0 ≤ moment A_new v_raw n (n_c' 0) r
    · have : v_new = v_raw := funext fun i => if_pos hpos
      rw [this]
      exact hvan_new d hd
    · have : v_new = fun i => -v_raw i := funext fun i => if_neg hpos
      rw [this, moment_neg, hvan_new d hd, neg_zero]
  · rw [hmom_r_eq_abs]
    have h16_le_K : (16 : ℤ) ≤ (K : ℤ) := by
      refine le_trans ?_ hK_ge
      have hCr : 0 ≤ C_prev r := hC_prev r
      have : 0 ≤ 8 * (k : ℤ) * L₀ + 16 * C_prev r * ((k : ℤ) + 1) * L₀ := by positivity
      linarith
    have h16D₀_le : 16 * D₀ ≤ |n_c' b - n_c' 0| := by
      have h1 : 16 * D₀ ≤ (K : ℤ) * D_group :=
        mul_le_mul h16_le_K hD₀_le_D_group (by linarith) (by positivity)
      have h2 := hD_far
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1, hf_eq b hb_k, hf_eq 0 (by omega)] at h2
      exact le_trans h1 h2
    have h4prod : 4 * (M_prev * Δ_prev) ≤ W₀ * |n_c' b - n_c' 0| := by
      calc 4 * (M_prev * Δ_prev)
        _ ≤ 4 * ((2 * W₀) * (2 * D₀)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul hM_le_2W₀ hΔ_le_2D₀ (by linarith) (by linarith)) (by norm_num)
        _ = W₀ * (16 * D₀) := by ring
        _ ≤ W₀ * |n_c' b - n_c' 0| := mul_le_mul_of_nonneg_left h16D₀_le (by linarith)
    linarith
  · intro d hd
    rw [hmom_eq_abs d, hmom_r_eq_abs]
    have h1 := hhigher_new d hd (fun m _ => hC_prev m) (fun s hs m hm => hmom_sub_le s hs m (mem_Ico.1 hm).1)
    refine le_trans h1 ?_
    have hB_nonneg : 0 ≤ B_new := le_trans (abs_nonneg _) hdist_B
    have hbk : (b : ℤ) ≤ (k : ℤ) := by exact_mod_cast hb_k
    have hS_nonneg : 0 ≤ ∑ m ∈ Ico (r - 1) (d + 1), (d.choose m : ℤ) * C_prev m :=
      sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hC_prev m)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (pow_nonneg hB_nonneg _)
    dsimp [C_next]
    refine mul_le_mul_of_nonneg_right ?_ hS_nonneg
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    linarith

/-- **Non-Vanishing Multiplier Sum and Diameter Lower Bound for a Level-`r` Cluster**:
If `(A, v, n_c, L, R)` is a level-`r` cluster with span `B = R - L` satisfying `Q * B ≤ N`, and `Q` and
`M_min` satisfy the dominance thresholds at degree `D > r`, then `∑ i ∈ A, v i * m i ≠ 0` and
`N ^ (r + 2) ≤ 4 * (r + 1) * V_max * x * B ^ r`. -/
theorem cluster_diameter_lower_bound {α : Type*} (S₀ A : Finset α) (v m n : α → ℤ)
    (n_c L R x h N V_max M_min Q : ℤ) (r D : ℕ) (C_mom : ℕ → ℤ)
    (hr : 1 ≤ r) (hrD : r < D) (hN : 1 ≤ N) (hx : 1 ≤ x) (hh : 0 ≤ h) (hQ : 1 ≤ Q)
    (_hV_max : 1 ≤ V_max) (hM_min : 1 ≤ M_min)
    (hn_S₀ : ∀ i ∈ S₀, N ≤ n i ∧ n i ≤ 2 * N)
    (hm_S₀ : ∀ i ∈ S₀, |m i * (n i) ^ 2 - x| ≤ h)
    (hL_ge : N ≤ L) (hR_le : R ≤ 2 * N)
    (hC_pos : ∀ d ∈ Ico (r + 1) D, 0 ≤ C_mom d)
    (hclus : IsCluster S₀ n r V_max M_min C_mom A v n_c L R)
    (hQB : Q * (R - L) ≤ N)
    (hQ_C : 3 * (∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d) ≤ Q)
    (hQ_D : 3 * V_max * (2 * (D : ℤ) + 2) * N ^ r ≤ Q ^ D)
    (hM_dom : 3 * V_max * 2 ^ (D + 1) * N ^ r * h < ((r : ℤ) + 1) * x * M_min)
    (hh_small : 2 * V_max * 2 ^ (r + 1) * h ≤ N ^ 2) :
    (∑ i ∈ A, v i * m i ≠ 0) ∧
    N ^ (r + 2) ≤ 4 * ((r : ℤ) + 1) * V_max * x * (R - L) ^ r := by
  let B := R - L
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    linarith [hclus.center_mem.1, hclus.center_mem.2]
  have hBN : B ≤ N := by
    have : 1 * B ≤ Q * B := mul_le_mul_of_nonneg_right hQ hB_nonneg
    linarith
  have hn_c_bounds : N ≤ n_c ∧ n_c ≤ 2 * N :=
    ⟨le_trans hL_ge hclus.center_mem.1, le_trans hclus.center_mem.2 hR_le⟩
  have hn_A : ∀ i ∈ A, N ≤ n i ∧ n i ≤ 2 * N := fun i hi => hn_S₀ i (hclus.sub hi)
  have hm_A : ∀ i ∈ A, |m i * (n i) ^ 2 - x| ≤ h := fun i hi => hm_S₀ i (hclus.sub hi)
  have hdist_A : ∀ i ∈ A, |n i - n_c| ≤ B := by
    intro i hi
    have hpts := hclus.pts_mem i hi
    have hc := hclus.center_mem
    rw [abs_le]
    dsimp [B]
    constructor <;> linarith
  have hnz : ∑ i ∈ A, v i * m i ≠ 0 := by
    intro hzero
    let μ_r := |moment A v n n_c r|
    have hμ_eq : μ_r = moment A v n n_c r :=
      abs_of_nonneg (by linarith [hclus.mom_r_ge])
    have hμ_ge : M_min ≤ μ_r := by rw [hμ_eq]; exact hclus.mom_r_ge
    have hvan_bound := vanishing_multiplier_sum_moment_bound A v m n n_c x h N B r D C_mom
      hrD hN (by linarith) hB_nonneg hBN hn_c_bounds hn_A hdist_A hm_A
      hclus.vanish hC_pos
      (fun d hd => by
        rw [mem_Ico] at hd
        rw [abs_of_nonneg (by linarith [hclus.mom_r_ge] : 0 ≤ moment A v n n_c r)]
        exact hclus.mom_gt_le d (by omega))
      hzero
    dsimp at hvan_bound
    let S_C := ∑ d ∈ Ico (r + 1) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * C_mom d
    have hS_C_nonneg : 0 ≤ S_C :=
      sum_nonneg fun d hd => mul_nonneg (by positivity) (hC_pos d hd)
    have hterm1 : 3 * (S_C * N ^ (D - 1 - r) * B * x * μ_r) ≤
        N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r := by
      have h3SB : 3 * S_C * B ≤ N := by
        calc 3 * S_C * B
          _ ≤ Q * B := mul_le_mul_of_nonneg_right hQ_C hB_nonneg
          _ ≤ N := hQB
      have hN_pow : (3 * S_C * B) * N ^ (D - 1 - r) ≤ N ^ (D - r) := by
        have hsplit : D - r = 1 + (D - 1 - r) := by omega
        rw [hsplit, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right h3SB (by positivity)
      calc 3 * (S_C * N ^ (D - 1 - r) * B * x * μ_r)
        _ = ((3 * S_C * B) * N ^ (D - 1 - r)) * 1 * (x * μ_r) := by ring
        _ ≤ N ^ (D - r) * ((r : ℤ) + 1) * (x * μ_r) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hN_pow (by omega : (1 : ℤ) ≤ (r : ℤ) + 1) (by omega) (by positivity))
              (mul_nonneg (by linarith) (abs_nonneg _))
        _ = N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r := by ring
    have hterm2 : 3 * ((∑ i ∈ A, |v i|) * (2 * (D : ℤ) + 2) * x * B ^ D) ≤
        N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r := by
      have hQBD : Q ^ D * B ^ D ≤ N ^ (D - r) * N ^ r := by
        rw [← mul_pow, ← pow_add, Nat.sub_add_cancel (by omega : r ≤ D)]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) hB_nonneg) hQB D
      have hV_BD_Nr : (3 * V_max * (2 * (D : ℤ) + 2) * B ^ D) * N ^ r ≤
          N ^ (D - r) * N ^ r := by
        calc (3 * V_max * (2 * (D : ℤ) + 2) * B ^ D) * N ^ r
          _ = (3 * V_max * (2 * (D : ℤ) + 2) * N ^ r) * B ^ D := by ring
          _ ≤ Q ^ D * B ^ D := mul_le_mul_of_nonneg_right hQ_D (pow_nonneg hB_nonneg D)
          _ ≤ N ^ (D - r) * N ^ r := hQBD
      have hV_BD : 3 * V_max * (2 * (D : ℤ) + 2) * B ^ D ≤ N ^ (D - r) :=
        le_of_mul_le_mul_right hV_BD_Nr (pow_pos (by omega : (0 : ℤ) < N) r)
      have hv_le : ∑ i ∈ A, |v i| ≤ V_max := hclus.sum_abs_le
      have h1 : 3 * ((∑ i ∈ A, |v i|) * (2 * (D : ℤ) + 2) * B ^ D) ≤ N ^ (D - r) := by
        refine le_trans ?_ hV_BD
        have : (∑ i ∈ A, |v i|) * (2 * (D : ℤ) + 2) * B ^ D ≤ V_max * (2 * (D : ℤ) + 2) * B ^ D :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le (by positivity)) (pow_nonneg hB_nonneg D)
        linarith
      have h2 : 1 ≤ ((r : ℤ) + 1) * μ_r := by
        have : (1 : ℤ) ≤ ((r : ℤ) + 1) * 1 := by omega
        exact le_trans this (mul_le_mul_of_nonneg_left (le_trans hM_min hμ_ge) (by positivity))
      calc 3 * ((∑ i ∈ A, |v i|) * (2 * (D : ℤ) + 2) * x * B ^ D)
        _ = (3 * ((∑ i ∈ A, |v i|) * (2 * (D : ℤ) + 2) * B ^ D)) * 1 * x := by ring
        _ ≤ N ^ (D - r) * (((r : ℤ) + 1) * μ_r) * x := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (by norm_num) (by positivity)) (by linarith)
        _ = N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r := by ring
    have hterm3 : 3 * ((∑ i ∈ A, |v i|) * 2 ^ (D + 1) * N ^ D * h) <
        N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r := by
      have hv_le : ∑ i ∈ A, |v i| ≤ V_max := hclus.sum_abs_le
      have h1 : 3 * ((∑ i ∈ A, |v i|) * 2 ^ (D + 1) * N ^ r * h) ≤
          3 * V_max * 2 ^ (D + 1) * N ^ r * h := by
        have : (∑ i ∈ A, |v i|) * 2 ^ (D + 1) * N ^ r * h ≤ V_max * 2 ^ (D + 1) * N ^ r * h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hv_le (by positivity)) (by positivity)) hh
        linarith
      have h2 : ((r : ℤ) + 1) * x * M_min ≤ ((r : ℤ) + 1) * x * μ_r :=
        mul_le_mul_of_nonneg_left hμ_ge (by positivity)
      have hlt : 3 * ((∑ i ∈ A, |v i|) * 2 ^ (D + 1) * N ^ r * h) < ((r : ℤ) + 1) * x * μ_r :=
        lt_of_le_of_lt h1 (lt_of_lt_of_le hM_dom h2)
      have hN_split : N ^ D = N ^ (D - r) * N ^ r := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : r ≤ D)]
      calc 3 * ((∑ i ∈ A, |v i|) * 2 ^ (D + 1) * N ^ D * h)
        _ = N ^ (D - r) * (3 * ((∑ i ∈ A, |v i|) * 2 ^ (D + 1) * N ^ r * h)) := by
            rw [hN_split]; ring
        _ < N ^ (D - r) * (((r : ℤ) + 1) * x * μ_r) :=
            mul_lt_mul_of_pos_left hlt (pow_pos (by omega : (0 : ℤ) < N) (D - r))
        _ = N ^ (D - r) * ((r : ℤ) + 1) * x * μ_r := by ring
    linarith
  refine ⟨hnz, ?_⟩
  have h1_le_abs : 1 ≤ |∑ i ∈ A, v i * m i| := Int.one_le_abs hnz
  have hw := weighted_multiplier_sum_bound A v m n n_c x h N B r hN (by linarith) hB_nonneg
    hn_c_bounds hn_A hdist_A hm_A hclus.vanish
  have hN_le_abs : N ^ (r + 2) ≤ N ^ (r + 2) * |∑ i ∈ A, v i * m i| := by
    calc N ^ (r + 2) = N ^ (r + 2) * 1 := by ring
      _ ≤ N ^ (r + 2) * |∑ i ∈ A, v i * m i| :=
          mul_le_mul_of_nonneg_left h1_le_abs (by positivity)
  have hv_le : ∑ i ∈ A, |v i| ≤ V_max := hclus.sum_abs_le
  have hrhs_le : (∑ i ∈ A, |v i|) * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h) ≤
      V_max * ((2 * (r : ℤ) + 2) * x * B ^ r + 2 ^ (r + 1) * N ^ r * h) := by
    refine mul_le_mul_of_nonneg_right hv_le ?_
    have : 0 ≤ (2 * (r : ℤ) + 2) * x * B ^ r :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg hB_nonneg r)
    have : 0 ≤ 2 ^ (r + 1) * N ^ r * h := by positivity
    linarith
  have h2h_le : 2 * (V_max * 2 ^ (r + 1) * N ^ r * h) ≤ N ^ (r + 2) := by
    calc 2 * (V_max * 2 ^ (r + 1) * N ^ r * h)
      _ = (2 * V_max * 2 ^ (r + 1) * h) * N ^ r := by ring
      _ ≤ N ^ 2 * N ^ r := mul_le_mul_of_nonneg_right hh_small (by positivity)
      _ = N ^ (r + 2) := by rw [← pow_add, add_comm]
  linarith

/-- **Pure Integer Root-Ceiling Extraction (`exists_nat_root_floor`)**:
For any integers `A, B ≥ 1` and exponent `j ≥ 1`, there exists an integer `Δ ∈ [1, A]` such that:
1. For every integer `u ≥ 1` with `A ≤ B * u ^ j`, we have `Δ ≤ u`, and
2. `A ≤ B * Δ ^ j`. -/
lemma exists_nat_root_floor (A B : ℤ) (j : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hj : 1 ≤ j) :
    ∃ Δ : ℤ, 1 ≤ Δ ∧ Δ ≤ A ∧
      (∀ u : ℤ, 1 ≤ u → A ≤ B * u ^ j → Δ ≤ u) ∧
      A ≤ B * Δ ^ j := by
  let S := (Icc (1 : ℤ) A).filter (fun d => d = 1 ∨ B * (d - 1) ^ j < A)
  have h1_mem : (1 : ℤ) ∈ S := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, hA⟩, Or.inl rfl⟩
  have hne : S.Nonempty := ⟨1, h1_mem⟩
  let Δ := S.max' hne
  have hΔ_mem : Δ ∈ S := max'_mem S hne
  rw [mem_filter, mem_Icc] at hΔ_mem
  refine ⟨Δ, hΔ_mem.1.1, hΔ_mem.1.2, ?_, ?_⟩
  · intro u hu hAu
    rcases hΔ_mem.2 with hΔ1 | hlt
    · linarith
    · by_contra hcontra
      push Not at hcontra
      have hu_le : u ≤ Δ - 1 := by omega
      have hpow : u ^ j ≤ (Δ - 1) ^ j := pow_le_pow_left₀ (by linarith) hu_le j
      have hmul : B * u ^ j ≤ B * (Δ - 1) ^ j := mul_le_mul_of_nonneg_left hpow (by linarith)
      linarith
  · by_contra hcontra
    push Not at hcontra
    have hΔ_le_pow : Δ ≤ Δ ^ j := le_self_pow₀ hΔ_mem.1.1 (by omega)
    have hpow_le_B : Δ ^ j ≤ B * Δ ^ j := by
      calc Δ ^ j = 1 * Δ ^ j := by ring
        _ ≤ B * Δ ^ j := mul_le_mul_of_nonneg_right hB (pow_nonneg (by linarith) j)
    have hΔ1_le_A : Δ + 1 ≤ A := by linarith
    have hΔ1_mem : Δ + 1 ∈ S := by
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by linarith, hΔ1_le_A⟩, Or.inr ?_⟩
      simpa using hcontra
    have : Δ + 1 ≤ Δ := le_max' S (Δ + 1) hΔ1_mem
    omega

/-- **Unconditional `hM_dom` Verification from Previous Step Root Floor**:
If `N ^ (r + 1) ≤ 4 * r * V_prev * x * Δ_prev ^ (r - 1)` and
`(12 * r * 2 ^ (D + 1) * V_prev * V_r * h) ^ (r + 1) < x`, then
`3 * V_r * 2 ^ (D + 1) * N ^ r * h < (r + 1) * x * Δ_prev ^ r` holds for ALL `N ≥ 1`. -/
lemma hM_dom_of_root_floor (N x h V_prev V_r Δ_prev : ℤ) (r D : ℕ)
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hx : 1 ≤ x) (hh : 0 ≤ h)
    (hV_prev : 1 ≤ V_prev) (hV_r : 1 ≤ V_r) (hΔ : 1 ≤ Δ_prev)
    (hroot : N ^ (r + 1) ≤ 4 * (r : ℤ) * V_prev * x * Δ_prev ^ (r - 1))
    (hK_lt : (12 * (r : ℤ) * 2 ^ (D + 1) * V_prev * V_r * h) ^ (r + 1) < x) :
    3 * V_r * 2 ^ (D + 1) * N ^ r * h < ((r : ℤ) + 1) * x * Δ_prev ^ r := by
  let K_r := 12 * (r : ℤ) * 2 ^ (D + 1) * V_prev * V_r * h
  have hK_nonneg : 0 ≤ K_r := by dsimp [K_r]; positivity
  have hΔ_pow : Δ_prev ^ (r - 1) ≤ Δ_prev ^ r :=
    pow_le_pow_right₀ hΔ (by omega)
  have hroot_r : N ^ (r + 1) ≤ 4 * (r : ℤ) * V_prev * x * Δ_prev ^ r :=
    le_trans hroot (mul_le_mul_of_nonneg_left hΔ_pow (by positivity))
  have hx_le_rhs : x ≤ ((r : ℤ) + 1) * x * Δ_prev ^ r := by
    have h1 : (1 : ℤ) ≤ ((r : ℤ) + 1) * Δ_prev ^ r :=
      mul_le_mul (by omega : (1 : ℤ) ≤ (r : ℤ) + 1) (one_le_pow₀ hΔ) (by norm_num) (by positivity)
    calc x = x * 1 := by ring
      _ ≤ x * (((r : ℤ) + 1) * Δ_prev ^ r) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((r : ℤ) + 1) * x * Δ_prev ^ r := by ring
  rcases le_or_gt N K_r with hNK | hKN
  · have hNr_le : N ^ r ≤ K_r ^ r := pow_le_pow_left₀ (by linarith) hNK r
    have h3V_le_K : 3 * V_r * 2 ^ (D + 1) * h ≤ K_r := by
      dsimp [K_r]
      have h1 : (1 : ℤ) ≤ 4 * (r : ℤ) * V_prev := by
        have : (1 : ℤ) ≤ (r : ℤ) * V_prev :=
          mul_le_mul (by omega : (1 : ℤ) ≤ (r : ℤ)) hV_prev (by norm_num) (by positivity)
        linarith
      calc 3 * V_r * 2 ^ (D + 1) * h = 1 * (3 * V_r * 2 ^ (D + 1) * h) := by ring
        _ ≤ (4 * (r : ℤ) * V_prev) * (3 * V_r * 2 ^ (D + 1) * h) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 12 * (r : ℤ) * 2 ^ (D + 1) * V_prev * V_r * h := by ring
    have h_lhs_le : 3 * V_r * 2 ^ (D + 1) * N ^ r * h ≤ K_r ^ (r + 1) := by
      calc 3 * V_r * 2 ^ (D + 1) * N ^ r * h
        _ = (3 * V_r * 2 ^ (D + 1) * h) * N ^ r := by ring
        _ ≤ K_r * K_r ^ r := mul_le_mul h3V_le_K hNr_le (by positivity) hK_nonneg
        _ = K_r ^ (r + 1) := by rw [← pow_succ']
    exact lt_of_le_of_lt h_lhs_le (lt_of_lt_of_le hK_lt hx_le_rhs)
  · have h4r_pos : (0 : ℤ) < 4 * (r : ℤ) * V_prev := by positivity
    have hmul_lt : (4 * (r : ℤ) * V_prev) * (3 * V_r * 2 ^ (D + 1) * N ^ r * h) <
        (4 * (r : ℤ) * V_prev) * (((r : ℤ) + 1) * x * Δ_prev ^ r) := by
      calc (4 * (r : ℤ) * V_prev) * (3 * V_r * 2 ^ (D + 1) * N ^ r * h)
        _ = K_r * N ^ r := by dsimp [K_r]; ring
        _ < N * N ^ r := mul_lt_mul_of_pos_right hKN (pow_pos (by omega : (0 : ℤ) < N) r)
        _ = N ^ (r + 1) := by rw [← pow_succ']
        _ ≤ 4 * (r : ℤ) * V_prev * x * Δ_prev ^ r := hroot_r
        _ ≤ (4 * (r : ℤ) * V_prev) * (((r : ℤ) + 1) * x * Δ_prev ^ r) := by
            have h1 : 1 * (x * Δ_prev ^ r) ≤ ((r : ℤ) + 1) * (x * Δ_prev ^ r) :=
              mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (r : ℤ) + 1)
                (mul_nonneg (by linarith) (pow_nonneg (by linarith) r))
            calc 4 * (r : ℤ) * V_prev * x * Δ_prev ^ r
              _ = (4 * (r : ℤ) * V_prev) * (1 * (x * Δ_prev ^ r)) := by ring
              _ ≤ (4 * (r : ℤ) * V_prev) * (((r : ℤ) + 1) * (x * Δ_prev ^ r)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (4 * (r : ℤ) * V_prev) * (((r : ℤ) + 1) * x * Δ_prev ^ r) := by ring
    exact lt_of_mul_lt_mul_left hmul_lt (by positivity)

/-- Recursive `ℓ¹` weight norm bound at level `m + 1`. -/
def clusterV (k : ℕ) (L₀ : ℤ) : ℕ → ℤ
  | 0 => 2
  | s + 1 => ((k : ℤ) + 1) * L₀ * clusterV k L₀ s

/-- Recursive higher-moment constant sequence at level `m + 1`. -/
def clusterC (k : ℕ) (L₀ : ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 1
  | s + 1 => fun d => 8 * ((k : ℤ) + 1) * L₀ *
      ∑ m ∈ Ico (s + 1) (d + 1), (d.choose m : ℤ) * clusterC k L₀ s m

/-- Two-scale separation ratio `K` at step `s` (transition from level `s + 1` to `s + 2`). -/
def clusterK (k : ℕ) (L₀ : ℤ) (s : ℕ) : ℕ :=
  (16 + 8 * (k : ℤ) * L₀ + 16 * clusterC k L₀ s (s + 2) * ((k : ℤ) + 1) * L₀).toNat

/-- Sub-cluster multiplicity at step `s` (transition from level `s + 1` to `s + 2`). -/
def clusterStepMult (k D_max W_max : ℕ) (L₀ : ℤ) (s : ℕ) : ℕ :=
  2 * ((2 * clusterK k L₀ s + 1) ^ k + 1) * (Nat.log 2 D_max + 1) * (Nat.log 2 W_max + 1)

/-- Total number of points required to extract a level-`(m + 1)` cluster. -/
def clusterSize (k D_max W_max : ℕ) (L₀ : ℤ) : ℕ → ℕ
  | 0 => 2
  | s + 1 => clusterStepMult k D_max W_max L₀ s * clusterSize k D_max W_max L₀ s

lemma clusterV_pos (k : ℕ) (L₀ : ℤ) (hL₀ : 1 ≤ L₀) : ∀ m, 1 ≤ clusterV k L₀ m
  | 0 => by dsimp [clusterV]; norm_num
  | s + 1 => by
    dsimp [clusterV]
    have ih := clusterV_pos k L₀ hL₀ s
    have : (1 : ℤ) ≤ ((k : ℤ) + 1) * L₀ :=
      mul_le_mul (by omega : (1 : ℤ) ≤ (k : ℤ) + 1) hL₀ (by norm_num) (by positivity)
    nlinarith

lemma clusterV_mono (k : ℕ) (L₀ : ℤ) (hL₀ : 1 ≤ L₀) {s m : ℕ} (hsm : s ≤ m) :
    clusterV k L₀ s ≤ clusterV k L₀ m := by
  induction hsm with
  | refl => exact le_rfl
  | @step b _ ih =>
    refine le_trans ih ?_
    dsimp [clusterV]
    have hb_pos := clusterV_pos k L₀ hL₀ b
    have hkL : (1 : ℤ) ≤ ((k : ℤ) + 1) * L₀ :=
      mul_le_mul (by omega : (1 : ℤ) ≤ (k : ℤ) + 1) hL₀ (by norm_num) (by positivity)
    calc clusterV k L₀ b = 1 * clusterV k L₀ b := by ring
      _ ≤ (((k : ℤ) + 1) * L₀) * clusterV k L₀ b :=
          mul_le_mul_of_nonneg_right hkL (by linarith)

lemma clusterC_nonneg (k : ℕ) (L₀ : ℤ) (hL₀ : 1 ≤ L₀) : ∀ m d, 0 ≤ clusterC k L₀ m d
  | 0, _ => by dsimp [clusterC]; norm_num
  | s + 1, d => by
    dsimp [clusterC]
    refine mul_nonneg (by positivity) (sum_nonneg fun m _ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (clusterC_nonneg k L₀ hL₀ s m)

lemma clusterK_pos (k : ℕ) (L₀ : ℤ) (hL₀ : 1 ≤ L₀) (s : ℕ) : 1 ≤ clusterK k L₀ s := by
  dsimp [clusterK]
  have hC := clusterC_nonneg k L₀ hL₀ s (s + 2)
  have : 0 ≤ 8 * (k : ℤ) * L₀ + 16 * clusterC k L₀ s (s + 2) * ((k : ℤ) + 1) * L₀ := by positivity
  omega

lemma clusterStepMult_pos (k D_max W_max : ℕ) (L₀ : ℤ) (s : ℕ) :
    1 ≤ clusterStepMult k D_max W_max L₀ s := by
  dsimp [clusterStepMult]
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

lemma clusterSize_ge_two (k D_max W_max : ℕ) (L₀ : ℤ) : ∀ m, 2 ≤ clusterSize k D_max W_max L₀ m
  | 0 => le_rfl
  | s + 1 => by
    dsimp [clusterSize]
    have h1 := clusterStepMult_pos k D_max W_max L₀ s
    have h2 := clusterSize_ge_two k D_max W_max L₀ s
    nlinarith

/-- **Purely Combinatorial Multiscale Cluster Extraction on a `Δ`-Separated Sequence**:
For any `m : ℕ` (corresponding to level `r = m + 1`), any `Δ`-separated sequence `p : ℕ → α` in `S₀`
of length `M = clusterSize k D_max W_max L₀ m` inside an interval of length `≤ D_max` contains a
level-`(m + 1)` cluster `(A, v, n_c)` with `(m + 1)`-st moment `≥ Δ ^ (m + 1)`. -/
theorem extract_level_r_cluster_of_sep {α : Type*} [DecidableEq α]
    (S₀ : Finset α) (n : α → ℤ) (k D_max W_max : ℕ) (Δ L₀ : ℤ)
    (hk : 1 ≤ k) (hD_max : 1 ≤ D_max) (hW_max : 1 ≤ W_max) (hΔ : 1 ≤ Δ) (hL₀ : 1 ≤ L₀)
    (hbox : ((k : ℤ) + 1) * (2 * (W_max : ℤ)) * L₀ + 1 < (L₀ + 1) ^ (k + 1)) :
    ∀ (m : ℕ),
      clusterV k L₀ m * (D_max : ℤ) ^ (m + 1) ≤ W_max →
      ∀ (p : ℕ → α) (a : ℕ),
        let M := clusterSize k D_max W_max L₀ m
        (∀ i < M, p (a + i) ∈ S₀) →
        (∀ i, i + 1 < M → Δ ≤ n (p (a + i + 1)) - n (p (a + i))) →
        n (p (a + M - 1)) - n (p a) ≤ D_max →
        ∃ (A : Finset α) (v : α → ℤ) (n_c : ℤ),
          IsCluster S₀ n (m + 1) (clusterV k L₀ m) (Δ ^ (m + 1)) (clusterC k L₀ m)
            A v n_c (n (p a)) (n (p (a + M - 1))) := by
  intro m
  induction m with
  | zero =>
    intro _hW p a _M hmem hsep _hdiam
    dsimp [_M, clusterSize, clusterV, clusterC] at hmem hsep ⊢
    rw [pow_one]
    have hgap : Δ ≤ n (p (a + 1)) - n (p a) := by
      simpa [Nat.add_assoc] using hsep 0 (by norm_num)
    refine ⟨{p a, p (a + 1)}, fun i => if i = p (a + 1) then 1 else -1, n (p a), ?_⟩
    have h1 := isCluster_pair S₀ n (p a) (p (a + 1)) Δ hΔ
      (by simpa using hmem 0 (by norm_num))
      (by simpa using hmem 1 (by norm_num))
      hgap
    simpa [Nat.add_sub_cancel] using h1
  | succ s ih =>
    intro hW p a M hmem hsep hdiam
    let M_in := clusterStepMult k D_max W_max L₀ s
    let M_prev := clusterSize k D_max W_max L₀ s
    have hM_def : M = M_in * M_prev := rfl
    have hM_in_pos : 1 ≤ M_in := clusterStepMult_pos k D_max W_max L₀ s
    have hM_prev_ge : 2 ≤ M_prev := clusterSize_ge_two k D_max W_max L₀ s
    have hM_pos : 2 ≤ M := by rw [hM_def]; nlinarith
    have hW_prev : clusterV k L₀ s * (D_max : ℤ) ^ (s + 1) ≤ W_max := by
      refine le_trans ?_ hW
      refine mul_le_mul (clusterV_mono k L₀ hL₀ (Nat.le_succ s))
        (pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ D_max) (Nat.le_succ (s + 1)))
        (by positivity) (by linarith [clusterV_pos k L₀ hL₀ (s + 1)])
    have hp_mono : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < M → n (p (a + i₁)) ≤ n (p (a + i₂)) := by
      intro i₁ i₂ hle hi₂
      induction hle with
      | refl => exact le_rfl
      | @step b h1 ih_step =>
        have hb_step := hsep b (by omega)
        have h_ih := ih_step (by omega)
        have heq : a + b.succ = a + b + 1 := by omega
        rw [heq]
        linarith
    have hsub_exists : ∀ j < M_in,
        ∃ (A : Finset α) (v : α → ℤ) (n_c : ℤ),
          IsCluster S₀ n (s + 1) (clusterV k L₀ s) (Δ ^ (s + 1)) (clusterC k L₀ s)
            A v n_c (n (p (a + j * M_prev))) (n (p (a + j * M_prev + M_prev - 1))) := by
      intro j hj
      have hj_mul : j * M_prev + M_prev = (j + 1) * M_prev := (Nat.succ_mul j M_prev).symm
      have hj_le_M : j * M_prev + M_prev ≤ M := by
        rw [hj_mul, hM_def]
        exact Nat.mul_le_mul_right M_prev (by omega)
      refine ih hW_prev p (a + j * M_prev) ?_ ?_ ?_
      · intro i hi
        rw [Nat.add_assoc]
        exact hmem (j * M_prev + i) (by omega)
      · intro i hi
        have heq1 : a + j * M_prev + i + 1 = a + (j * M_prev + i + 1) := by omega
        have heq2 : a + j * M_prev + i = a + (j * M_prev + i) := by omega
        rw [heq1, heq2]
        exact hsep (j * M_prev + i) (by omega)
      · have hle1 : n (p a) ≤ n (p (a + j * M_prev)) := by
          simpa using hp_mono 0 (j * M_prev) (Nat.zero_le _) (by omega)
        have hle2 : n (p (a + j * M_prev + M_prev - 1)) ≤ n (p (a + M - 1)) := by
          have heq1 : a + j * M_prev + M_prev - 1 = a + (j * M_prev + M_prev - 1) := by omega
          have heq2 : a + M - 1 = a + (M - 1) := by omega
          rw [heq1, heq2]
          exact hp_mono (j * M_prev + M_prev - 1) (M - 1) (by omega) (by omega)
        linarith
    let A_sub : ℕ → Finset α := fun j =>
      if hj : j < M_in then (hsub_exists j hj).choose else ∅
    let v_sub : ℕ → α → ℤ := fun j =>
      if hj : j < M_in then (hsub_exists j hj).choose_spec.choose else fun _ => 0
    let n_c_sub : ℕ → ℤ := fun j =>
      if hj : j < M_in then (hsub_exists j hj).choose_spec.choose_spec.choose else 0
    let L_sub : ℕ → ℤ := fun j => n (p (a + j * M_prev))
    let R_sub : ℕ → ℤ := fun j => n (p (a + j * M_prev + M_prev - 1))
    have hclus_sub : ∀ j < M_in,
        IsCluster S₀ n (s + 1) (clusterV k L₀ s) (Δ ^ (s + 1)) (clusterC k L₀ s)
          (A_sub j) (v_sub j) (n_c_sub j) (L_sub j) (R_sub j) := by
      intro j hj
      dsimp [A_sub, v_sub, n_c_sub, L_sub, R_sub]
      rw [dif_pos hj, dif_pos hj, dif_pos hj]
      exact (hsub_exists j hj).choose_spec.choose_spec.choose_spec
    have hΔ_sub : ∀ j < M_in, Δ ≤ R_sub j - L_sub j ∧ R_sub j - L_sub j ≤ D_max := by
      intro j hj
      dsimp [L_sub, R_sub]
      have hj_mul : j * M_prev + M_prev = (j + 1) * M_prev := (Nat.succ_mul j M_prev).symm
      have hj_le_M : j * M_prev + M_prev ≤ M := by
        rw [hj_mul, hM_def]
        exact Nat.mul_le_mul_right M_prev (by omega)
      have hlt_end : j * M_prev + M_prev - 1 < M := by omega
      have hlt_1 : j * M_prev + 1 < M := by omega
      constructor
      · have hstep := hsep (j * M_prev) hlt_1
        have hle_end : n (p (a + (j * M_prev + 1))) ≤ n (p (a + (j * M_prev + M_prev - 1))) :=
          hp_mono (j * M_prev + 1) (j * M_prev + M_prev - 1) (by omega) hlt_end
        have heq1 : a + j * M_prev + M_prev - 1 = a + (j * M_prev + M_prev - 1) := by omega
        have heq2 : a + j * M_prev + 1 = a + (j * M_prev + 1) := by omega
        rw [heq1]
        rw [heq2] at hstep
        linarith
      · have hle1 : n (p a) ≤ n (p (a + j * M_prev)) := by
          simpa using hp_mono 0 (j * M_prev) (Nat.zero_le _) (by omega)
        have hle2 : n (p (a + j * M_prev + M_prev - 1)) ≤ n (p (a + M - 1)) := by
          have heq1 : a + j * M_prev + M_prev - 1 = a + (j * M_prev + M_prev - 1) := by omega
          have heq2 : a + M - 1 = a + (M - 1) := by omega
          rw [heq1, heq2]
          exact hp_mono (j * M_prev + M_prev - 1) (M - 1) (by omega) (by omega)
        linarith
    have hw_max_sub : ∀ j < M_in,
        moment (A_sub j) (v_sub j) n (n_c_sub j) (s + 1) ≤ W_max := by
      intro j hj
      have hcl := hclus_sub j hj
      have hdist : ∀ i ∈ A_sub j, |n i - n_c_sub j| ≤ D_max := by
        intro i hi
        have hpts := hcl.pts_mem i hi
        have hc := hcl.center_mem
        have hd := (hΔ_sub j hj).2
        rw [abs_le]
        constructor <;> linarith
      have habs := abs_moment_le_sum_abs_mul_pow (A_sub j) (v_sub j) n (n_c_sub j) D_max (s + 1) hdist
      have h1 : moment (A_sub j) (v_sub j) n (n_c_sub j) (s + 1) ≤
          |moment (A_sub j) (v_sub j) n (n_c_sub j) (s + 1)| := le_abs_self _
      have h2 : (∑ i ∈ A_sub j, |v_sub j i|) * (D_max : ℤ) ^ (s + 1) ≤
          clusterV k L₀ s * (D_max : ℤ) ^ (s + 1) :=
        mul_le_mul_of_nonneg_right hcl.sum_abs_le (by positivity)
      exact le_trans (le_trans h1 habs) (le_trans h2 hW_prev)
    have hord_sub : ∀ j₁ j₂, j₁ < j₂ → j₂ < M_in → R_sub j₁ ≤ L_sub j₂ := by
      intro j₁ j₂ hlt hj₂
      dsimp [R_sub, L_sub]
      have hj1_mul : j₁ * M_prev + M_prev = (j₁ + 1) * M_prev := (Nat.succ_mul j₁ M_prev).symm
      have hj2_mul : j₂ * M_prev + M_prev = (j₂ + 1) * M_prev := (Nat.succ_mul j₂ M_prev).symm
      have hle_idx : j₁ * M_prev + M_prev - 1 ≤ j₂ * M_prev := by
        have : (j₁ + 1) * M_prev ≤ j₂ * M_prev := Nat.mul_le_mul_right M_prev (by omega)
        omega
      have hlt2 : j₂ * M_prev < M := by
        have : (j₂ + 1) * M_prev ≤ M_in * M_prev := Nat.mul_le_mul_right M_prev (by omega)
        omega
      have heq : a + j₁ * M_prev + M_prev - 1 = a + (j₁ * M_prev + M_prev - 1) := by omega
      rw [heq]
      exact hp_mono (j₁ * M_prev + M_prev - 1) (j₂ * M_prev) hle_idx hlt2
    have hK_ge : 16 + 8 * (k : ℤ) * L₀ + 16 * clusterC k L₀ s (s + 2) * ((k : ℤ) + 1) * L₀ ≤
        clusterK k L₀ s := by
      dsimp [clusterK]
      have hC := clusterC_nonneg k L₀ hL₀ s (s + 2)
      have : 0 ≤ 16 + 8 * (k : ℤ) * L₀ + 16 * clusterC k L₀ s (s + 2) * ((k : ℤ) + 1) * L₀ := by positivity
      exact (Int.toNat_of_nonneg this).symm.le
    obtain ⟨A_new, v_new, n_c_new, hclus_new⟩ :=
      extract_next_level_cluster S₀ n (s + 2) k D_max W_max (clusterK k L₀ s) M_in
        (clusterV k L₀ s) (Δ ^ (s + 1)) Δ L₀ (clusterC k L₀ s)
        A_sub v_sub n_c_sub L_sub R_sub
        (by omega) hk hD_max hW_max (clusterK_pos k L₀ hL₀ s)
        (clusterV_pos k L₀ hL₀ s) (one_le_pow₀ hΔ) hΔ hL₀
        (clusterC_nonneg k L₀ hL₀ s) hbox hK_ge le_rfl
        hclus_sub hΔ_sub hw_max_sub hord_sub
    have hL0 : L_sub 0 = n (p a) := by dsimp [L_sub]; simp
    have hR_end : R_sub (M_in - 1) = n (p (a + M - 1)) := by
      dsimp [R_sub, M]
      congr 2
      have : (M_in - 1) * M_prev + M_prev = M_in * M_prev := by
        calc (M_in - 1) * M_prev + M_prev = (M_in - 1 + 1) * M_prev := by ring
          _ = M_in * M_prev := by rw [Nat.sub_add_cancel hM_in_pos]
      omega
    rw [hL0, hR_end, ← pow_succ] at hclus_new
    exact ⟨A_new, v_new, n_c_new, hclus_new⟩

/-- **Single Iterative Gap-Thinning Step (`s + 1 ⟹ s + 2`)**:
Given a `Δ_prev`-separated sequence `p` of length `M * L'` inside `[L_top, R_top]` (with
`Q * (R_top - L_top) ≤ N` and `N ^ (s + 3) ≤ 4 * (s + 2) * clusterV k L₀ s * x * Δ_prev ^ (s + 1)`),
the `M`-th element subsequence `p' j = p (j * M)` of length `L'` is `Δ_next`-separated for some
`Δ_next ≥ 1` satisfying `N ^ (s + 4) ≤ 4 * (s + 3) * clusterV k L₀ (s + 1) * x * Δ_next ^ (s + 2)`. -/
theorem thinning_one_step {α : Type*} [DecidableEq α]
    (S₀ : Finset α) (m n : α → ℤ) (k D_max W_max D s L' : ℕ)
    (x h N Q L_top R_top L₀ Δ_prev : ℤ)
    (hk : 1 ≤ k) (hD_max : 1 ≤ D_max) (hW_max : 1 ≤ W_max) (hsD : s + 2 < D)
    (hN : 1 ≤ N) (hx : 1 ≤ x) (hh : 0 ≤ h) (hQ : 1 ≤ Q) (hL₀ : 1 ≤ L₀) (hΔ_prev : 1 ≤ Δ_prev)
    (hn_S₀ : ∀ i ∈ S₀, N ≤ n i ∧ n i ≤ 2 * N)
    (hm_S₀ : ∀ i ∈ S₀, |m i * (n i) ^ 2 - x| ≤ h)
    (hL_top : N ≤ L_top) (hR_top : R_top ≤ 2 * N)
    (hQB_top : Q * (R_top - L_top) ≤ N)
    (hD_max_top : R_top - L_top ≤ D_max)
    (hbox : ((k : ℤ) + 1) * (2 * (W_max : ℤ)) * L₀ + 1 < (L₀ + 1) ^ (k + 1))
    (hW_bound : clusterV k L₀ (s + 1) * (D_max : ℤ) ^ (s + 2) ≤ W_max)
    (hQ_C : 3 * (∑ d ∈ Ico (s + 3) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * clusterC k L₀ (s + 1) d) ≤ Q)
    (hQ_D : 3 * clusterV k L₀ (s + 1) * (2 * (D : ℤ) + 2) * N ^ (s + 2) ≤ Q ^ D)
    (hK_lt : (12 * ((s : ℤ) + 2) * 2 ^ (D + 1) * clusterV k L₀ s * clusterV k L₀ (s + 1) * h) ^ (s + 3) < x)
    (hh_small : 2 * clusterV k L₀ (s + 1) * 2 ^ (s + 3) * h ≤ N ^ 2)
    (hroot_prev : N ^ (s + 3) ≤ 4 * ((s : ℤ) + 2) * clusterV k L₀ s * x * Δ_prev ^ (s + 1))
    (p : ℕ → α)
    (hp_mem : ∀ i < clusterSize k D_max W_max L₀ (s + 1) * L', p i ∈ S₀)
    (hp_bounds : ∀ i < clusterSize k D_max W_max L₀ (s + 1) * L', L_top ≤ n (p i) ∧ n (p i) ≤ R_top)
    (hp_sep : ∀ i, i + 1 < clusterSize k D_max W_max L₀ (s + 1) * L' → Δ_prev ≤ n (p (i + 1)) - n (p i)) :
    let M := clusterSize k D_max W_max L₀ (s + 1)
    let p' := fun j => p (j * M)
    ∃ Δ_next : ℤ, 1 ≤ Δ_next ∧
      (∀ j < L', p' j ∈ S₀) ∧
      (∀ j < L', L_top ≤ n (p' j) ∧ n (p' j) ≤ R_top) ∧
      (∀ j, j + 1 < L' → Δ_next ≤ n (p' (j + 1)) - n (p' j)) ∧
      N ^ (s + 4) ≤ 4 * ((s : ℤ) + 3) * clusterV k L₀ (s + 1) * x * Δ_next ^ (s + 2) := by
  intro M p'
  have hM_eq : M = clusterSize k D_max W_max L₀ (s + 1) := rfl
  rw [← hM_eq] at hp_mem hp_bounds hp_sep
  have hM_ge : 2 ≤ M := clusterSize_ge_two k D_max W_max L₀ (s + 1)
  have hV_s : 1 ≤ clusterV k L₀ s := clusterV_pos k L₀ hL₀ s
  have hV_s1 : 1 ≤ clusterV k L₀ (s + 1) := clusterV_pos k L₀ hL₀ (s + 1)
  have hM_dom : 3 * clusterV k L₀ (s + 1) * 2 ^ (D + 1) * N ^ (s + 2) * h <
      (((s : ℤ) + 2) + 1) * x * Δ_prev ^ (s + 2) := by
    have h1 := hM_dom_of_root_floor N x h (clusterV k L₀ s) (clusterV k L₀ (s + 1)) Δ_prev (s + 2) D
      (by omega) hN hx hh hV_s hV_s1 hΔ_prev
      (by simpa [Nat.add_sub_cancel] using hroot_prev)
      (by push_cast; exact hK_lt)
    push_cast at h1 ⊢
    exact h1
  have hp_mono : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < M * L' → n (p i₁) ≤ n (p i₂) := by
    intro i₁ i₂ hle hi₂
    induction hle with
    | refl => exact le_rfl
    | @step b h1 ih_step =>
      have hb_step := hp_sep b (by omega)
      have h_ih := ih_step (by omega)
      linarith
  have hblock_bound : ∀ j, j + 1 < L' →
      1 ≤ n (p' (j + 1)) - n (p' j) ∧
      N ^ (s + 4) ≤ 4 * ((s : ℤ) + 3) * clusterV k L₀ (s + 1) * x * (n (p' (j + 1)) - n (p' j)) ^ (s + 2) := by
    intro j hj
    have hj_mul : j * M + M = (j + 1) * M := (Nat.succ_mul j M).symm
    have hj1_lt : (j + 1) * M < M * L' := by
      rw [mul_comm M L']
      exact Nat.mul_lt_mul_of_pos_right hj (by omega)
    have hmem_sub : ∀ i < M, p (j * M + i) ∈ S₀ :=
      fun i hi => hp_mem (j * M + i) (by omega)
    have hsep_sub : ∀ i, i + 1 < M → Δ_prev ≤ n (p (j * M + i + 1)) - n (p (j * M + i)) := by
      intro i hi
      have heq : j * M + i + 1 = (j * M + i) + 1 := by omega
      rw [heq]
      exact hp_sep (j * M + i) (by omega)
    have hdiam_sub : n (p (j * M + M - 1)) - n (p (j * M)) ≤ D_max := by
      have h1 := (hp_bounds (j * M) (by omega)).1
      have h2 := (hp_bounds (j * M + M - 1) (by omega)).2
      linarith
    obtain ⟨A_j, v_j, n_c_j, hclus_j⟩ :=
      extract_level_r_cluster_of_sep S₀ n k D_max W_max Δ_prev L₀
        hk hD_max hW_max hΔ_prev hL₀ hbox (s + 1) hW_bound p (j * M)
        hmem_sub hsep_sub hdiam_sub
    have hL_ge : N ≤ n (p (j * M)) := le_trans hL_top (hp_bounds (j * M) (by omega)).1
    have hR_le : n (p (j * M + M - 1)) ≤ 2 * N :=
      le_trans (hp_bounds (j * M + M - 1) (by omega)).2 hR_top
    have hQB_j : Q * (n (p (j * M + M - 1)) - n (p (j * M))) ≤ N := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hQB_top
      have h1 := (hp_bounds (j * M) (by omega)).1
      have h2 := (hp_bounds (j * M + M - 1) (by omega)).2
      linarith
    have hdiam_low := (cluster_diameter_lower_bound S₀ A_j v_j m n n_c_j
      (n (p (j * M))) (n (p (j * M + M - 1))) x h N
      (clusterV k L₀ (s + 1)) (Δ_prev ^ (s + 2)) Q (s + 2) D (clusterC k L₀ (s + 1))
      (by omega) hsD hN hx hh hQ hV_s1 (one_le_pow₀ hΔ_prev)
      hn_S₀ hm_S₀ hL_ge hR_le
      (fun d _ => clusterC_nonneg k L₀ hL₀ (s + 1) d)
      hclus_j hQB_j hQ_C hQ_D
      (by push_cast; exact hM_dom) hh_small).2
    have hstep_ge : n (p (j * M + M - 1)) ≤ n (p ((j + 1) * M)) :=
      hp_mono (j * M + M - 1) ((j + 1) * M) (by omega) hj1_lt
    have h1_le_sub : 1 ≤ n (p (j * M + M - 1)) - n (p (j * M)) := by
      have h0 := hp_sep (j * M) (by omega)
      have h1 := hp_mono (j * M + 1) (j * M + M - 1) (by omega) (by omega)
      linarith
    constructor
    · dsimp [p']
      linarith
    · dsimp [p']
      have hpow : (n (p (j * M + M - 1)) - n (p (j * M))) ^ (s + 2) ≤
          (n (p ((j + 1) * M)) - n (p (j * M))) ^ (s + 2) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (s + 2)
      have hcast : (4 * (((s + 2 : ℕ) : ℤ) + 1) * clusterV k L₀ (s + 1) * x) =
          4 * ((s : ℤ) + 3) * clusterV k L₀ (s + 1) * x := by push_cast; ring
      rw [hcast] at hdiam_low
      exact le_trans hdiam_low (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hB_pos : 1 ≤ 4 * ((s : ℤ) + 3) * clusterV k L₀ (s + 1) * x := by
    have h1 : (1 : ℤ) ≤ 4 * ((s : ℤ) + 3) := by omega
    have h2 : (1 : ℤ) ≤ 4 * ((s : ℤ) + 3) * clusterV k L₀ (s + 1) :=
      mul_le_mul h1 hV_s1 (by norm_num) (by positivity)
    exact mul_le_mul h2 hx (by norm_num) (by positivity)
  obtain ⟨Δ_next, hΔ_next_1, _hΔ_next_le, hΔ_next_min, hΔ_next_root⟩ :=
    exists_nat_root_floor (N ^ (s + 4)) (4 * ((s : ℤ) + 3) * clusterV k L₀ (s + 1) * x) (s + 2)
      (one_le_pow₀ hN) hB_pos (by omega)
  refine ⟨Δ_next, hΔ_next_1, ?_, ?_, ?_, hΔ_next_root⟩
  · intro j hj
    dsimp [p']
    rw [mul_comm M L'] at hp_mem
    exact hp_mem (j * M) (Nat.mul_lt_mul_of_pos_right hj (by omega))
  · intro j hj
    dsimp [p']
    rw [mul_comm M L'] at hp_bounds
    exact hp_bounds (j * M) (Nat.mul_lt_mul_of_pos_right hj (by omega))
  · intro j hj
    exact hΔ_next_min (n (p' (j + 1)) - n (p' j)) (hblock_bound j hj).1 (hblock_bound j hj).2

/-- Remaining sequence length at step `u` of a `m_max`-step thinning chain. -/
def remThinningSize (k D_max W_max : ℕ) (L₀ : ℤ) (m_max u : ℕ) : ℕ :=
  2 * ∏ s ∈ Ico u m_max, clusterSize k D_max W_max L₀ (s + 1)

lemma remThinningSize_eq_mul_succ (k D_max W_max : ℕ) (L₀ : ℤ) {u m_max : ℕ} (hu : u < m_max) :
    remThinningSize k D_max W_max L₀ m_max u =
      clusterSize k D_max W_max L₀ (u + 1) * remThinningSize k D_max W_max L₀ m_max (u + 1) := by
  unfold remThinningSize
  rw [prod_eq_prod_Ico_succ_bot hu]
  ring

lemma remThinningSize_self (k D_max W_max : ℕ) (L₀ : ℤ) (m_max : ℕ) :
    remThinningSize k D_max W_max L₀ m_max m_max = 2 := by
  unfold remThinningSize
  simp

lemma remThinningSize_ge_two (k D_max W_max : ℕ) (L₀ : ℤ) (m_max u : ℕ) :
    2 ≤ remThinningSize k D_max W_max L₀ m_max u := by
  unfold remThinningSize
  have hprod : 0 < ∏ s ∈ Ico u m_max, clusterSize k D_max W_max L₀ (s + 1) := by
    refine prod_pos fun s _ => ?_
    have := clusterSize_ge_two k D_max W_max L₀ (s + 1)
    omega
  omega

/-- **Iterated Multiscale Gap-Thinning Bound (`m_max` Steps)**:
Starting from a `3`-separated sequence `p₀` of length `remThinningSize k D_max W_max L₀ m_max 0`
in `S₀` inside `[L_top, R_top]` (with `Q * (R_top - L_top) ≤ N`), iterating `thinning_one_step`
`m_max` times proves `Q ^ (m_max + 1) * N ^ 2 ≤ 4 * (m_max + 2) * clusterV k L₀ m_max * x`. -/
theorem iterated_thinning_bound {α : Type*} [DecidableEq α]
    (S₀ : Finset α) (m n : α → ℤ) (k D_max W_max D m_max : ℕ)
    (x h N Q L_top R_top L₀ : ℤ)
    (hk : 1 ≤ k) (hD_max : 1 ≤ D_max) (hW_max : 1 ≤ W_max) (hmD : m_max + 1 < D)
    (hN : 1 ≤ N) (hx : 1 ≤ x) (hh : 0 ≤ h) (hQ : 1 ≤ Q) (hL₀ : 1 ≤ L₀)
    (hh_5N : h ≤ 5 * N) (h16h : 16 * h ≤ N ^ 2)
    (hn_S₀ : ∀ i ∈ S₀, N ≤ n i ∧ n i ≤ 2 * N)
    (hm_pos : ∀ i ∈ S₀, 1 ≤ m i)
    (hm_Ioc : ∀ i ∈ S₀, x < m i * (n i) ^ 2 ∧ m i * (n i) ^ 2 ≤ x + h)
    (hL_top : N ≤ L_top) (hR_top : R_top ≤ 2 * N)
    (hQB_top : Q * (R_top - L_top) ≤ N)
    (hD_max_top : R_top - L_top ≤ D_max)
    (hbox : ((k : ℤ) + 1) * (2 * (W_max : ℤ)) * L₀ + 1 < (L₀ + 1) ^ (k + 1))
    (hW_bound : ∀ s < m_max, clusterV k L₀ (s + 1) * (D_max : ℤ) ^ (s + 2) ≤ W_max)
    (hQ_C : ∀ s < m_max, 3 * (∑ d ∈ Ico (s + 3) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * clusterC k L₀ (s + 1) d) ≤ Q)
    (hQ_D : ∀ s < m_max, 3 * clusterV k L₀ (s + 1) * (2 * (D : ℤ) + 2) * N ^ (s + 2) ≤ Q ^ D)
    (hK_lt : ∀ s < m_max, (12 * ((s : ℤ) + 2) * 2 ^ (D + 1) * clusterV k L₀ s * clusterV k L₀ (s + 1) * h) ^ (s + 3) < x)
    (hh_small : ∀ s < m_max, 2 * clusterV k L₀ (s + 1) * 2 ^ (s + 3) * h ≤ N ^ 2)
    (p₀ : ℕ → α)
    (hp₀_mem : ∀ i < remThinningSize k D_max W_max L₀ m_max 0, p₀ i ∈ S₀)
    (hp₀_bounds : ∀ i < remThinningSize k D_max W_max L₀ m_max 0, L_top ≤ n (p₀ i) ∧ n (p₀ i) ≤ R_top)
    (hp₀_sep : ∀ i, i + 1 < remThinningSize k D_max W_max L₀ m_max 0 → 3 ≤ n (p₀ (i + 1)) - n (p₀ i)) :
    Q ^ (m_max + 1) * N ^ 2 ≤ 4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x := by
  have hm_S₀ : ∀ i ∈ S₀, |m i * (n i) ^ 2 - x| ≤ h := by
    intro i hi
    have h1 := hm_Ioc i hi
    rw [abs_le]
    constructor <;> linarith
  have h_ind : ∀ u ≤ m_max,
      let L_u := remThinningSize k D_max W_max L₀ m_max u
      ∃ (p_u : ℕ → α) (Δ_u : ℤ), 1 ≤ Δ_u ∧
        (∀ i < L_u, p_u i ∈ S₀) ∧
        (∀ i < L_u, L_top ≤ n (p_u i) ∧ n (p_u i) ≤ R_top) ∧
        (∀ i, i + 1 < L_u → Δ_u ≤ n (p_u (i + 1)) - n (p_u i)) ∧
        N ^ (u + 3) ≤ 4 * ((u : ℤ) + 2) * clusterV k L₀ u * x * Δ_u ^ (u + 1) := by
    intro u
    induction u with
    | zero =>
      intro _hu
      let L_0 := remThinningSize k D_max W_max L₀ m_max 0
      have hgap_bound : ∀ i, i + 1 < L_0 →
          1 ≤ n (p₀ (i + 1)) - n (p₀ i) ∧
          N ^ 3 ≤ (4 * ((0 : ℤ) + 2) * clusterV k L₀ 0 * x) * (n (p₀ (i + 1)) - n (p₀ i)) ^ 1 := by
        intro i hi
        have hi0 : p₀ i ∈ S₀ := hp₀_mem i (by omega)
        have hi1 : p₀ (i + 1) ∈ S₀ := hp₀_mem (i + 1) hi
        have hsep_i := hp₀_sep i hi
        have h2pt := (two_point_gap_lower_bound m n (p₀ i) (p₀ (i + 1)) x h N
          hN (by linarith) hh_5N (hn_S₀ _ hi0).1 (by linarith) (hn_S₀ _ hi1).2
          (hm_pos _ hi0) (hm_pos _ hi1) (hm_Ioc _ hi0) (hm_Ioc _ hi1)).2
        have h16Nh : 16 * N * h ≤ N ^ 3 := by
          calc 16 * N * h = (16 * h) * N := by ring
            _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_right h16h (by linarith)
            _ = N ^ 3 := by ring
        dsimp [clusterV]
        rw [pow_one]
        constructor <;> linarith
      have hB_pos : 1 ≤ 4 * ((0 : ℤ) + 2) * clusterV k L₀ 0 * x := by
        dsimp [clusterV]; linarith
      obtain ⟨Δ₀, hΔ₀_1, _hΔ₀_le, hΔ₀_min, hΔ₀_root⟩ :=
        exists_nat_root_floor (N ^ 3) (4 * ((0 : ℤ) + 2) * clusterV k L₀ 0 * x) 1
          (one_le_pow₀ hN) hB_pos le_rfl
      exact ⟨p₀, Δ₀, hΔ₀_1, hp₀_mem, hp₀_bounds,
        fun i hi => hΔ₀_min _ (hgap_bound i hi).1 (hgap_bound i hi).2, hΔ₀_root⟩
    | succ s ih =>
      intro hs_le
      obtain ⟨p_s, Δ_s, hΔ_s_1, hp_s_mem, hp_s_bounds, hp_s_sep, hroot_s⟩ :=
        ih (Nat.le_of_succ_le hs_le)
      have hs_lt : s < m_max := hs_le
      have hL_eq := remThinningSize_eq_mul_succ k D_max W_max L₀ hs_lt
      let L' := remThinningSize k D_max W_max L₀ m_max (s + 1)
      have hp_s_mem' : ∀ i < clusterSize k D_max W_max L₀ (s + 1) * L', p_s i ∈ S₀ := by
        intro i hi
        exact hp_s_mem i (by rw [hL_eq]; exact hi)
      have hp_s_bounds' : ∀ i < clusterSize k D_max W_max L₀ (s + 1) * L',
          L_top ≤ n (p_s i) ∧ n (p_s i) ≤ R_top := by
        intro i hi
        exact hp_s_bounds i (by rw [hL_eq]; exact hi)
      have hp_s_sep' : ∀ i, i + 1 < clusterSize k D_max W_max L₀ (s + 1) * L' →
          Δ_s ≤ n (p_s (i + 1)) - n (p_s i) := by
        intro i hi
        exact hp_s_sep i (by rw [hL_eq]; exact hi)
      obtain ⟨Δ_next, hΔ_next_1, hp'_mem, hp'_bounds, hp'_sep, hroot_next⟩ :=
        thinning_one_step S₀ m n k D_max W_max D s L' x h N Q L_top R_top L₀ Δ_s
          hk hD_max hW_max (by omega) hN hx hh hQ hL₀ hΔ_s_1
          hn_S₀ hm_S₀ hL_top hR_top hQB_top hD_max_top hbox
          (hW_bound s hs_lt) (hQ_C s hs_lt) (hQ_D s hs_lt) (hK_lt s hs_lt) (hh_small s hs_lt)
          hroot_s p_s hp_s_mem' hp_s_bounds' hp_s_sep'
      refine ⟨fun j => p_s (j * clusterSize k D_max W_max L₀ (s + 1)), Δ_next,
        hΔ_next_1, hp'_mem, hp'_bounds, hp'_sep, ?_⟩
      push_cast at hroot_next ⊢
      exact hroot_next
  obtain ⟨p_top, Δ_top, hΔ_top_1, _hp_top_mem, hp_top_bounds, hp_top_sep, hroot_top⟩ :=
    h_ind m_max le_rfl
  have hL_top_eq : remThinningSize k D_max W_max L₀ m_max m_max = 2 :=
    remThinningSize_self k D_max W_max L₀ m_max
  have hΔ_le_B : Δ_top ≤ R_top - L_top := by
    have hsep0 : Δ_top ≤ n (p_top 1) - n (p_top 0) :=
      hp_top_sep 0 (by rw [hL_top_eq]; norm_num)
    have hb0 := hp_top_bounds 0 (by rw [hL_top_eq]; norm_num)
    have hb1 := hp_top_bounds 1 (by rw [hL_top_eq]; norm_num)
    linarith
  have hΔ_pow_le : Δ_top ^ (m_max + 1) ≤ (R_top - L_top) ^ (m_max + 1) :=
    pow_le_pow_left₀ (by linarith) hΔ_le_B (m_max + 1)
  have hV_top : 1 ≤ clusterV k L₀ m_max := clusterV_pos k L₀ hL₀ m_max
  have hN_pow_le : N ^ (m_max + 3) ≤
      4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x * (R_top - L_top) ^ (m_max + 1) :=
    le_trans hroot_top (mul_le_mul_of_nonneg_left hΔ_pow_le (by positivity))
  have hQB_pow : Q ^ (m_max + 1) * (R_top - L_top) ^ (m_max + 1) ≤ N ^ (m_max + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hQB_top (m_max + 1)
  have hmul_N : (Q ^ (m_max + 1) * N ^ 2) * N ^ (m_max + 1) ≤
      (4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x) * N ^ (m_max + 1) := by
    calc (Q ^ (m_max + 1) * N ^ 2) * N ^ (m_max + 1)
      _ = Q ^ (m_max + 1) * N ^ (m_max + 3) := by
          have : N ^ 2 * N ^ (m_max + 1) = N ^ (m_max + 3) := by
            rw [← pow_add]
            congr 1
            omega
          rw [mul_assoc, this]
      _ ≤ Q ^ (m_max + 1) * (4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x * (R_top - L_top) ^ (m_max + 1)) :=
          mul_le_mul_of_nonneg_left hN_pow_le (by positivity)
      _ = (4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x) * (Q ^ (m_max + 1) * (R_top - L_top) ^ (m_max + 1)) := by ring
      _ ≤ (4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x) * N ^ (m_max + 1) :=
          mul_le_mul_of_nonneg_left hQB_pow (by positivity)
  exact le_of_mul_le_mul_right hmul_N (pow_pos (by omega : (0 : ℤ) < N) (m_max + 1))

/-- **Top-Level Dyadic Set Cardinality Contraction Bound**:
If a subset `S₀ ⊆ [N, 2N]` of integers has cardinality at least
`3 * (Q_nat * remThinningSize k D_max W_max L₀ m_max 0) + 1`, then extracting a `3`-separated
subsequence and restricting to the minimum-span block of length `remThinningSize ... 0` among
`Q_nat` blocks yields `(Q_nat : ℤ) ^ (m_max + 1) * N ^ 2 ≤ 4 * (m_max + 2) * clusterV k L₀ m_max * x`. -/
theorem dyadic_set_card_bound
    (S₀ : Finset ℕ) (m : ℕ → ℤ) (k D_max W_max D m_max Q_nat : ℕ)
    (x h N L₀ : ℤ)
    (hk : 1 ≤ k) (hD_max : 1 ≤ D_max) (hW_max : 1 ≤ W_max) (hmD : m_max + 1 < D)
    (hN : 1 ≤ N) (hx : 1 ≤ x) (hh : 0 ≤ h) (hQ_nat : 1 ≤ Q_nat) (hL₀ : 1 ≤ L₀)
    (hh_5N : h ≤ 5 * N) (h16h : 16 * h ≤ N ^ 2) (hN_le_D : N ≤ D_max)
    (hn_S₀ : ∀ i ∈ S₀, N ≤ (i : ℤ) ∧ (i : ℤ) ≤ 2 * N)
    (hm_pos : ∀ i ∈ S₀, 1 ≤ m i)
    (hm_Ioc : ∀ i ∈ S₀, x < m i * (i : ℤ) ^ 2 ∧ m i * (i : ℤ) ^ 2 ≤ x + h)
    (hbox : ((k : ℤ) + 1) * (2 * (W_max : ℤ)) * L₀ + 1 < (L₀ + 1) ^ (k + 1))
    (hW_bound : ∀ s < m_max, clusterV k L₀ (s + 1) * (D_max : ℤ) ^ (s + 2) ≤ W_max)
    (hQ_C : ∀ s < m_max, 3 * (∑ d ∈ Ico (s + 3) D, ((d : ℤ) + 1) * 2 ^ (D - 1 - d) * clusterC k L₀ (s + 1) d) ≤ (Q_nat : ℤ))
    (hQ_D : ∀ s < m_max, 3 * clusterV k L₀ (s + 1) * (2 * (D : ℤ) + 2) * N ^ (s + 2) ≤ (Q_nat : ℤ) ^ D)
    (hK_lt : ∀ s < m_max, (12 * ((s : ℤ) + 2) * 2 ^ (D + 1) * clusterV k L₀ s * clusterV k L₀ (s + 1) * h) ^ (s + 3) < x)
    (hh_small : ∀ s < m_max, 2 * clusterV k L₀ (s + 1) * 2 ^ (s + 3) * h ≤ N ^ 2)
    (hcard : 3 * (Q_nat * remThinningSize k D_max W_max L₀ m_max 0) + 1 ≤ S₀.card) :
    (Q_nat : ℤ) ^ (m_max + 1) * N ^ 2 ≤ 4 * ((m_max : ℤ) + 2) * clusterV k L₀ m_max * x := by
  let L_0 := remThinningSize k D_max W_max L₀ m_max 0
  obtain ⟨g, hg_mono, hg_mem⟩ :=
    exists_strictMono_mem_of_le_card (3 * (Q_nat * L_0) + 1) S₀ hcard
  let f : ℕ → ℤ := fun i => (g (3 * i) : ℤ)
  have hf_mem : ∀ i ≤ Q_nat * L_0, g (3 * i) ∈ S₀ := by
    intro i hi
    exact hg_mem (3 * i) (by omega)
  have hf_sep : ∀ i, 3 ≤ f (i + 1) - f i := by
    intro i
    dsimp [f]
    have h1 : g (3 * i) < g (3 * i + 1) := hg_mono (by omega)
    have h2 : g (3 * i + 1) < g (3 * i + 2) := hg_mono (by omega)
    have h3 : g (3 * i + 2) < g (3 * (i + 1)) := hg_mono (by omega)
    omega
  have hf_mono : StrictMono f := by
    intro a b hab
    dsimp [f]
    exact Int.ofNat_lt.2 (hg_mono (by omega))
  obtain ⟨j, hj_mem, hj_min⟩ :=
    exists_min_in_range (fun q => f ((q + 1) * L_0) - f (q * L_0)) Q_nat (by omega)
  have hj_lt : j < Q_nat := mem_range.1 hj_mem
  have hsum_eq : ∑ q ∈ range Q_nat, (f ((q + 1) * L_0) - f (q * L_0)) = f (Q_nat * L_0) - f 0 := by
    have h := sum_subblock_increments f 0 L_0 Q_nat
    simpa using h
  have hf0_bounds := hn_S₀ (g 0) (hf_mem 0 (by omega))
  have hfT_bounds := hn_S₀ (g (3 * (Q_nat * L_0))) (hf_mem (Q_nat * L_0) le_rfl)
  have hsum_le_N : f (Q_nat * L_0) - f 0 ≤ N := by
    dsimp [f]
    linarith
  let L_top : ℤ := f (j * L_0)
  let R_top : ℤ := f ((j + 1) * L_0)
  have hQB_top : (Q_nat : ℤ) * (R_top - L_top) ≤ N := by
    dsimp [L_top, R_top]
    linarith
  have hL_top : N ≤ L_top := (hn_S₀ (g (3 * (j * L_0))) (hf_mem (j * L_0) (by nlinarith))).1
  have hR_top : R_top ≤ 2 * N := (hn_S₀ (g (3 * ((j + 1) * L_0))) (hf_mem ((j + 1) * L_0) (by nlinarith))).2
  have hD_max_top : R_top - L_top ≤ D_max := by
    have h1 : 1 ≤ (Q_nat : ℤ) := by omega
    have h2 : 0 ≤ R_top - L_top := by
      dsimp [L_top, R_top]
      exact sub_nonneg.2 (hf_mono.monotone (by nlinarith))
    have h3 : R_top - L_top ≤ (Q_nat : ℤ) * (R_top - L_top) :=
      le_mul_of_one_le_left h2 h1
    linarith
  let p₀ : ℕ → ℕ := fun i => g (3 * (j * L_0 + i))
  have hp₀_mem : ∀ i < L_0, p₀ i ∈ S₀ := by
    intro i hi
    exact hf_mem (j * L_0 + i) (by nlinarith)
  have hp₀_bounds : ∀ i < L_0, L_top ≤ (p₀ i : ℤ) ∧ (p₀ i : ℤ) ≤ R_top := by
    intro i hi
    have h1 : f (j * L_0) ≤ f (j * L_0 + i) := hf_mono.monotone (by omega)
    have h2 : f (j * L_0 + i) ≤ f ((j + 1) * L_0) := hf_mono.monotone (by nlinarith)
    exact ⟨h1, h2⟩
  have hp₀_sep : ∀ i, i + 1 < L_0 → 3 ≤ (p₀ (i + 1) : ℤ) - (p₀ i : ℤ) := by
    intro i _hi
    have h := hf_sep (j * L_0 + i)
    dsimp [f, p₀] at h ⊢
    have hidx : 3 * (j * L_0 + (i + 1)) = 3 * (j * L_0 + i + 1) := by ring
    rw [hidx]
    exact h
  exact iterated_thinning_bound S₀ m (fun p => (p : ℤ)) k D_max W_max D m_max
    x h N (Q_nat : ℤ) L_top R_top L₀
    hk hD_max hW_max hmD hN hx hh (by omega) hL₀ hh_5N h16h
    hn_S₀ hm_pos hm_Ioc hL_top hR_top hQB_top hD_max_top hbox
    hW_bound hQ_C hQ_D hK_lt hh_small p₀ hp₀_mem hp₀_bounds hp₀_sep

end Erdos208
