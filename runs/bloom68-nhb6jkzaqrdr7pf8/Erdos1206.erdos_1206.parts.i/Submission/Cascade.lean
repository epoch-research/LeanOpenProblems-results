import FormalConjecturesUtil

/-!
# Prime-Free Disjoint Cascade and Hard-Ceiling Fiber Reduction for Erdős Problem 1206
-/

namespace Erdos1206

/-- A finite set `A : Finset ℕ` is cube-Sidon if its cubes have no non-trivial equal pairwise sums. -/
def IsCubeSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma cube_injective : Function.Injective (fun n : ℕ ↦ n ^ 3) := by
  intro a b h
  exact Nat.pow_left_injective (by decide : 3 ≠ 0) h

lemma isCubeSidon_of_subset {A B : Finset ℕ} (hB : IsCubeSidon B) (hAB : A ⊆ B) :
    IsCubeSidon A :=
  fun a ha b hb c hc d hd h ↦ hB a (hAB ha) b (hAB hb) c (hAB hc) d (hAB hd) h

lemma isCubeSidon_of_image_mul {A : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (h : IsCubeSidon (A.image (fun x ↦ m * x))) : IsCubeSidon A := by
  intro a ha b hb c hc d hd heq
  have hma : m * a ∈ A.image (fun x ↦ m * x) := Finset.mem_image_of_mem _ ha
  have hmb : m * b ∈ A.image (fun x ↦ m * x) := Finset.mem_image_of_mem _ hb
  have hmc : m * c ∈ A.image (fun x ↦ m * x) := Finset.mem_image_of_mem _ hc
  have hmd : m * d ∈ A.image (fun x ↦ m * x) := Finset.mem_image_of_mem _ hd
  have heq' : (m * a) ^ 3 + (m * b) ^ 3 = (m * c) ^ 3 + (m * d) ^ 3 := by
    calc (m * a) ^ 3 + (m * b) ^ 3
      _ = m ^ 3 * (a ^ 3 + b ^ 3) := by ring
      _ = m ^ 3 * (c ^ 3 + d ^ 3) := by rw [heq]
      _ = (m * c) ^ 3 + (m * d) ^ 3 := by ring
  rcases h (m * a) hma (m * b) hmb (m * c) hmc (m * d) hmd heq' with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨Nat.eq_of_mul_eq_mul_left hm h1, Nat.eq_of_mul_eq_mul_left hm h2⟩
  · right
    exact ⟨Nat.eq_of_mul_eq_mul_left hm h1, Nat.eq_of_mul_eq_mul_left hm h2⟩

lemma card_image_mul {A : Finset ℕ} {m : ℕ} (hm : 0 < m) :
    (A.image (fun x ↦ m * x)).card = A.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact Nat.eq_of_mul_eq_mul_left hm h

/-- Pulling back a Sidon set of cubes `S ⊆ (Icc 1 N).image (· ^ 3)` to `A ⊆ Icc 1 N`. -/
lemma pullback_cubeSidon {N : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ (Finset.Icc 1 N).image (fun n ↦ n ^ 3))
    (hS_sidon : IsSidon (S : Set ℕ)) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsCubeSidon A ∧ A.card = S.card := by
  let A := (Finset.Icc 1 N).filter (fun n ↦ n ^ 3 ∈ S)
  refine ⟨A, Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb c hc d hd heq
    rw [Finset.mem_filter] at ha hb hc hd
    rcases hS_sidon (a ^ 3) ha.2 (c ^ 3) hc.2 (b ^ 3) hb.2 (d ^ 3) hd.2 heq with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨cube_injective h1, cube_injective h2⟩
    · exact Or.inr ⟨cube_injective h1, cube_injective h2⟩
  · have h_img : A.image (fun n ↦ n ^ 3) = S := by
      ext y
      simp only [A, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxS⟩, rfl⟩
        exact hxS
      · intro hyS
        have hy_icc := hS_sub hyS
        rw [Finset.mem_image] at hy_icc
        rcases hy_icc with ⟨x, hx, rfl⟩
        exact ⟨x, ⟨hx, hyS⟩, rfl⟩
    rw [← h_img]
    exact (Finset.card_image_of_injective A cube_injective).symm

/-- Prime-Free Disjoint Cascade Lemma: within a single stage `B`, if `L` is divisible by every
element of `B`, and `m₁, m₂ > 0` are coprime to `L`, then `m₁ * b₁ = m₂ * b₂` with `b₁, b₂ ∈ B`
implies `m₁ = m₂` and `b₁ = b₂`. -/
lemma same_stage_unique {B : Finset ℕ} {L m₁ m₂ b₁ b₂ : ℕ}
    (hL : ∀ b ∈ B, b ∣ L)
    (hm₁_pos : 0 < m₁)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hm₁ : Nat.Coprime m₁ L) (hm₂ : Nat.Coprime m₂ L)
    (heq : m₁ * b₁ = m₂ * b₂) :
    m₁ = m₂ ∧ b₁ = b₂ := by
  have h_cop₁ : Nat.Coprime m₁ b₂ := hm₁.coprime_dvd_right (hL b₂ hb₂)
  have h_cop₂ : Nat.Coprime m₂ b₁ := hm₂.coprime_dvd_right (hL b₁ hb₁)
  have hdvd₁ : m₁ ∣ m₂ := by
    apply h_cop₁.dvd_of_dvd_mul_right
    exact ⟨b₁, heq.symm⟩
  have hdvd₂ : m₂ ∣ m₁ := by
    apply h_cop₂.dvd_of_dvd_mul_right
    exact ⟨b₂, heq⟩
  have hm_eq : m₁ = m₂ := Nat.dvd_antisymm hdvd₁ hdvd₂
  refine ⟨hm_eq, ?_⟩
  rw [hm_eq] at heq
  exact Nat.eq_of_mul_eq_mul_left (hm_eq ▸ hm₁_pos) heq

/-- Predicate `Hit B L m`: `m` has a divisor `b ∈ B` such that `m / b` is coprime to `L`. -/
def Hit (B : Finset ℕ) (L m : ℕ) : Prop :=
  ∃ b ∈ B, b ∣ m ∧ Nat.Coprime (m / b) L

/-- Cross-stage disjointness: if `b_i ∈ B_i`, `b_r ∈ B_r`, `b_i ∣ L_i`, `b_r ∣ L_r`,
`Coprime L_i L_r`, `Coprime m_r L_r`, and `¬ Hit B_r L_r m_i`, then `m_i * b_i ≠ m_r * b_r`. -/
lemma cross_stage_ne {B_r : Finset ℕ} {L_i L_r m_i m_r b_i b_r : ℕ}
    (hb_r_mem : b_r ∈ B_r)
    (hb_r_pos : 0 < b_r)
    (hb_i_dvd : b_i ∣ L_i) (hb_r_dvd : b_r ∣ L_r)
    (hL_cop : Nat.Coprime L_i L_r)
    (hm_r_cop : Nat.Coprime m_r L_r)
    (h_not_hit : ¬ Hit B_r L_r m_i) :
    m_i * b_i ≠ m_r * b_r := by
  intro heq
  apply h_not_hit
  have h_b_cop : Nat.Coprime b_r b_i :=
    (hL_cop.symm.coprime_dvd_left hb_r_dvd).coprime_dvd_right hb_i_dvd
  have hb_r_dvd_mi : b_r ∣ m_i := by
    apply h_b_cop.dvd_of_dvd_mul_right
    exact ⟨m_r, by linarith⟩
  refine ⟨b_r, hb_r_mem, hb_r_dvd_mi, ?_⟩
  obtain ⟨q, hmi_eq⟩ := hb_r_dvd_mi
  have hq_div : m_i / b_r = q := Nat.mul_div_cancel_left q hb_r_pos ▸ (hmi_eq ▸ rfl)
  rw [hq_div]
  have hq_dvd_mr : q ∣ m_r := by
    have heq2 : b_r * (q * b_i) = b_r * m_r := by
      calc b_r * (q * b_i) = (b_r * q) * b_i := by ring
      _ = m_i * b_i := by rw [← hmi_eq]
      _ = b_r * m_r := by linarith
    have hq_bi : q * b_i = m_r := Nat.eq_of_mul_eq_mul_left hb_r_pos heq2
    exact ⟨b_i, hq_bi.symm⟩
  exact hm_r_cop.coprime_dvd_left hq_dvd_mr

/-- `Hit B L m` is periodic with period `L * L` whenever every `b ∈ B` is positive and divides `L`. -/
lemma hit_add_mul_sq {B : Finset ℕ} {L m k : ℕ}
    (hL_dvd : ∀ b ∈ B, b ∣ L)
    (hB_pos : ∀ b ∈ B, 0 < b) :
    Hit B L (m + k * (L * L)) ↔ Hit B L m := by
  unfold Hit
  refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  have hb_dvd_L : b ∣ L := hL_dvd b hb
  have hb_pos : 0 < b := hB_pos b hb
  obtain ⟨qL, hL_eq⟩ := hb_dvd_L
  have h_mul : k * (L * L) = b * (k * qL * L) := by
    calc k * (L * L) = k * ((b * qL) * L) := by rw [← hL_eq]
    _ = b * (k * qL * L) := by ring
  have hdvd_iff : b ∣ m + k * (L * L) ↔ b ∣ m := by
    rw [h_mul, add_comm m]
    exact Nat.dvd_add_right ⟨k * qL * L, rfl⟩
  rw [hdvd_iff]
  refine and_congr_right fun _h_dvd ↦ ?_
  have h_div : (m + k * (L * L)) / b = m / b + (k * qL) * L := by
    rw [h_mul, Nat.add_mul_div_left _ _ hb_pos]
  rw [h_div]
  exact Nat.coprime_add_mul_right_left (m / b) L (k * qL)

/-- Fiber pullback of `S` along multiplier `γ`: `fiber S B γ = {b ∈ B | γ * b ∈ S}`. -/
def fiber (S B : Finset ℕ) (γ : ℕ) : Finset ℕ :=
  B.filter (fun b ↦ γ * b ∈ S)

lemma fiber_subset (S B : Finset ℕ) (γ : ℕ) : fiber S B γ ⊆ B :=
  Finset.filter_subset _ _

lemma fiber_isCubeSidon {S B : Finset ℕ} {γ : ℕ} (hγ : 0 < γ) (hS : IsCubeSidon S) :
    IsCubeSidon (fiber S B γ) := by
  apply isCubeSidon_of_image_mul hγ
  apply isCubeSidon_of_subset hS
  intro y hy
  rw [Finset.mem_image] at hy
  rcases hy with ⟨b, hb, rfl⟩
  rw [fiber, Finset.mem_filter] at hb
  exact hb.2

lemma card_inter_image_eq_card_fiber {S B : Finset ℕ} {γ : ℕ} (hγ : 0 < γ) :
    (S ∩ B.image (fun b ↦ γ * b)).card = (fiber S B γ).card := by
  have h_eq : S ∩ B.image (fun b ↦ γ * b) = (fiber S B γ).image (fun b ↦ γ * b) := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_image, fiber, Finset.mem_filter]
    constructor
    · rintro ⟨hyS, b, hbB, rfl⟩
      exact ⟨b, ⟨hbB, hyS⟩, rfl⟩
    · rintro ⟨b, ⟨hbB, hyS⟩, rfl⟩
      exact ⟨hyS, b, hbB, rfl⟩
  rw [h_eq, card_image_mul hγ]

/-- Hard-Ceiling Contrapositive (Case 2 Reduction):
If `S ⊆ Γ.biUnion (fun γ ↦ B.image (γ * ·))` and every fiber `γ ∈ Γ` has `(fiber S B γ).card ≤ K`,
and one fiber `γ₀ ∈ Γ` has `(fiber S B γ₀).card + d ≤ K`, then `S.card + d ≤ Γ.card * K`. -/
lemma hard_ceiling_contrapositive {S Γ B : Finset ℕ} {K d γ₀ : ℕ}
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hS_sub : S ⊆ Γ.biUnion (fun γ ↦ B.image (fun b ↦ γ * b)))
    (h_ceil : ∀ γ ∈ Γ, (fiber S B γ).card ≤ K)
    (hγ₀ : γ₀ ∈ Γ)
    (h_drop : (fiber S B γ₀).card + d ≤ K) :
    S.card + d ≤ Γ.card * K := by
  have hS_eq : S = Γ.biUnion (fun γ ↦ S ∩ B.image (fun b ↦ γ * b)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp (hS_sub hx) with ⟨γ, hγ, hxB⟩
      exact ⟨γ, hγ, hx, hxB⟩
    · rintro ⟨γ, _, hx, _⟩
      exact hx
  have h_card_le : S.card ≤ ∑ γ ∈ Γ, (fiber S B γ).card := by
    calc S.card
      _ = (Γ.biUnion (fun γ ↦ S ∩ B.image (fun b ↦ γ * b))).card := by rw [← hS_eq]
      _ ≤ ∑ γ ∈ Γ, (S ∩ B.image (fun b ↦ γ * b)).card := Finset.card_biUnion_le
      _ = ∑ γ ∈ Γ, (fiber S B γ).card := by
          apply Finset.sum_congr rfl
          intro γ hγ
          exact card_inter_image_eq_card_fiber (hγ_pos γ hγ)
  have h_sum_Erase : ∑ γ ∈ Γ, (fiber S B γ).card =
      (fiber S B γ₀).card + ∑ γ ∈ Γ.erase γ₀, (fiber S B γ).card := by
    rw [← Finset.add_sum_erase _ _ hγ₀]
  have h_erase_le : ∑ γ ∈ Γ.erase γ₀, (fiber S B γ).card ≤ (Γ.erase γ₀).card * K := by
    calc ∑ γ ∈ Γ.erase γ₀, (fiber S B γ).card
      _ ≤ ∑ _γ ∈ Γ.erase γ₀, K := by
          apply Finset.sum_le_sum
          intro γ hγ
          exact h_ceil γ (Finset.mem_of_mem_erase hγ)
      _ = (Γ.erase γ₀).card * K := by rw [Finset.sum_const, smul_eq_mul]
  have h_card_Γ : (Γ.erase γ₀).card + 1 = Γ.card := Finset.card_erase_add_one hγ₀
  calc S.card + d
    _ ≤ (fiber S B γ₀).card + ∑ γ ∈ Γ.erase γ₀, (fiber S B γ).card + d := by linarith
    _ = ((fiber S B γ₀).card + d) + ∑ γ ∈ Γ.erase γ₀, (fiber S B γ).card := by ring
    _ ≤ K + (Γ.erase γ₀).card * K := Nat.add_le_add h_drop h_erase_le
    _ = ((Γ.erase γ₀).card + 1) * K := by ring
    _ = Γ.card * K := by rw [h_card_Γ]

/-- Pigeonhole principle for `M` subsets `F i ⊆ B`: if the sum of their cardinalities exceeds `B.card`,
some element `x ∈ B` belongs to `F i` and `F j` for `i < j < M`. -/
lemma pigeonhole_finset_range {B : Finset ℕ} {M : ℕ} {F : ℕ → Finset ℕ}
    (h_sub : ∀ i ∈ Finset.range M, F i ⊆ B)
    (h_sum : B.card < ∑ i ∈ Finset.range M, (F i).card) :
    ∃ i < M, ∃ j < M, i < j ∧ ∃ x ∈ B, x ∈ F i ∧ x ∈ F j := by
  by_contra! h_disj
  have h_pw : (Finset.range M : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hxB : x ∈ B := h_sub i (Finset.mem_range.mpr hi) hxi
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact h_disj i hi j hj hlt x hxB hxi hxj
    · exact hij rfl
    · exact h_disj j hj i hi hgt x hxB hxj hxi
  have h_le : ∑ i ∈ Finset.range M, (F i).card ≤ B.card := by
    rw [← Finset.card_biUnion h_pw]
    apply Finset.card_le_card
    rw [Finset.biUnion_subset]
    exact h_sub
  omega

/-- Column-to-Row Multiplier Cancellation Identity:
If `λ₂ ^ 3 + α ^ 3 * x₁ ^ 3 = λ₁ ^ 3 + α ^ 3 * x₂ ^ 3`, then for any column coordinate `z`,
`(λ₂ * z) ^ 3 + (α * z * x₁) ^ 3 = (λ₁ * z) ^ 3 + (α * z * x₂) ^ 3`. -/
lemma column_to_row_cube_eq {l₁ l₂ α x₁ x₂ z : ℕ}
    (h : l₂ ^ 3 + α ^ 3 * x₁ ^ 3 = l₁ ^ 3 + α ^ 3 * x₂ ^ 3) :
    (l₂ * z) ^ 3 + (α * z * x₁) ^ 3 = (l₁ * z) ^ 3 + (α * z * x₂) ^ 3 := by
  calc (l₂ * z) ^ 3 + (α * z * x₁) ^ 3
    _ = (l₂ ^ 3 + α ^ 3 * x₁ ^ 3) * z ^ 3 := by ring
    _ = (l₁ ^ 3 + α ^ 3 * x₂ ^ 3) * z ^ 3 := by rw [h]
    _ = (l₁ * z) ^ 3 + (α * z * x₂) ^ 3 := by ring

/-- Explicit degree-9 homogeneous multipliers `(g1, g2, g3)` from the 3-multiplication formula on
`X^3 + Y^3 = (x₁^3 + x₂^3) Z^3` satisfying `(g1 * x₁)^3 + (g2 * x₁)^3 = (g3 * x₁)^3 + (g3 * x₂)^3`
and `g1(x, x) = g2(x, x) = g3(x, x) = 9 * x^9`. -/
lemma f3_cube_sum_identity (x₁ x₂ : ℤ) :
    let g₁ := x₁ ^ 9 + 6 * x₁ ^ 6 * x₂ ^ 3 + 3 * x₁ ^ 3 * x₂ ^ 6 - x₂ ^ 9
    let g₂ := x₂ ^ 9 + 6 * x₂ ^ 6 * x₁ ^ 3 + 3 * x₂ ^ 3 * x₁ ^ 6 - x₁ ^ 9
    let g₃ := 3 * x₁ ^ 2 * x₂ * (x₁ ^ 6 + x₁ ^ 3 * x₂ ^ 3 + x₂ ^ 6)
    (g₁ * x₁) ^ 3 + (g₂ * x₁) ^ 3 = (g₃ * x₁) ^ 3 + (g₃ * x₂) ^ 3 := by
  intro g₁ g₂ g₃
  ring

/-- In a single scaled copy `B.image (m * ·)`, if every cube-Sidon subset of `B` has card `≤ K`,
then for any cube-Sidon set `A`, `((B.image (m * ·)) \ A).card ≥ B.card - K`. -/
lemma card_sdiff_scaled_ge {A B : Finset ℕ} {m K : ℕ}
    (hm : 0 < m)
    (hA : IsCubeSidon A)
    (hB_bound : ∀ S ⊆ B, IsCubeSidon S → S.card ≤ K) :
    B.card - K ≤ ((B.image (fun b ↦ m * b)) \ A).card := by
  have h_inter_le : (A ∩ B.image (fun b ↦ m * b)).card ≤ K := by
    rw [card_inter_image_eq_card_fiber hm]
    exact hB_bound (fiber A B m) (fiber_subset A B m) (fiber_isCubeSidon hm hA)
  have h_card_img : (B.image (fun b ↦ m * b)).card = B.card := card_image_mul hm
  have h_part : ((B.image (fun b ↦ m * b)) \ A).card + (A ∩ B.image (fun b ↦ m * b)).card = B.card := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, h_card_img]
  omega

/-- Excluded-Vertex Cascade Inequality:
Given `J` stages `(B i, L i, M i, K i)` satisfying the Prime-Free Disjoint Cascade conditions inside `Icc 1 N`,
any cube-Sidon set `A ⊆ Icc 1 N` satisfies
`A.card + ∑ i ∈ range J, (M i).card * ((B i).card - K i) ≤ N`. -/
lemma excluded_vertex_cascade_ineq {J N : ℕ}
    {B M : ℕ → Finset ℕ} {L K : ℕ → ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_sidon : IsCubeSidon A)
    (hB_pos : ∀ i < J, ∀ b ∈ B i, 0 < b)
    (hB_dvd : ∀ i < J, ∀ b ∈ B i, b ∣ L i)
    (hL_cop : ∀ i < J, ∀ r < i, Nat.Coprime (L i) (L r))
    (hB_bound : ∀ i < J, ∀ S ⊆ B i, IsCubeSidon S → S.card ≤ K i)
    (hM_pos : ∀ i < J, ∀ m ∈ M i, 0 < m)
    (hM_cop : ∀ i < J, ∀ m ∈ M i, Nat.Coprime m (L i))
    (hM_no_hit : ∀ i < J, ∀ m ∈ M i, ∀ r < i, ¬ Hit (B r) (L r) m)
    (hM_in_Icc : ∀ i < J, ∀ m ∈ M i, ∀ b ∈ B i, m * b ∈ Finset.Icc 1 N) :
    A.card + ∑ i ∈ Finset.range J, (M i).card * ((B i).card - K i) ≤ N := by
  let block (i m : ℕ) : Finset ℕ := (B i).image (fun b ↦ m * b) \ A
  let stageUnion (i : ℕ) : Finset ℕ := (M i).biUnion (block i)
  let totalDiff : Finset ℕ := (Finset.range J).biUnion stageUnion
  have h_stage_disj : ∀ i < J, (M i : Set ℕ).PairwiseDisjoint (block i) := by
    intro i hi m₁ hm₁ m₂ hm₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_coe] at hm₁ hm₂
    simp only [block, Finset.mem_sdiff, Finset.mem_image] at hx₁ hx₂
    rcases hx₁.1 with ⟨b₁, hb₁, rfl⟩
    rcases hx₂.1 with ⟨b₂, hb₂, heq⟩
    have h_eq := same_stage_unique (hB_dvd i hi) (hM_pos i hi m₁ hm₁) hb₁ hb₂
      (hM_cop i hi m₁ hm₁) (hM_cop i hi m₂ hm₂) heq.symm
    exact hne h_eq.1
  have h_cross_disj : (Finset.range J : Set ℕ).PairwiseDisjoint stageUnion := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    simp only [stageUnion, Finset.mem_biUnion, block, Finset.mem_sdiff, Finset.mem_image] at hxi hxj
    rcases hxi with ⟨m₁, hm₁, ⟨b₁, hb₁, rfl⟩, _⟩
    rcases hxj with ⟨m₂, hm₂, ⟨b₂, hb₂, heq⟩, _⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact cross_stage_ne hb₁ (hB_pos i hi b₁ hb₁) (hB_dvd j hj b₂ hb₂) (hB_dvd i hi b₁ hb₁)
        (hL_cop j hj i hlt) (hM_cop i hi m₁ hm₁) (hM_no_hit j hj m₂ hm₂ i hlt) heq
    · exact hij rfl
    · exact cross_stage_ne hb₂ (hB_pos j hj b₂ hb₂) (hB_dvd i hi b₁ hb₁) (hB_dvd j hj b₂ hb₂)
        (hL_cop i hi j hgt) (hM_cop j hj m₂ hm₂) (hM_no_hit i hi m₁ hm₁ j hgt) heq.symm
  have h_sum_le : ∑ i ∈ Finset.range J, (M i).card * ((B i).card - K i) ≤ totalDiff.card := by
    rw [show totalDiff.card = ∑ i ∈ Finset.range J, (stageUnion i).card from
      Finset.card_biUnion h_cross_disj]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show (stageUnion i).card = ∑ m ∈ M i, (block i m).card from
      Finset.card_biUnion (h_stage_disj i hi)]
    calc (M i).card * ((B i).card - K i)
      _ = ∑ _m ∈ M i, ((B i).card - K i) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ m ∈ M i, (block i m).card := by
          apply Finset.sum_le_sum
          intro m hm
          exact card_sdiff_scaled_ge (hM_pos i hi m hm) hA_sidon (hB_bound i hi)
  have h_disj_A : Disjoint A totalDiff := by
    rw [Finset.disjoint_left]
    intro x hxA hxD
    simp only [totalDiff, stageUnion, block, Finset.mem_biUnion, Finset.mem_sdiff] at hxD
    rcases hxD with ⟨i, _, m, _, _, hx_not_A⟩
    exact hx_not_A hxA
  have h_union_sub : A ∪ totalDiff ⊆ Finset.Icc 1 N := by
    rw [Finset.union_subset_iff]
    refine ⟨hA_sub, ?_⟩
    intro x hxD
    simp only [totalDiff, stageUnion, block, Finset.mem_biUnion, Finset.mem_sdiff,
      Finset.mem_image] at hxD
    rcases hxD with ⟨i, hi, m, hm, ⟨b, hb, rfl⟩, _⟩
    rw [Finset.mem_range] at hi
    exact hM_in_Icc i hi m hm b hb
  have h_card_union : (A ∪ totalDiff).card ≤ N := by
    calc (A ∪ totalDiff).card
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card h_union_sub
      _ = N := Nat.card_Icc 1 N ▸ by simp
  rw [Finset.card_union_of_disjoint h_disj_A] at h_card_union
  omega

/-- Periodicity Lower Bound: if `P : ℕ → Prop` has period `W > 0`, then on `Icc 1 X` there are
at least `(X / W) * ((Icc 1 W).filter P).card` elements satisfying `P`. -/
lemma card_filter_periodic_ge {W X : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h_per : ∀ m k, P (m + k * W) ↔ P m) :
    (X / W) * ((Finset.Icc 1 W).filter P).card ≤ ((Finset.Icc 1 X).filter P).card := by
  let shift (k : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 W).filter P).image (fun m ↦ m + k * W)
  have h_shift_card : ∀ k, (shift k).card = ((Finset.Icc 1 W).filter P).card := by
    intro k
    apply Finset.card_image_of_injective
    intro a b h
    dsimp at h
    omega
  have h_disj : (Finset.range (X / W) : Set ℕ).PairwiseDisjoint shift := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [shift, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
    rcases hy₁ with ⟨m₁, ⟨⟨hm₁_ge, hm₁_le⟩, _⟩, rfl⟩
    rcases hy₂ with ⟨m₂, ⟨⟨hm₂_ge, hm₂_le⟩, _⟩, heq⟩
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have : m₁ + k₁ * W < m₂ + k₂ * W := by
          calc m₁ + k₁ * W ≤ W + k₁ * W := by omega
          _ = 1 * W + k₁ * W := by ring
          _ = (k₁ + 1) * W := by ring
          _ ≤ k₂ * W := Nat.mul_le_mul_right W hlt
          _ < m₂ + k₂ * W := by omega
        omega
      · rfl
      · have : m₂ + k₂ * W < m₁ + k₁ * W := by
          calc m₂ + k₂ * W ≤ W + k₂ * W := by omega
          _ = 1 * W + k₂ * W := by ring
          _ = (k₂ + 1) * W := by ring
          _ ≤ k₁ * W := Nat.mul_le_mul_right W hgt
          _ < m₁ + k₁ * W := by omega
        omega
    exact hne hk_eq
  have h_sub : (Finset.range (X / W)).biUnion shift ⊆ (Finset.Icc 1 X).filter P := by
    intro y hy
    simp only [shift, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_filter, Finset.mem_Icc] at hy ⊢
    rcases hy with ⟨k, hk, m, ⟨⟨hm_ge, hm_le⟩, hPm⟩, rfl⟩
    refine ⟨⟨by omega, ?_⟩, (h_per m k).mpr hPm⟩
    calc m + k * W ≤ W + k * W := by omega
      _ = (k + 1) * W := by ring
      _ ≤ (X / W) * W := Nat.mul_le_mul_right W hk
      _ ≤ X := Nat.div_mul_le_self X W
  calc (X / W) * ((Finset.Icc 1 W).filter P).card
    _ = ∑ k ∈ Finset.range (X / W), (shift k).card := by
        rw [Finset.sum_congr rfl (fun k _ ↦ h_shift_card k), Finset.sum_const,
          Finset.card_range, smul_eq_mul]
    _ = ((Finset.range (X / W)).biUnion shift).card := (Finset.card_biUnion h_disj).symm
    _ ≤ ((Finset.Icc 1 X).filter P).card := Finset.card_le_card h_sub

lemma periodic_iff_mod {W : ℕ} {P : ℕ → Prop}
    (h_per : ∀ m k, P (m + k * W) ↔ P m) (m : ℕ) :
    P m ↔ P (m % W) := by
  have h := h_per (m % W) (m / W)
  rw [Nat.mod_add_div'] at h
  exact h

lemma card_filter_Icc_eq_range {W : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hW : 0 < W) (h_per : ∀ m k, P (m + k * W) ↔ P m) :
    ((Finset.Icc 1 W).filter P).card = ((Finset.range W).filter P).card := by
  let f (m : ℕ) : ℕ := m % W
  have hf_inj : Set.InjOn f (Finset.Icc 1 W) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    simp only [f] at heq
    rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
    · rw [Nat.mod_self] at heq
      rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
      · rfl
      · rw [Nat.mod_eq_of_lt hb_lt] at heq
        omega
    · rw [Nat.mod_eq_of_lt ha_lt] at heq
      rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
      · rw [Nat.mod_self] at heq
        omega
      · rw [Nat.mod_eq_of_lt hb_lt] at heq
        exact heq
  have hf_img : (Finset.Icc 1 W).image f = Finset.range W := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [f, Finset.mem_image, Finset.mem_range] at hy ⊢
      rcases hy with ⟨m, _, rfl⟩
      exact Nat.mod_lt m hW
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_range, Nat.card_Icc]
      omega
  have h_filter_img : ((Finset.Icc 1 W).filter P).image f = (Finset.range W).filter P := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, ← hf_img]
    constructor
    · rintro ⟨m, ⟨hm, hPm⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, (periodic_iff_mod h_per m).mp hPm⟩
    · rintro ⟨⟨m, hm, rfl⟩, hPfm⟩
      exact ⟨m, ⟨hm, (periodic_iff_mod h_per m).mpr hPfm⟩, rfl⟩
  rw [← h_filter_img]
  exact (Finset.card_image_of_injOn (hf_inj.mono (Finset.filter_subset P (Finset.Icc 1 W)))).symm

/-- For `Coprime W₁ W₂` and `0 < W₂`, `k ↦ (x₁ + k * W₁) % W₂` permutes `range W₂`, so the number
of `k ∈ range W₂` satisfying `P₂ (x₁ + k * W₁)` equals `((range W₂).filter P₂).card`. -/
lemma card_filter_arith_prog_coprime {W₁ W₂ x₁ : ℕ} {P₂ : ℕ → Prop} [DecidablePred P₂]
    (hW₂ : 0 < W₂) (h_cop : Nat.Coprime W₁ W₂)
    (h_per₂ : ∀ m k, P₂ (m + k * W₂) ↔ P₂ m) :
    ((Finset.range W₂).filter (fun k ↦ P₂ (x₁ + k * W₁))).card =
      ((Finset.range W₂).filter P₂).card := by
  let f (k : ℕ) : ℕ := (x₁ + k * W₁) % W₂
  have hf_inj : Set.InjOn f (Finset.range W₂) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have h_mod : (x₁ + k₁ * W₁) ≡ (x₁ + k₂ * W₁) [MOD W₂] := heq
    have h_mul_mod : k₁ * W₁ ≡ k₂ * W₁ [MOD W₂] := Nat.ModEq.add_left_cancel' x₁ h_mod
    have h_k_mod : k₁ ≡ k₂ [MOD W₂] :=
      Nat.ModEq.cancel_right_of_coprime h_cop.symm h_mul_mod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at h_k_mod
    exact h_k_mod
  have hf_img : (Finset.range W₂).image f = Finset.range W₂ := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [f, Finset.mem_image, Finset.mem_range] at hy ⊢
      rcases hy with ⟨k, _, rfl⟩
      exact Nat.mod_lt _ hW₂
    · rw [Finset.card_image_of_injOn hf_inj]
  have h_filter_img :
      ((Finset.range W₂).filter (fun k ↦ P₂ (x₁ + k * W₁))).image f =
        (Finset.range W₂).filter P₂ := by
    conv_rhs => rw [← hf_img]
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk, hPk⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, (periodic_iff_mod h_per₂ (x₁ + k * W₁)).mp hPk⟩
    · rintro ⟨⟨k, hk, rfl⟩, hPfk⟩
      exact ⟨k, ⟨hk, (periodic_iff_mod h_per₂ (x₁ + k * W₁)).mpr hPfk⟩, rfl⟩
  rw [← h_filter_img]
  exact (Finset.card_image_of_injOn
    (hf_inj.mono (Finset.filter_subset _ (Finset.range W₂)))).symm

/-- CRT Product Counting Lemma for two coprime periods `W₁` and `W₂` on `Icc 1 (W₁ * W₂)`. -/
lemma card_filter_coprime_periods {W₁ W₂ : ℕ} {P₁ P₂ : ℕ → Prop}
    [DecidablePred P₁] [DecidablePred P₂]
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (h_cop : Nat.Coprime W₁ W₂)
    (h_per₁ : ∀ m k, P₁ (m + k * W₁) ↔ P₁ m)
    (h_per₂ : ∀ m k, P₂ (m + k * W₂) ↔ P₂ m) :
    ((Finset.Icc 1 (W₁ * W₂)).filter (fun m ↦ P₁ m ∧ P₂ m)).card =
      ((Finset.Icc 1 W₁).filter P₁).card * ((Finset.Icc 1 W₂).filter P₂).card := by
  have h_per₁₂ : ∀ m k, (P₁ (m + k * (W₁ * W₂)) ∧ P₂ (m + k * (W₁ * W₂))) ↔ (P₁ m ∧ P₂ m) := by
    intro m k
    have h1 : P₁ (m + k * (W₁ * W₂)) ↔ P₁ m := by
      rw [show k * (W₁ * W₂) = (k * W₂) * W₁ by ring]
      exact h_per₁ m (k * W₂)
    have h2 : P₂ (m + k * (W₁ * W₂)) ↔ P₂ m := by
      rw [show k * (W₁ * W₂) = (k * W₁) * W₂ by ring]
      exact h_per₂ m (k * W₁)
    exact and_congr h1 h2
  rw [card_filter_Icc_eq_range (Nat.mul_pos hW₁ hW₂) h_per₁₂,
      card_filter_Icc_eq_range hW₁ h_per₁,
      card_filter_Icc_eq_range hW₂ h_per₂]
  let fiberProg (x₁ : ℕ) : Finset ℕ :=
    ((Finset.range W₂).filter (fun k ↦ P₂ (x₁ + k * W₁))).image (fun k ↦ x₁ + k * W₁)
  have h_disj : ((Finset.range W₁).filter P₁ : Set ℕ).PairwiseDisjoint fiberProg := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    simp only [fiberProg, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
    rcases hy₁ with ⟨k₁, _, rfl⟩
    rcases hy₂ with ⟨k₂, _, heq⟩
    have h_mod := congr_arg (· % W₁) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at h_mod
    exact hne h_mod.symm
  have h_eq : (Finset.range (W₁ * W₂)).filter (fun m ↦ P₁ m ∧ P₂ m) =
      ((Finset.range W₁).filter P₁).biUnion fiberProg := by
    ext y
    simp only [fiberProg, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨hy_lt, hP₁y, hP₂y⟩
      refine ⟨y % W₁, ⟨Nat.mod_lt y hW₁, (periodic_iff_mod h_per₁ y).mp hP₁y⟩,
        y / W₁, ⟨(Nat.div_lt_iff_lt_mul hW₁).mpr (by linarith), ?_⟩, Nat.mod_add_div' y W₁⟩
      rw [Nat.mod_add_div']
      exact hP₂y
    · rintro ⟨x₁, ⟨hx₁_lt, hP₁x₁⟩, k, ⟨hk_lt, hP₂⟩, rfl⟩
      refine ⟨?_, (h_per₁ x₁ k).mpr hP₁x₁, hP₂⟩
      calc x₁ + k * W₁ < W₁ + k * W₁ := by omega
        _ = (k + 1) * W₁ := by ring
        _ ≤ W₂ * W₁ := Nat.mul_le_mul_right W₁ hk_lt
        _ = W₁ * W₂ := by ring
  rw [h_eq, Finset.card_biUnion h_disj]
  have h_card_prog : ∀ x₁ ∈ (Finset.range W₁).filter P₁,
      (fiberProg x₁).card = ((Finset.range W₂).filter P₂).card := by
    intro x₁ _
    have h_inj : Function.Injective (fun k ↦ x₁ + k * W₁) := by
      intro a b h
      dsimp at h
      have h_mul : a * W₁ = b * W₁ := by omega
      exact Nat.eq_of_mul_eq_mul_right hW₁ h_mul
    rw [Finset.card_image_of_injective _ h_inj]
    exact card_filter_arith_prog_coprime hW₂ h_cop h_per₂
  rw [Finset.sum_congr rfl h_card_prog, Finset.sum_const, smul_eq_mul]

/-- Exact Period-Multiple Counting Lemma: if `P : ℕ → Prop` has period `W > 0`, then on `Icc 1 (q * W)`
there are exactly `q * ((Icc 1 W).filter P).card` elements satisfying `P`. -/
lemma card_filter_periodic_mul_eq {W q : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hW : 0 < W) (h_per : ∀ m k, P (m + k * W) ↔ P m) :
    ((Finset.Icc 1 (q * W)).filter P).card = q * ((Finset.Icc 1 W).filter P).card := by
  have h_per_qW : ∀ m k, P (m + k * (q * W)) ↔ P m := by
    intro m k
    rw [show k * (q * W) = (k * q) * W by ring]
    exact h_per m (k * q)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [card_filter_Icc_eq_range (Nat.mul_pos hq hW) h_per_qW,
      card_filter_Icc_eq_range hW h_per]
  let shift (k : ℕ) : Finset ℕ :=
    ((Finset.range W).filter P).image (fun m ↦ m + k * W)
  have h_disj : (Finset.range q : Set ℕ).PairwiseDisjoint shift := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [shift, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂
    rcases hy₁ with ⟨m₁, ⟨hm₁_lt, _⟩, rfl⟩
    rcases hy₂ with ⟨m₂, ⟨hm₂_lt, _⟩, heq⟩
    have h_div := congr_arg (· / W) heq
    rw [Nat.add_mul_div_right _ _ hW, Nat.add_mul_div_right _ _ hW,
        Nat.div_eq_of_lt hm₁_lt, Nat.div_eq_of_lt hm₂_lt, zero_add, zero_add] at h_div
    exact hne h_div.symm
  have h_eq : (Finset.range (q * W)).filter P = (Finset.range q).biUnion shift := by
    ext y
    simp only [shift, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hy_lt, hPy⟩
      refine ⟨y / W, (Nat.div_lt_iff_lt_mul hW).mpr hy_lt, y % W,
        ⟨Nat.mod_lt y hW, (periodic_iff_mod h_per y).mp hPy⟩, Nat.mod_add_div' y W⟩
    · rintro ⟨k, hk_lt, m, ⟨hm_lt, hPm⟩, rfl⟩
      refine ⟨?_, (h_per m k).mpr hPm⟩
      calc m + k * W < W + k * W := by omega
        _ = (k + 1) * W := by ring
        _ ≤ q * W := Nat.mul_le_mul_right W hk_lt
  rw [h_eq, Finset.card_biUnion h_disj]
  have h_card : ∀ k ∈ Finset.range q, (shift k).card = ((Finset.range W).filter P).card := by
    intro k _
    apply Finset.card_image_of_injective
    intro a b h
    dsimp at h
    omega
  rw [Finset.sum_congr rfl h_card, Finset.sum_const, Finset.card_range, smul_eq_mul]

instance instDecidablePredHit (B : Finset ℕ) (L : ℕ) : DecidablePred (Hit B L) :=
  fun m ↦ inferInstanceAs (Decidable (∃ b ∈ B, b ∣ m ∧ Nat.Coprime (m / b) L))

/-- Exact Count of `Hit B L` on `Icc 1 (L * L)`:
By `same_stage_unique`, the representations `m = q * b` with `b ∈ B` and `Coprime q L` are
pairwise disjoint across `b ∈ B`, so the count of `Hit B L` in `Icc 1 (L * L)` is
`∑ b ∈ B, (L / b) * ((Icc 1 L).filter (Nat.Coprime · L)).card`. -/
lemma card_filter_hit_eq {B : Finset ℕ} {L : ℕ}
    (hL : 0 < L)
    (hB_pos : ∀ b ∈ B, 0 < b)
    (hB_dvd : ∀ b ∈ B, b ∣ L) :
    ((Finset.Icc 1 (L * L)).filter (Hit B L)).card =
      ∑ b ∈ B, (L / b) * ((Finset.Icc 1 L).filter (fun q ↦ Nat.Coprime q L)).card := by
  let hitFiber (b : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 ((L / b) * L)).filter (fun q ↦ Nat.Coprime q L)).image (fun q ↦ q * b)
  have h_disj : (B : Set ℕ).PairwiseDisjoint hitFiber := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [Finset.mem_coe] at hb₁ hb₂
    simp only [hitFiber, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    rcases hm₁ with ⟨q₁, ⟨⟨hq₁_ge, _⟩, hq₁_cop⟩, rfl⟩
    rcases hm₂ with ⟨q₂, ⟨⟨_, _⟩, hq₂_cop⟩, heq⟩
    have h_eq := same_stage_unique hB_dvd hq₁_ge hb₁ hb₂ hq₁_cop hq₂_cop heq.symm
    exact hne h_eq.2
  have h_eq : (Finset.Icc 1 (L * L)).filter (Hit B L) = B.biUnion hitFiber := by
    ext m
    simp only [hitFiber, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_image, Hit]
    constructor
    · rintro ⟨⟨hm_ge, hm_le⟩, b, hb, hb_dvd_m, h_cop⟩
      have hb_pos : 0 < b := hB_pos b hb
      have h_mul_div : (m / b) * b = m := Nat.div_mul_cancel hb_dvd_m
      have hq_ge : 1 ≤ m / b := by
        by_contra! h_zero
        have h_eq_z : m / b = 0 := Nat.lt_one_iff.mp h_zero
        rw [h_eq_z, zero_mul] at h_mul_div
        omega
      have hq_le : m / b ≤ (L / b) * L := by
        have hL_mul : (L / b) * b = L := Nat.div_mul_cancel (hB_dvd b hb)
        have h_le_mul : (m / b) * b ≤ ((L / b) * L) * b := by
          calc (m / b) * b = m := h_mul_div
            _ ≤ L * L := hm_le
            _ = ((L / b) * b) * L := by rw [hL_mul]
            _ = ((L / b) * L) * b := by ring
        exact Nat.le_of_mul_le_mul_right h_le_mul hb_pos
      exact ⟨b, hb, m / b, ⟨⟨hq_ge, hq_le⟩, h_cop⟩, h_mul_div⟩
    · rintro ⟨b, hb, q, ⟨⟨hq_ge, hq_le⟩, h_cop⟩, rfl⟩
      have hb_pos : 0 < b := hB_pos b hb
      have hL_mul : (L / b) * b = L := Nat.div_mul_cancel (hB_dvd b hb)
      have hm_ge : 1 ≤ q * b := Nat.mul_pos hq_ge hb_pos
      have hm_le : q * b ≤ L * L := by
        calc q * b ≤ ((L / b) * L) * b := Nat.mul_le_mul_right b hq_le
          _ = ((L / b) * b) * L := by ring
          _ = L * L := by rw [hL_mul]
      refine ⟨⟨hm_ge, hm_le⟩, b, hb, ⟨q, by ring⟩, ?_⟩
      rw [Nat.mul_div_cancel q hb_pos]
      exact h_cop
  rw [h_eq, Finset.card_biUnion h_disj]
  apply Finset.sum_congr rfl
  intro b hb
  have hb_pos : 0 < b := hB_pos b hb
  have h_inj : Function.Injective (fun q ↦ q * b) := by
    intro x y h
    dsimp at h
    exact Nat.eq_of_mul_eq_mul_right hb_pos h
  rw [Finset.card_image_of_injective _ h_inj]
  have h_cop_per : ∀ m k, Nat.Coprime (m + k * L) L ↔ Nat.Coprime m L :=
    fun m k ↦ Nat.coprime_add_mul_right_left m L k
  exact card_filter_periodic_mul_eq hL h_cop_per

/-- Viète / Elliptic Doubling Degree-4 Identity:
`(u * (2 * v^3 - u^3))^3 - (v * (2 * u^3 - v^3))^3 = (v^3 + u^3)^3 * (v^3 - u^3)`. -/
lemma degree4_cube_diff_identity (u v : ℤ) :
    (u * (2 * v ^ 3 - u ^ 3)) ^ 3 - (v * (2 * u ^ 3 - v ^ 3)) ^ 3 =
      (v ^ 3 + u ^ 3) ^ 3 * (v ^ 3 - u ^ 3) := by
  ring

/-- Midpoint-Halfwidth Cube-Difference Factorization Identity:
For all `k, m, X, Y, Z : ℤ`, the difference between the two scaled cube differences
equals `2 * k^3 * m^3 * Z * (12 * X * Y - (k^6 - m^6) * Z^2)`. -/
lemma midpoint_halfwidth_cube_diff_identity (k m X Y Z : ℤ) :
    (k * (X + Y + m ^ 3 * Z)) ^ 3 + (m * (X - Y - k ^ 3 * Z)) ^ 3 -
      ((k * (X + Y - m ^ 3 * Z)) ^ 3 + (m * (X - Y + k ^ 3 * Z)) ^ 3) =
      2 * k ^ 3 * m ^ 3 * Z * (12 * X * Y - (k ^ 6 - m ^ 6) * Z ^ 2) := by
  ring

/-- Any cube-Sidon subset `S` of a 4-edge `{a, c, d, b}` with `a < c < d < b` and
`a^3 + b^3 = c^3 + d^3` has cardinality at most 3. -/
lemma four_edge_card_le_three {a c d b : ℕ} {S : Finset ℕ}
    (hlt₁ : a < c) (hlt₂ : c < d) (hlt₃ : d < b)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hS_sub : S ⊆ ({a, c, d, b} : Finset ℕ))
    (hS_sidon : IsCubeSidon S) :
    S.card ≤ 3 := by
  by_contra! h_gt
  have h_card4 : ({a, c, d, b} : Finset ℕ).card ≤ 4 := by
    calc ({a, c, d, b} : Finset ℕ).card
      _ ≤ ({c, d, b} : Finset ℕ).card + 1 := Finset.card_insert_le a _
      _ ≤ ({d, b} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le c _
      _ ≤ ({b} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le d _
      _ = 4 := by simp
  have h_eq : S = {a, c, d, b} :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  have ha : a ∈ S := by rw [h_eq]; simp
  have hc : c ∈ S := by rw [h_eq]; simp
  have hd : d ∈ S := by rw [h_eq]; simp
  have hb : b ∈ S := by rw [h_eq]; simp
  rcases hS_sidon a ha b hb c hc d hd heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- 3-Partition Invariant Law (Threshold 3):
If `S ⊆ {a, c, d, b}` has `3 ≤ S.card`, then `S` contains a pair from each of the 3 matchings:
`({a, b}` or `{c, d})`, `({a, c}` or `{d, b})`, and `({a, d}` or `{c, b})`. -/
lemma four_edge_card_three_invariants {a c d b : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ ({a, c, d, b} : Finset ℕ))
    (hS_card : 3 ≤ S.card) :
    ((a ∈ S ∧ b ∈ S) ∨ (c ∈ S ∧ d ∈ S)) ∧
    ((a ∈ S ∧ c ∈ S) ∨ (d ∈ S ∧ b ∈ S)) ∧
    ((a ∈ S ∧ d ∈ S) ∨ (c ∈ S ∧ b ∈ S)) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h1
    have h_le : S.card ≤ 2 := by
      by_cases ha : a ∈ S
      · have hb : b ∉ S := h1.1 ha
        by_cases hc : c ∈ S
        · have hd : d ∉ S := h1.2 hc
          have h_sub : S ⊆ {a, c} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · simp
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact (hd hx).elim
                · rw [Finset.mem_singleton] at hx3; subst hx3; exact (hb hx).elim
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
        · have h_sub : S ⊆ {a, d} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (hc hx).elim
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · simp
                · rw [Finset.mem_singleton] at hx3; subst hx3; exact (hb hx).elim
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
      · by_cases hc : c ∈ S
        · have hd : d ∉ S := h1.2 hc
          have h_sub : S ⊆ {c, b} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · exact (ha hx).elim
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · simp
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact (hd hx).elim
                · rw [Finset.mem_singleton] at hx3; subst hx3; simp
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
        · have h_sub : S ⊆ {d, b} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · exact (ha hx).elim
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (hc hx).elim
              · exact hx2
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
    omega
  · by_contra! h2
    have h_le : S.card ≤ 2 := by
      by_cases ha : a ∈ S
      · have hc : c ∉ S := h2.1 ha
        by_cases hd : d ∈ S
        · have hb : b ∉ S := h2.2 hd
          have h_sub : S ⊆ {a, d} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (hc hx).elim
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · simp
                · rw [Finset.mem_singleton] at hx3; subst hx3; exact (hb hx).elim
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
        · have h_sub : S ⊆ {a, b} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (hc hx).elim
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact (hd hx).elim
                · rw [Finset.mem_singleton] at hx3; subst hx3; simp
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
      · by_cases hd : d ∈ S
        · have hb : b ∉ S := h2.2 hd
          have h_sub : S ⊆ {c, d} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · exact (ha hx).elim
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · simp
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · simp
                · rw [Finset.mem_singleton] at hx3; subst hx3; exact (hb hx).elim
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
        · have h_sub : S ⊆ {c, b} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · exact (ha hx).elim
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · simp
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact (hd hx).elim
                · rw [Finset.mem_singleton] at hx3; subst hx3; simp
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
    omega
  · by_contra! h3
    have h_le : S.card ≤ 2 := by
      by_cases ha : a ∈ S
      · have hd : d ∉ S := h3.1 ha
        by_cases hc : c ∈ S
        · have hb : b ∉ S := h3.2 hc
          have h_sub : S ⊆ {a, c} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · simp
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact (hd hx).elim
                · rw [Finset.mem_singleton] at hx3; subst hx3; exact (hb hx).elim
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
        · have h_sub : S ⊆ {a, b} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · simp
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (hc hx).elim
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · exact (hd hx).elim
                · rw [Finset.mem_singleton] at hx3; subst hx3; simp
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
      · by_cases hc : c ∈ S
        · have hb : b ∉ S := h3.2 hc
          have h_sub : S ⊆ {c, d} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · exact (ha hx).elim
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · simp
              · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                · simp
                · rw [Finset.mem_singleton] at hx3; subst hx3; exact (hb hx).elim
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
        · have h_sub : S ⊆ {d, b} := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1
            · exact (ha hx).elim
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact (hc hx).elim
              · exact hx2
          exact (Finset.card_le_card h_sub).trans (Finset.card_le_two)
    omega

/-- 3-Partition Invariant Law (Threshold 1):
If `S ⊆ {a, c, d, b}` avoids all 3 matchings, then `S.card ≤ 1`. -/
lemma four_edge_card_le_one_of_invariants_forbidden {a c d b : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ ({a, c, d, b} : Finset ℕ))
    (h_no_sum : ¬ ((a ∈ S ∧ b ∈ S) ∨ (c ∈ S ∧ d ∈ S)))
    (h_no_diff1 : ¬ ((a ∈ S ∧ c ∈ S) ∨ (d ∈ S ∧ b ∈ S)))
    (h_no_diff2 : ¬ ((a ∈ S ∧ d ∈ S) ∨ (c ∈ S ∧ b ∈ S))) :
    S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  rcases Finset.mem_insert.mp (hS_sub hx) with rfl | hx1 <;>
  rcases Finset.mem_insert.mp (hS_sub hy) with rfl | hy1
  · rfl
  · rcases Finset.mem_insert.mp hy1 with rfl | hy2
    · exact (h_no_diff1 (Or.inl ⟨hx, hy⟩)).elim
    · rcases Finset.mem_insert.mp hy2 with rfl | hy3
      · exact (h_no_diff2 (Or.inl ⟨hx, hy⟩)).elim
      · rw [Finset.mem_singleton] at hy3; subst hy3
        exact (h_no_sum (Or.inl ⟨hx, hy⟩)).elim
  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
    · exact (h_no_diff1 (Or.inl ⟨hy, hx⟩)).elim
    · rcases Finset.mem_insert.mp hx2 with rfl | hx3
      · exact (h_no_diff2 (Or.inl ⟨hy, hx⟩)).elim
      · rw [Finset.mem_singleton] at hx3; subst hx3
        exact (h_no_sum (Or.inl ⟨hy, hx⟩)).elim
  · rcases Finset.mem_insert.mp hx1 with rfl | hx2 <;>
    rcases Finset.mem_insert.mp hy1 with rfl | hy2
    · rfl
    · rcases Finset.mem_insert.mp hy2 with rfl | hy3
      · exact (h_no_sum (Or.inr ⟨hx, hy⟩)).elim
      · rw [Finset.mem_singleton] at hy3; subst hy3
        exact (h_no_diff2 (Or.inr ⟨hx, hy⟩)).elim
    · rcases Finset.mem_insert.mp hx2 with rfl | hx3
      · exact (h_no_sum (Or.inr ⟨hy, hx⟩)).elim
      · rw [Finset.mem_singleton] at hx3; subst hx3
        exact (h_no_diff2 (Or.inr ⟨hy, hx⟩)).elim
    · rcases Finset.mem_insert.mp hx2 with rfl | hx3 <;>
      rcases Finset.mem_insert.mp hy2 with rfl | hy3
      · rfl
      · rw [Finset.mem_singleton] at hy3; subst hy3
        exact (h_no_diff1 (Or.inr ⟨hx, hy⟩)).elim
      · rw [Finset.mem_singleton] at hx3; subst hx3
        exact (h_no_diff1 (Or.inr ⟨hy, hx⟩)).elim
      · rw [Finset.mem_singleton] at hx3 hy3; subst hx3 hy3; rfl


/-- Universal Cube-Sum Injectivity on ordered pairs in a cube-Sidon set `S`. -/
lemma cube_sum_injOn_of_isCubeSidon {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₂ : b₂ ∈ S)
    (hle₁ : a₁ ≤ b₁) (hle₂ : a₂ ≤ b₂)
    (heq : a₁ ^ 3 + b₁ ^ 3 = a₂ ^ 3 + b₂ ^ 3) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hS a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

/-- Universal Cube-Difference Injectivity on strictly ordered pairs in a cube-Sidon set `S`:
even if `{a₁, b₁}` and `{a₂, b₂}` share an endpoint (`b₁ = a₂` or `b₂ = a₁`), `IsCubeSidon S`
still forces `a₁ = a₂` and `b₁ = b₂`. -/
lemma cube_diff_injOn_of_isCubeSidon {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ S) (hb₁ : b₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₂ : b₂ ∈ S)
    (hlt₁ : a₁ < b₁) (hlt₂ : a₂ < b₂)
    (heq : b₁ ^ 3 - a₁ ^ 3 = b₂ ^ 3 - a₂ ^ 3) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hle₁ : a₁ ^ 3 ≤ b₁ ^ 3 := Nat.pow_le_pow_left (le_of_lt hlt₁) 3
  have hle₂ : a₂ ^ 3 ≤ b₂ ^ 3 := Nat.pow_le_pow_left (le_of_lt hlt₂) 3
  have h_sum : b₁ ^ 3 + a₂ ^ 3 = b₂ ^ 3 + a₁ ^ 3 := by omega
  rcases hS b₁ hb₁ a₂ ha₂ b₂ hb₂ a₁ ha₁ h_sum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

/-- 3-Partition Invariant Law (Threshold 2):
If `S ⊆ {a, c, d, b}` avoids at least one of the 3 matchings, then `S.card ≤ 2`. -/
lemma four_edge_card_le_two_of_invariant_forbidden {a c d b : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ ({a, c, d, b} : Finset ℕ))
    (h_forb : ¬ ((a ∈ S ∧ b ∈ S) ∨ (c ∈ S ∧ d ∈ S)) ∨
              ¬ ((a ∈ S ∧ c ∈ S) ∨ (d ∈ S ∧ b ∈ S)) ∨
              ¬ ((a ∈ S ∧ d ∈ S) ∨ (c ∈ S ∧ b ∈ S))) :
    S.card ≤ 2 := by
  by_contra! h_gt
  have h_inv := four_edge_card_three_invariants hS_sub h_gt
  rcases h_forb with h1 | h2 | h3
  · exact h1 h_inv.1
  · exact h2 h_inv.2.1
  · exact h3 h_inv.2.2

/-- If two disjoint 4-edges `{a₁, c₁, d₁, b₁}` and `{a₂, c₂, d₂, b₂}` share the same positive
`Δ₁`-invariant `c₁^3 - a₁^3 = b₁^3 - d₁^3 = c₂^3 - a₂^3 = b₂^3 - d₂^3`, then a cube-Sidon set `S`
cannot intersect both 4-edges in 3 or more elements. -/
lemma not_both_card_three_of_shared_diff1 {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ Δ : ℕ}
    (hlt₁₁ : a₁ < c₁) (hlt₁₂ : d₁ < b₁)
    (hlt₂₁ : a₂ < c₂) (hlt₂₂ : d₂ < b₂)
    (hΔ₁₁ : c₁ ^ 3 - a₁ ^ 3 = Δ) (hΔ₁₂ : b₁ ^ 3 - d₁ ^ 3 = Δ)
    (hΔ₂₁ : c₂ ^ 3 - a₂ ^ 3 = Δ) (hΔ₂₂ : b₂ ^ 3 - d₂ ^ 3 = Δ)
    (h_disj : Disjoint ({a₁, c₁, d₁, b₁} : Finset ℕ) ({a₂, c₂, d₂, b₂} : Finset ℕ)) :
    ¬ (3 ≤ (S ∩ {a₁, c₁, d₁, b₁}).card ∧ 3 ≤ (S ∩ {a₂, c₂, d₂, b₂}).card) := by
  rintro ⟨hc₁, hc₂⟩
  have h_inv₁ := (four_edge_card_three_invariants Finset.inter_subset_right hc₁).2.1
  have h_inv₂ := (four_edge_card_three_invariants Finset.inter_subset_right hc₂).2.1
  obtain ⟨u₁, v₁, hu₁S, hv₁S, hu₁E, hv₁E, hlt₁, hdiff₁⟩ :
      ∃ u₁ v₁, u₁ ∈ S ∧ v₁ ∈ S ∧ u₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧
        v₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧ u₁ < v₁ ∧ v₁ ^ 3 - u₁ ^ 3 = Δ := by
    rcases h_inv₁ with ⟨ha₁, hc₁'⟩ | ⟨hd₁, hb₁⟩
    · rw [Finset.mem_inter] at ha₁ hc₁'
      exact ⟨a₁, c₁, ha₁.1, hc₁'.1, ha₁.2, hc₁'.2, hlt₁₁, hΔ₁₁⟩
    · rw [Finset.mem_inter] at hd₁ hb₁
      exact ⟨d₁, b₁, hd₁.1, hb₁.1, hd₁.2, hb₁.2, hlt₁₂, hΔ₁₂⟩
  obtain ⟨u₂, v₂, hu₂S, hv₂S, hu₂E, hv₂E, hlt₂, hdiff₂⟩ :
      ∃ u₂ v₂, u₂ ∈ S ∧ v₂ ∈ S ∧ u₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧
        v₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧ u₂ < v₂ ∧ v₂ ^ 3 - u₂ ^ 3 = Δ := by
    rcases h_inv₂ with ⟨ha₂, hc₂'⟩ | ⟨hd₂, hb₂⟩
    · rw [Finset.mem_inter] at ha₂ hc₂'
      exact ⟨a₂, c₂, ha₂.1, hc₂'.1, ha₂.2, hc₂'.2, hlt₂₁, hΔ₂₁⟩
    · rw [Finset.mem_inter] at hd₂ hb₂
      exact ⟨d₂, b₂, hd₂.1, hb₂.1, hd₂.2, hb₂.2, hlt₂₂, hΔ₂₂⟩
  have h_eq := cube_diff_injOn_of_isCubeSidon hS hu₁S hv₁S hu₂S hv₂S hlt₁ hlt₂
    (hdiff₁.trans hdiff₂.symm)
  rw [Finset.disjoint_left] at h_disj
  exact h_disj hu₁E (h_eq.1 ▸ hu₂E)

/-- If two disjoint 4-edges `{a₁, c₁, d₁, b₁}` and `{a₂, c₂, d₂, b₂}` share the same
`Σ₀`-invariant `a₁^3 + b₁^3 = c₁^3 + d₁^3 = a₂^3 + b₂^3 = c₂^3 + d₂^3`, then a cube-Sidon set `S`
cannot intersect both 4-edges in 3 or more elements. -/
lemma not_both_card_three_of_shared_sum0 {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ s₀ : ℕ}
    (hle₁₁ : a₁ ≤ b₁) (hle₁₂ : c₁ ≤ d₁)
    (hle₂₁ : a₂ ≤ b₂) (hle₂₂ : c₂ ≤ d₂)
    (hs₁₁ : a₁ ^ 3 + b₁ ^ 3 = s₀) (hs₁₂ : c₁ ^ 3 + d₁ ^ 3 = s₀)
    (hs₂₁ : a₂ ^ 3 + b₂ ^ 3 = s₀) (hs₂₂ : c₂ ^ 3 + d₂ ^ 3 = s₀)
    (h_disj : Disjoint ({a₁, c₁, d₁, b₁} : Finset ℕ) ({a₂, c₂, d₂, b₂} : Finset ℕ)) :
    ¬ (3 ≤ (S ∩ {a₁, c₁, d₁, b₁}).card ∧ 3 ≤ (S ∩ {a₂, c₂, d₂, b₂}).card) := by
  rintro ⟨hc₁, hc₂⟩
  have h_inv₁ := (four_edge_card_three_invariants Finset.inter_subset_right hc₁).1
  have h_inv₂ := (four_edge_card_three_invariants Finset.inter_subset_right hc₂).1
  obtain ⟨u₁, v₁, hu₁S, hv₁S, hu₁E, hv₁E, hle₁, hsum₁⟩ :
      ∃ u₁ v₁, u₁ ∈ S ∧ v₁ ∈ S ∧ u₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧
        v₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧ u₁ ≤ v₁ ∧ u₁ ^ 3 + v₁ ^ 3 = s₀ := by
    rcases h_inv₁ with ⟨ha₁, hb₁⟩ | ⟨hc₁', hd₁⟩
    · rw [Finset.mem_inter] at ha₁ hb₁
      exact ⟨a₁, b₁, ha₁.1, hb₁.1, ha₁.2, hb₁.2, hle₁₁, hs₁₁⟩
    · rw [Finset.mem_inter] at hc₁' hd₁
      exact ⟨c₁, d₁, hc₁'.1, hd₁.1, hc₁'.2, hd₁.2, hle₁₂, hs₁₂⟩
  obtain ⟨u₂, v₂, hu₂S, hv₂S, hu₂E, hv₂E, hle₂, hsum₂⟩ :
      ∃ u₂ v₂, u₂ ∈ S ∧ v₂ ∈ S ∧ u₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧
        v₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧ u₂ ≤ v₂ ∧ u₂ ^ 3 + v₂ ^ 3 = s₀ := by
    rcases h_inv₂ with ⟨ha₂, hb₂⟩ | ⟨hc₂', hd₂⟩
    · rw [Finset.mem_inter] at ha₂ hb₂
      exact ⟨a₂, b₂, ha₂.1, hb₂.1, ha₂.2, hb₂.2, hle₂₁, hs₂₁⟩
    · rw [Finset.mem_inter] at hc₂' hd₂
      exact ⟨c₂, d₂, hc₂'.1, hd₂.1, hc₂'.2, hd₂.2, hle₂₂, hs₂₂⟩
  have h_eq := cube_sum_injOn_of_isCubeSidon hS hu₁S hv₁S hu₂S hv₂S hle₁ hle₂
    (hsum₁.trans hsum₂.symm)
  rw [Finset.disjoint_left] at h_disj
  exact h_disj hu₁E (h_eq.1 ▸ hu₂E)

/-- If two disjoint 4-edges `{a₁, c₁, d₁, b₁}` and `{a₂, c₂, d₂, b₂}` share the same positive
`Δ₂`-invariant `d₁^3 - a₁^3 = b₁^3 - c₁^3 = d₂^3 - a₂^3 = b₂^3 - c₂^3`, then a cube-Sidon set `S`
cannot intersect both 4-edges in 3 or more elements. -/
lemma not_both_card_three_of_shared_diff2 {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ Δ : ℕ}
    (hlt₁₁ : a₁ < d₁) (hlt₁₂ : c₁ < b₁)
    (hlt₂₁ : a₂ < d₂) (hlt₂₂ : c₂ < b₂)
    (hΔ₁₁ : d₁ ^ 3 - a₁ ^ 3 = Δ) (hΔ₁₂ : b₁ ^ 3 - c₁ ^ 3 = Δ)
    (hΔ₂₁ : d₂ ^ 3 - a₂ ^ 3 = Δ) (hΔ₂₂ : b₂ ^ 3 - c₂ ^ 3 = Δ)
    (h_disj : Disjoint ({a₁, c₁, d₁, b₁} : Finset ℕ) ({a₂, c₂, d₂, b₂} : Finset ℕ)) :
    ¬ (3 ≤ (S ∩ {a₁, c₁, d₁, b₁}).card ∧ 3 ≤ (S ∩ {a₂, c₂, d₂, b₂}).card) := by
  rintro ⟨hc₁, hc₂⟩
  have h_inv₁ := (four_edge_card_three_invariants Finset.inter_subset_right hc₁).2.2
  have h_inv₂ := (four_edge_card_three_invariants Finset.inter_subset_right hc₂).2.2
  obtain ⟨u₁, v₁, hu₁S, hv₁S, hu₁E, hv₁E, hlt₁, hdiff₁⟩ :
      ∃ u₁ v₁, u₁ ∈ S ∧ v₁ ∈ S ∧ u₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧
        v₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧ u₁ < v₁ ∧ v₁ ^ 3 - u₁ ^ 3 = Δ := by
    rcases h_inv₁ with ⟨ha₁, hd₁⟩ | ⟨hc₁', hb₁⟩
    · rw [Finset.mem_inter] at ha₁ hd₁
      exact ⟨a₁, d₁, ha₁.1, hd₁.1, ha₁.2, hd₁.2, hlt₁₁, hΔ₁₁⟩
    · rw [Finset.mem_inter] at hc₁' hb₁
      exact ⟨c₁, b₁, hc₁'.1, hb₁.1, hc₁'.2, hb₁.2, hlt₁₂, hΔ₁₂⟩
  obtain ⟨u₂, v₂, hu₂S, hv₂S, hu₂E, hv₂E, hlt₂, hdiff₂⟩ :
      ∃ u₂ v₂, u₂ ∈ S ∧ v₂ ∈ S ∧ u₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧
        v₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧ u₂ < v₂ ∧ v₂ ^ 3 - u₂ ^ 3 = Δ := by
    rcases h_inv₂ with ⟨ha₂, hd₂⟩ | ⟨hc₂', hb₂⟩
    · rw [Finset.mem_inter] at ha₂ hd₂
      exact ⟨a₂, d₂, ha₂.1, hd₂.1, ha₂.2, hd₂.2, hlt₂₁, hΔ₂₁⟩
    · rw [Finset.mem_inter] at hc₂' hb₂
      exact ⟨c₂, b₂, hc₂'.1, hb₂.1, hc₂'.2, hb₂.2, hlt₂₂, hΔ₂₂⟩
  have h_eq := cube_diff_injOn_of_isCubeSidon hS hu₁S hv₁S hu₂S hv₂S hlt₁ hlt₂
    (hdiff₁.trans hdiff₂.symm)
  rw [Finset.disjoint_left] at h_disj
  exact h_disj hu₁E (h_eq.1 ▸ hu₂E)

/-- Contrapositive of `four_edge_card_le_one_of_invariants_forbidden`:
If `S ⊆ {a, c, d, b}` has `2 ≤ S.card`, then `S` contains a pair from at least one of the 3 matchings. -/
lemma four_edge_card_two_invariant_exists {a c d b : ℕ} {S : Finset ℕ}
    (hS_sub : S ⊆ ({a, c, d, b} : Finset ℕ))
    (hS_card : 2 ≤ S.card) :
    ((a ∈ S ∧ b ∈ S) ∨ (c ∈ S ∧ d ∈ S)) ∨
    ((a ∈ S ∧ c ∈ S) ∨ (d ∈ S ∧ b ∈ S)) ∨
    ((a ∈ S ∧ d ∈ S) ∨ (c ∈ S ∧ b ∈ S)) := by
  by_contra h_none
  have h1 := (not_or.mp h_none).1
  have h23 := (not_or.mp h_none).2
  have h2 := (not_or.mp h23).1
  have h3 := (not_or.mp h23).2
  have h_le := four_edge_card_le_one_of_invariants_forbidden hS_sub h1 h2 h3
  omega

/-- Over `R` pairwise disjoint 4-edges `E i = {a i, c i, d i, b i}` sharing a common `Δ₁`-invariant `Δ`,
any cube-Sidon subset `S` of their union has `S.card ≤ 2 * R + 1`. -/
lemma disjoint_four_edges_shared_diff1_card_le {R Δ : ℕ}
    {a c d b : ℕ → ℕ} {S : Finset ℕ}
    (hS_sidon : IsCubeSidon S)
    (hS_sub : S ⊆ (Finset.range R).biUnion (fun i ↦ ({a i, c i, d i, b i} : Finset ℕ)))
    (hlt₁ : ∀ i < R, a i < c i)
    (hlt₂ : ∀ i < R, c i < d i)
    (hlt₃ : ∀ i < R, d i < b i)
    (hΔ₁ : ∀ i < R, (c i) ^ 3 - (a i) ^ 3 = Δ)
    (hΔ₂ : ∀ i < R, (b i) ^ 3 - (d i) ^ 3 = Δ)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({a i, c i, d i, b i} : Finset ℕ) ({a j, c j, d j, b j} : Finset ℕ)) :
    S.card ≤ 2 * R + 1 := by
  let E (i : ℕ) : Finset ℕ := {a i, c i, d i, b i}
  have hS_eq : S = (Finset.range R).biUnion (fun i ↦ S ∩ E i) := by
    ext x
    simp only [E, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp (hS_sub hx) with ⟨i, hi, hxE⟩
      exact ⟨i, hi, hx, hxE⟩
    · rintro ⟨i, _, hx, _⟩
      exact hx
  have h_card_le_sum : S.card ≤ ∑ i ∈ Finset.range R, (S ∩ E i).card := by
    calc S.card
      _ = ((Finset.range R).biUnion (fun i ↦ S ∩ E i)).card := by rw [← hS_eq]
      _ ≤ ∑ i ∈ Finset.range R, (S ∩ E i).card := Finset.card_biUnion_le
  have h_le_three : ∀ i ∈ Finset.range R, (S ∩ E i).card ≤ 3 := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h_eq_sum : (a i) ^ 3 + (b i) ^ 3 = (c i) ^ 3 + (d i) ^ 3 := by
      have h1 : (a i) ^ 3 ≤ (c i) ^ 3 := Nat.pow_le_pow_left (le_of_lt (hlt₁ i hi)) 3
      have h2 : (d i) ^ 3 ≤ (b i) ^ 3 := Nat.pow_le_pow_left (le_of_lt (hlt₃ i hi)) 3
      have hd1 := hΔ₁ i hi
      have hd2 := hΔ₂ i hi
      omega
    exact four_edge_card_le_three (hlt₁ i hi) (hlt₂ i hi) (hlt₃ i hi) h_eq_sum
      Finset.inter_subset_right (isCubeSidon_of_subset hS_sidon Finset.inter_subset_left)
  by_cases h_ex : ∃ i₀ ∈ Finset.range R, 3 ≤ (S ∩ E i₀).card
  · rcases h_ex with ⟨i₀, hi₀, _⟩
    have h_other_le_two : ∀ i ∈ (Finset.range R).erase i₀, (S ∩ E i).card ≤ 2 := by
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hi_mem : i ∈ Finset.range R := (Finset.mem_erase.mp hi).2
      rw [Finset.mem_range] at hi_mem hi₀
      by_contra! h_gt
      exact not_both_card_three_of_shared_diff1 hS_sidon
        (hlt₁ i₀ hi₀) (hlt₃ i₀ hi₀) (hlt₁ i hi_mem) (hlt₃ i hi_mem)
        (hΔ₁ i₀ hi₀) (hΔ₂ i₀ hi₀) (hΔ₁ i hi_mem) (hΔ₂ i hi_mem)
        (h_disj i₀ hi₀ i hi_mem hne.symm) ⟨ ‹3 ≤ (S ∩ E i₀).card›, h_gt ⟩
    have h_sum_split : ∑ i ∈ Finset.range R, (S ∩ E i).card =
        (S ∩ E i₀).card + ∑ i ∈ (Finset.range R).erase i₀, (S ∩ E i).card :=
      (Finset.add_sum_erase _ _ hi₀).symm
    have h_erase_sum : ∑ i ∈ (Finset.range R).erase i₀, (S ∩ E i).card ≤
        ((Finset.range R).erase i₀).card * 2 := by
      calc ∑ i ∈ (Finset.range R).erase i₀, (S ∩ E i).card
        _ ≤ ∑ _i ∈ (Finset.range R).erase i₀, 2 := Finset.sum_le_sum h_other_le_two
        _ = ((Finset.range R).erase i₀).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    have h_card_erase : ((Finset.range R).erase i₀).card + 1 = R := by
      rw [Finset.card_erase_add_one hi₀, Finset.card_range]
    have hi₀_le : (S ∩ E i₀).card ≤ 3 := h_le_three i₀ hi₀
    omega
  · have h_all_le_two : ∀ i ∈ Finset.range R, (S ∩ E i).card ≤ 2 := fun i hi ↦ by
      by_contra! h_gt
      exact h_ex ⟨i, hi, h_gt⟩
    have h_sum_le : ∑ i ∈ Finset.range R, (S ∩ E i).card ≤ R * 2 := by
      calc ∑ i ∈ Finset.range R, (S ∩ E i).card
        _ ≤ ∑ _i ∈ Finset.range R, 2 := Finset.sum_le_sum h_all_le_two
        _ = R * 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

/-- If two disjoint 4-edges `{a₁, c₁, d₁, b₁}` and `{a₂, c₂, d₂, b₂}` both realize their
`Δ₁`-matching in a cube-Sidon set `S`, then their `Δ₁`-invariants must be distinct. -/
lemma ne_diff1_of_disjoint_realized {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ Δ : ℕ}
    (hlt₁₁ : a₁ < c₁) (hlt₁₂ : d₁ < b₁)
    (hlt₂₁ : a₂ < c₂) (hlt₂₂ : d₂ < b₂)
    (hΔ₁₁ : c₁ ^ 3 - a₁ ^ 3 = Δ) (hΔ₁₂ : b₁ ^ 3 - d₁ ^ 3 = Δ)
    (hΔ₂₁ : c₂ ^ 3 - a₂ ^ 3 = Δ) (hΔ₂₂ : b₂ ^ 3 - d₂ ^ 3 = Δ)
    (h_disj : Disjoint ({a₁, c₁, d₁, b₁} : Finset ℕ) ({a₂, c₂, d₂, b₂} : Finset ℕ))
    (h_real₁ : (a₁ ∈ S ∧ c₁ ∈ S) ∨ (d₁ ∈ S ∧ b₁ ∈ S))
    (h_real₂ : (a₂ ∈ S ∧ c₂ ∈ S) ∨ (d₂ ∈ S ∧ b₂ ∈ S)) :
    False := by
  obtain ⟨u₁, v₁, hu₁S, hv₁S, hu₁E, hlt₁, hdiff₁⟩ :
      ∃ u₁ v₁, u₁ ∈ S ∧ v₁ ∈ S ∧ u₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧
        u₁ < v₁ ∧ v₁ ^ 3 - u₁ ^ 3 = Δ := by
    rcases h_real₁ with ⟨ha₁, hc₁⟩ | ⟨hd₁, hb₁⟩
    · exact ⟨a₁, c₁, ha₁, hc₁, by simp, hlt₁₁, hΔ₁₁⟩
    · exact ⟨d₁, b₁, hd₁, hb₁, by simp, hlt₁₂, hΔ₁₂⟩
  obtain ⟨u₂, v₂, hu₂S, hv₂S, hu₂E, hlt₂, hdiff₂⟩ :
      ∃ u₂ v₂, u₂ ∈ S ∧ v₂ ∈ S ∧ u₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧
        u₂ < v₂ ∧ v₂ ^ 3 - u₂ ^ 3 = Δ := by
    rcases h_real₂ with ⟨ha₂, hc₂⟩ | ⟨hd₂, hb₂⟩
    · exact ⟨a₂, c₂, ha₂, hc₂, by simp, hlt₂₁, hΔ₂₁⟩
    · exact ⟨d₂, b₂, hd₂, hb₂, by simp, hlt₂₂, hΔ₂₂⟩
  have h_eq := cube_diff_injOn_of_isCubeSidon hS hu₁S hv₁S hu₂S hv₂S hlt₁ hlt₂
    (hdiff₁.trans hdiff₂.symm)
  rw [Finset.disjoint_left] at h_disj
  exact h_disj hu₁E (h_eq.1 ▸ hu₂E)

/-- If two disjoint 4-edges `{a₁, c₁, d₁, b₁}` and `{a₂, c₂, d₂, b₂}` both realize their
`Σ₀`-matching in a cube-Sidon set `S`, then they cannot share the same `Σ₀`-invariant. -/
lemma ne_sum0_of_disjoint_realized {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ s₀ : ℕ}
    (hle₁₁ : a₁ ≤ b₁) (hle₁₂ : c₁ ≤ d₁)
    (hle₂₁ : a₂ ≤ b₂) (hle₂₂ : c₂ ≤ d₂)
    (hs₁₁ : a₁ ^ 3 + b₁ ^ 3 = s₀) (hs₁₂ : c₁ ^ 3 + d₁ ^ 3 = s₀)
    (hs₂₁ : a₂ ^ 3 + b₂ ^ 3 = s₀) (hs₂₂ : c₂ ^ 3 + d₂ ^ 3 = s₀)
    (h_disj : Disjoint ({a₁, c₁, d₁, b₁} : Finset ℕ) ({a₂, c₂, d₂, b₂} : Finset ℕ))
    (h_real₁ : (a₁ ∈ S ∧ b₁ ∈ S) ∨ (c₁ ∈ S ∧ d₁ ∈ S))
    (h_real₂ : (a₂ ∈ S ∧ b₂ ∈ S) ∨ (c₂ ∈ S ∧ d₂ ∈ S)) :
    False := by
  obtain ⟨u₁, v₁, hu₁S, hv₁S, hu₁E, hle₁, hsum₁⟩ :
      ∃ u₁ v₁, u₁ ∈ S ∧ v₁ ∈ S ∧ u₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧
        u₁ ≤ v₁ ∧ u₁ ^ 3 + v₁ ^ 3 = s₀ := by
    rcases h_real₁ with ⟨ha₁, hb₁⟩ | ⟨hc₁, hd₁⟩
    · exact ⟨a₁, b₁, ha₁, hb₁, by simp, hle₁₁, hs₁₁⟩
    · exact ⟨c₁, d₁, hc₁, hd₁, by simp, hle₁₂, hs₁₂⟩
  obtain ⟨u₂, v₂, hu₂S, hv₂S, hu₂E, hle₂, hsum₂⟩ :
      ∃ u₂ v₂, u₂ ∈ S ∧ v₂ ∈ S ∧ u₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧
        u₂ ≤ v₂ ∧ u₂ ^ 3 + v₂ ^ 3 = s₀ := by
    rcases h_real₂ with ⟨ha₂, hb₂⟩ | ⟨hc₂, hd₂⟩
    · exact ⟨a₂, b₂, ha₂, hb₂, by simp, hle₂₁, hs₂₁⟩
    · exact ⟨c₂, d₂, hc₂, hd₂, by simp, hle₂₂, hs₂₂⟩
  have h_eq := cube_sum_injOn_of_isCubeSidon hS hu₁S hv₁S hu₂S hv₂S hle₁ hle₂
    (hsum₁.trans hsum₂.symm)
  rw [Finset.disjoint_left] at h_disj
  exact h_disj hu₁E (h_eq.1 ▸ hu₂E)

/-- If two disjoint 4-edges `{a₁, c₁, d₁, b₁}` and `{a₂, c₂, d₂, b₂}` both realize their
`Δ₂`-matching in a cube-Sidon set `S`, then they cannot share the same `Δ₂`-invariant. -/
lemma ne_diff2_of_disjoint_realized {S : Finset ℕ} (hS : IsCubeSidon S)
    {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ Δ : ℕ}
    (hlt₁₁ : a₁ < d₁) (hlt₁₂ : c₁ < b₁)
    (hlt₂₁ : a₂ < d₂) (hlt₂₂ : c₂ < b₂)
    (hΔ₁₁ : d₁ ^ 3 - a₁ ^ 3 = Δ) (hΔ₁₂ : b₁ ^ 3 - c₁ ^ 3 = Δ)
    (hΔ₂₁ : d₂ ^ 3 - a₂ ^ 3 = Δ) (hΔ₂₂ : b₂ ^ 3 - c₂ ^ 3 = Δ)
    (h_disj : Disjoint ({a₁, c₁, d₁, b₁} : Finset ℕ) ({a₂, c₂, d₂, b₂} : Finset ℕ))
    (h_real₁ : (a₁ ∈ S ∧ d₁ ∈ S) ∨ (c₁ ∈ S ∧ b₁ ∈ S))
    (h_real₂ : (a₂ ∈ S ∧ d₂ ∈ S) ∨ (c₂ ∈ S ∧ b₂ ∈ S)) :
    False := by
  obtain ⟨u₁, v₁, hu₁S, hv₁S, hu₁E, hlt₁, hdiff₁⟩ :
      ∃ u₁ v₁, u₁ ∈ S ∧ v₁ ∈ S ∧ u₁ ∈ ({a₁, c₁, d₁, b₁} : Finset ℕ) ∧
        u₁ < v₁ ∧ v₁ ^ 3 - u₁ ^ 3 = Δ := by
    rcases h_real₁ with ⟨ha₁, hd₁⟩ | ⟨hc₁, hb₁⟩
    · exact ⟨a₁, d₁, ha₁, hd₁, by simp, hlt₁₁, hΔ₁₁⟩
    · exact ⟨c₁, b₁, hc₁, hb₁, by simp, hlt₁₂, hΔ₁₂⟩
  obtain ⟨u₂, v₂, hu₂S, hv₂S, hu₂E, hlt₂, hdiff₂⟩ :
      ∃ u₂ v₂, u₂ ∈ S ∧ v₂ ∈ S ∧ u₂ ∈ ({a₂, c₂, d₂, b₂} : Finset ℕ) ∧
        u₂ < v₂ ∧ v₂ ^ 3 - u₂ ^ 3 = Δ := by
    rcases h_real₂ with ⟨ha₂, hd₂⟩ | ⟨hc₂, hb₂⟩
    · exact ⟨a₂, d₂, ha₂, hd₂, by simp, hlt₂₁, hΔ₂₁⟩
    · exact ⟨c₂, b₂, hc₂, hb₂, by simp, hlt₂₂, hΔ₂₂⟩
  have h_eq := cube_diff_injOn_of_isCubeSidon hS hu₁S hv₁S hu₂S hv₂S hlt₁ hlt₂
    (hdiff₁.trans hdiff₂.symm)
  rw [Finset.disjoint_left] at h_disj
  exact h_disj hu₁E (h_eq.1 ▸ hu₂E)

/-- Master 3-Invariant Cardinality Bound across `R` pairwise disjoint 4-edges:
For any `R` pairwise disjoint 4-edges `E i = {a i, c i, d i, b i}` with invariants `s₀ i`, `Δ₁ i`, `Δ₂ i`,
any cube-Sidon subset `S` of their union satisfies
`S.card ≤ R + ((range R).image s₀).card + ((range R).image Δ₁).card + ((range R).image Δ₂).card`. -/
lemma disjoint_four_edges_three_invariants_card_le {R : ℕ}
    {a c d b s₀ Δ₁ Δ₂ : ℕ → ℕ} {S : Finset ℕ}
    (hS_sidon : IsCubeSidon S)
    (hS_sub : S ⊆ (Finset.range R).biUnion (fun i ↦ ({a i, c i, d i, b i} : Finset ℕ)))
    (hlt₁ : ∀ i < R, a i < c i)
    (hlt₂ : ∀ i < R, c i < d i)
    (hlt₃ : ∀ i < R, d i < b i)
    (hs₀₁ : ∀ i < R, (a i) ^ 3 + (b i) ^ 3 = s₀ i)
    (hs₀₂ : ∀ i < R, (c i) ^ 3 + (d i) ^ 3 = s₀ i)
    (hΔ₁₁ : ∀ i < R, (c i) ^ 3 - (a i) ^ 3 = Δ₁ i)
    (hΔ₁₂ : ∀ i < R, (b i) ^ 3 - (d i) ^ 3 = Δ₁ i)
    (hΔ₂₁ : ∀ i < R, (d i) ^ 3 - (a i) ^ 3 = Δ₂ i)
    (hΔ₂₂ : ∀ i < R, (b i) ^ 3 - (c i) ^ 3 = Δ₂ i)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({a i, c i, d i, b i} : Finset ℕ) ({a j, c j, d j, b j} : Finset ℕ)) :
    S.card ≤ R + ((Finset.range R).image s₀).card +
      ((Finset.range R).image Δ₁).card + ((Finset.range R).image Δ₂).card := by
  let E (i : ℕ) : Finset ℕ := {a i, c i, d i, b i}
  let P₀ (i : ℕ) : Prop := (a i ∈ S ∧ b i ∈ S) ∨ (c i ∈ S ∧ d i ∈ S)
  let P₁ (i : ℕ) : Prop := (a i ∈ S ∧ c i ∈ S) ∨ (d i ∈ S ∧ b i ∈ S)
  let P₂ (i : ℕ) : Prop := (a i ∈ S ∧ d i ∈ S) ∨ (c i ∈ S ∧ b i ∈ S)
  let I₀ : Finset ℕ := (Finset.range R).filter P₀
  let I₁ : Finset ℕ := (Finset.range R).filter P₁
  let I₂ : Finset ℕ := (Finset.range R).filter P₂
  have hS_eq : S = (Finset.range R).biUnion (fun i ↦ S ∩ E i) := by
    ext x
    simp only [E, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp (hS_sub hx) with ⟨i, hi, hxE⟩
      exact ⟨i, hi, hx, hxE⟩
    · rintro ⟨i, _, hx, _⟩
      exact hx
  have h_card_le_sum : S.card ≤ ∑ i ∈ Finset.range R, (S ∩ E i).card := by
    calc S.card
      _ = ((Finset.range R).biUnion (fun i ↦ S ∩ E i)).card := by rw [← hS_eq]
      _ ≤ ∑ i ∈ Finset.range R, (S ∩ E i).card := Finset.card_biUnion_le
  have h_pointwise : ∀ i ∈ Finset.range R,
      (S ∩ E i).card ≤ 1 + (if i ∈ I₀ then 1 else 0) +
        (if i ∈ I₁ then 1 else 0) + (if i ∈ I₂ then 1 else 0) := by
    intro i hi
    have hi_lt : i < R := Finset.mem_range.mp hi
    have h_eq_sum : (a i) ^ 3 + (b i) ^ 3 = (c i) ^ 3 + (d i) ^ 3 :=
      (hs₀₁ i hi_lt).trans (hs₀₂ i hi_lt).symm
    have h_le3 : (S ∩ E i).card ≤ 3 :=
      four_edge_card_le_three (hlt₁ i hi_lt) (hlt₂ i hi_lt) (hlt₃ i hi_lt) h_eq_sum
        Finset.inter_subset_right (isCubeSidon_of_subset hS_sidon Finset.inter_subset_left)
    by_cases hc3 : 3 ≤ (S ∩ E i).card
    · have h_inv3 := four_edge_card_three_invariants Finset.inter_subset_right hc3
      have hm₀ : i ∈ I₀ := Finset.mem_filter.mpr ⟨hi, by
        rcases h_inv3.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
        · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩⟩
      have hm₁ : i ∈ I₁ := Finset.mem_filter.mpr ⟨hi, by
        rcases h_inv3.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
        · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩⟩
      have hm₂ : i ∈ I₂ := Finset.mem_filter.mpr ⟨hi, by
        rcases h_inv3.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
        · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩⟩
      simp only [hm₀, hm₁, hm₂, ↓reduceIte]
      omega
    · by_cases hc2 : 2 ≤ (S ∩ E i).card
      · have h_inv2 := four_edge_card_two_invariant_exists Finset.inter_subset_right hc2
        rcases h_inv2 with h0 | h1 | h2
        · have hm₀ : i ∈ I₀ := Finset.mem_filter.mpr ⟨hi, by
            rcases h0 with ⟨ha, hb⟩ | ⟨hc, hd⟩
            · exact Or.inl ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1⟩
            · exact Or.inr ⟨(Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hd).1⟩⟩
          simp only [hm₀, ↓reduceIte]
          omega
        · have hm₁ : i ∈ I₁ := Finset.mem_filter.mpr ⟨hi, by
            rcases h1 with ⟨ha, hc⟩ | ⟨hd, hb⟩
            · exact Or.inl ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hc).1⟩
            · exact Or.inr ⟨(Finset.mem_inter.mp hd).1, (Finset.mem_inter.mp hb).1⟩⟩
          simp only [hm₁, ↓reduceIte]
          omega
        · have hm₂ : i ∈ I₂ := Finset.mem_filter.mpr ⟨hi, by
            rcases h2 with ⟨ha, hd⟩ | ⟨hc, hb⟩
            · exact Or.inl ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hd).1⟩
            · exact Or.inr ⟨(Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hb).1⟩⟩
          simp only [hm₂, ↓reduceIte]
          omega
      · omega
  have h_sum_ind : ∀ (I : Finset ℕ), I ⊆ Finset.range R →
      (∑ i ∈ Finset.range R, (if i ∈ I then 1 else 0)) = I.card := by
    intro I hI
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hI]
  have h_inj₀ : Set.InjOn s₀ I₀ := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    exact ne_sum0_of_disjoint_realized hS_sidon
      (le_of_lt ((hlt₁ i hi.1).trans ((hlt₂ i hi.1).trans (hlt₃ i hi.1))))
      (le_of_lt (hlt₂ i hi.1))
      (le_of_lt ((hlt₁ j hj.1).trans ((hlt₂ j hj.1).trans (hlt₃ j hj.1))))
      (le_of_lt (hlt₂ j hj.1))
      (hs₀₁ i hi.1) (hs₀₂ i hi.1)
      ((hs₀₁ j hj.1).trans heq.symm) ((hs₀₂ j hj.1).trans heq.symm)
      (h_disj i hi.1 j hj.1 hne) hi.2 hj.2
  have h_inj₁ : Set.InjOn Δ₁ I₁ := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    exact ne_diff1_of_disjoint_realized hS_sidon
      (hlt₁ i hi.1) (hlt₃ i hi.1) (hlt₁ j hj.1) (hlt₃ j hj.1)
      (hΔ₁₁ i hi.1) (hΔ₁₂ i hi.1)
      ((hΔ₁₁ j hj.1).trans heq.symm) ((hΔ₁₂ j hj.1).trans heq.symm)
      (h_disj i hi.1 j hj.1 hne) hi.2 hj.2
  have h_inj₂ : Set.InjOn Δ₂ I₂ := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    by_contra hne
    exact ne_diff2_of_disjoint_realized hS_sidon
      ((hlt₁ i hi.1).trans (hlt₂ i hi.1)) ((hlt₂ i hi.1).trans (hlt₃ i hi.1))
      ((hlt₁ j hj.1).trans (hlt₂ j hj.1)) ((hlt₂ j hj.1).trans (hlt₃ j hj.1))
      (hΔ₂₁ i hi.1) (hΔ₂₂ i hi.1)
      ((hΔ₂₁ j hj.1).trans heq.symm) ((hΔ₂₂ j hj.1).trans heq.symm)
      (h_disj i hi.1 j hj.1 hne) hi.2 hj.2
  have h_card₀ : I₀.card ≤ ((Finset.range R).image s₀).card := by
    rw [← Finset.card_image_of_injOn h_inj₀]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have h_card₁ : I₁.card ≤ ((Finset.range R).image Δ₁).card := by
    rw [← Finset.card_image_of_injOn h_inj₁]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have h_card₂ : I₂.card ≤ ((Finset.range R).image Δ₂).card := by
    rw [← Finset.card_image_of_injOn h_inj₂]
    exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  have h_sum_bound : ∑ i ∈ Finset.range R, (S ∩ E i).card ≤ R + I₀.card + I₁.card + I₂.card := by
    calc ∑ i ∈ Finset.range R, (S ∩ E i).card
      _ ≤ ∑ i ∈ Finset.range R, (1 + (if i ∈ I₀ then 1 else 0) +
          (if i ∈ I₁ then 1 else 0) + (if i ∈ I₂ then 1 else 0)) :=
        Finset.sum_le_sum h_pointwise
      _ = (∑ _i ∈ Finset.range R, 1) +
          (∑ i ∈ Finset.range R, (if i ∈ I₀ then 1 else 0)) +
          (∑ i ∈ Finset.range R, (if i ∈ I₁ then 1 else 0)) +
          (∑ i ∈ Finset.range R, (if i ∈ I₂ then 1 else 0)) := by
        simp only [Finset.sum_add_distrib]
      _ = R + I₀.card + I₁.card + I₂.card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
            h_sum_ind I₀ (Finset.filter_subset _ _),
            h_sum_ind I₁ (Finset.filter_subset _ _),
            h_sum_ind I₂ (Finset.filter_subset _ _)]
  omega

/-- Dual Clique / `R`-Way Cube-Difference Collision Bound:
Given `R` pairwise disjoint pairs `{x i, y i}` (`x i < y i`) with `y i ^ 3 - x i ^ 3 = Δ`,
any cube-Sidon subset `S` of their union has at most one index `i < R` with `{x i, y i} ⊆ S`,
and therefore satisfies `S.card ≤ R + 1`. -/
lemma disjoint_pairs_shared_diff_card_le {R Δ : ℕ}
    {x y : ℕ → ℕ} {S : Finset ℕ}
    (hS_sidon : IsCubeSidon S)
    (hS_sub : S ⊆ (Finset.range R).biUnion (fun i ↦ ({x i, y i} : Finset ℕ)))
    (hlt : ∀ i < R, x i < y i)
    (hΔ : ∀ i < R, (y i) ^ 3 - (x i) ^ 3 = Δ)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({x i, y i} : Finset ℕ) ({x j, y j} : Finset ℕ)) :
    S.card ≤ R + 1 := by
  let P (i : ℕ) : Finset ℕ := {x i, y i}
  have hS_eq : S = (Finset.range R).biUnion (fun i ↦ S ∩ P i) := by
    ext z
    simp only [P, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp (hS_sub hz) with ⟨i, hi, hzP⟩
      exact ⟨i, hi, hz, hzP⟩
    · rintro ⟨i, _, hz, _⟩
      exact hz
  have h_card_le_sum : S.card ≤ ∑ i ∈ Finset.range R, (S ∩ P i).card := by
    calc S.card
      _ = ((Finset.range R).biUnion (fun i ↦ S ∩ P i)).card := by rw [← hS_eq]
      _ ≤ ∑ i ∈ Finset.range R, (S ∩ P i).card := Finset.card_biUnion_le
  have h_le_two : ∀ i ∈ Finset.range R, (S ∩ P i).card ≤ 2 := by
    intro i _
    exact (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have h_not_both : ∀ i < R, ∀ j < R, i ≠ j →
      ¬ (2 ≤ (S ∩ P i).card ∧ 2 ≤ (S ∩ P j).card) := by
    intro i hi j hj hne ⟨hci, hcj⟩
    have hP_card : ∀ k < R, (P k).card ≤ 2 := fun k _ ↦ Finset.card_le_two
    have heq_i : S ∩ P i = P i :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by linarith [hP_card i hi])
    have heq_j : S ∩ P j = P j :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by linarith [hP_card j hj])
    have hxi : x i ∈ S := by
      have : x i ∈ S ∩ P i := by rw [heq_i]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have hyi : y i ∈ S := by
      have : y i ∈ S ∩ P i := by rw [heq_i]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have hxj : x j ∈ S := by
      have : x j ∈ S ∩ P j := by rw [heq_j]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have hyj : y j ∈ S := by
      have : y j ∈ S ∩ P j := by rw [heq_j]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have h_eq := cube_diff_injOn_of_isCubeSidon hS_sidon hxi hyi hxj hyj (hlt i hi) (hlt j hj)
      ((hΔ i hi).trans (hΔ j hj).symm)
    have h_disj_ij := h_disj i hi j hj hne
    rw [Finset.disjoint_left] at h_disj_ij
    exact @h_disj_ij (x i) (by simp) (by simp [← h_eq.1])
  by_cases h_ex : ∃ i₀ ∈ Finset.range R, 2 ≤ (S ∩ P i₀).card
  · rcases h_ex with ⟨i₀, hi₀, hc_i₀⟩
    have h_other_le_one : ∀ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card ≤ 1 := by
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hi_mem : i ∈ Finset.range R := (Finset.mem_erase.mp hi).2
      rw [Finset.mem_range] at hi_mem hi₀
      by_contra! h_gt
      exact h_not_both i₀ hi₀ i hi_mem hne.symm ⟨hc_i₀, h_gt⟩
    have h_sum_split : ∑ i ∈ Finset.range R, (S ∩ P i).card =
        (S ∩ P i₀).card + ∑ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card :=
      (Finset.add_sum_erase _ _ hi₀).symm
    have h_erase_sum : ∑ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card ≤
        ((Finset.range R).erase i₀).card * 1 := by
      calc ∑ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card
        _ ≤ ∑ _i ∈ (Finset.range R).erase i₀, 1 := Finset.sum_le_sum h_other_le_one
        _ = ((Finset.range R).erase i₀).card * 1 := by rw [Finset.sum_const, smul_eq_mul]
    have h_card_erase : ((Finset.range R).erase i₀).card + 1 = R := by
      rw [Finset.card_erase_add_one hi₀, Finset.card_range]
    have hi₀_le : (S ∩ P i₀).card ≤ 2 := h_le_two i₀ hi₀
    omega
  · have h_all_le_one : ∀ i ∈ Finset.range R, (S ∩ P i).card ≤ 1 := fun i hi ↦ by
      by_contra! h_gt
      exact h_ex ⟨i, hi, h_gt⟩
    have h_sum_le : ∑ i ∈ Finset.range R, (S ∩ P i).card ≤ R * 1 := by
      calc ∑ i ∈ Finset.range R, (S ∩ P i).card
        _ ≤ ∑ _i ∈ Finset.range R, 1 := Finset.sum_le_sum h_all_le_one
        _ = R * 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

/-- Sum-of-Squares Positivity Decomposition for `g₃(u, v) - g₁(u, v)` in `f3_cube_sum_identity`:
`g₃(u, v) - g₁(u, v) = 3 * u^2 * (v - u) * (u^6 + u^3 * v^3 + v^6) + (v^3 - u^3)^2 * (v^3 + 2 * u^3)`,
showing that `g₁(u, v) < g₃(u, v)` (and hence `g₃(u, v) * v < g₂(u, v) * u`) whenever `0 < u < v`. -/
lemma f3_gap_identity (u v : ℤ) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    g₃ - g₁ =
      3 * u ^ 2 * (v - u) * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6) +
        (v ^ 3 - u ^ 3) ^ 2 * (v ^ 3 + 2 * u ^ 3) := by
  intro g₁ g₃
  ring

/-- `R`-Way Cube-Sum Collision Bound:
Given `R` pairwise disjoint pairs `{x i, y i}` (`x i ≤ y i`) with `x i ^ 3 + y i ^ 3 = s₀`,
any cube-Sidon subset `S` of their union has at most one index `i < R` with `{x i, y i} ⊆ S`,
and therefore satisfies `S.card ≤ R + 1`. -/
lemma disjoint_pairs_shared_sum_card_le {R s₀ : ℕ}
    {x y : ℕ → ℕ} {S : Finset ℕ}
    (hS_sidon : IsCubeSidon S)
    (hS_sub : S ⊆ (Finset.range R).biUnion (fun i ↦ ({x i, y i} : Finset ℕ)))
    (hle : ∀ i < R, x i ≤ y i)
    (hs₀ : ∀ i < R, (x i) ^ 3 + (y i) ^ 3 = s₀)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({x i, y i} : Finset ℕ) ({x j, y j} : Finset ℕ)) :
    S.card ≤ R + 1 := by
  let P (i : ℕ) : Finset ℕ := {x i, y i}
  have hS_eq : S = (Finset.range R).biUnion (fun i ↦ S ∩ P i) := by
    ext z
    simp only [P, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hz
      rcases Finset.mem_biUnion.mp (hS_sub hz) with ⟨i, hi, hzP⟩
      exact ⟨i, hi, hz, hzP⟩
    · rintro ⟨i, _, hz, _⟩
      exact hz
  have h_card_le_sum : S.card ≤ ∑ i ∈ Finset.range R, (S ∩ P i).card := by
    calc S.card
      _ = ((Finset.range R).biUnion (fun i ↦ S ∩ P i)).card := by rw [← hS_eq]
      _ ≤ ∑ i ∈ Finset.range R, (S ∩ P i).card := Finset.card_biUnion_le
  have h_le_two : ∀ i ∈ Finset.range R, (S ∩ P i).card ≤ 2 := by
    intro i _
    exact (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have h_not_both : ∀ i < R, ∀ j < R, i ≠ j →
      ¬ (2 ≤ (S ∩ P i).card ∧ 2 ≤ (S ∩ P j).card) := by
    intro i hi j hj hne ⟨hci, hcj⟩
    have hP_card : ∀ k < R, (P k).card ≤ 2 := fun k _ ↦ Finset.card_le_two
    have heq_i : S ∩ P i = P i :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by linarith [hP_card i hi])
    have heq_j : S ∩ P j = P j :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by linarith [hP_card j hj])
    have hxi : x i ∈ S := by
      have : x i ∈ S ∩ P i := by rw [heq_i]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have hyi : y i ∈ S := by
      have : y i ∈ S ∩ P i := by rw [heq_i]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have hxj : x j ∈ S := by
      have : x j ∈ S ∩ P j := by rw [heq_j]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have hyj : y j ∈ S := by
      have : y j ∈ S ∩ P j := by rw [heq_j]; simp [P]
      exact (Finset.mem_inter.mp this).1
    have h_eq := cube_sum_injOn_of_isCubeSidon hS_sidon hxi hyi hxj hyj (hle i hi) (hle j hj)
      ((hs₀ i hi).trans (hs₀ j hj).symm)
    have h_disj_ij := h_disj i hi j hj hne
    rw [Finset.disjoint_left] at h_disj_ij
    exact @h_disj_ij (x i) (by simp) (by simp [← h_eq.1])
  by_cases h_ex : ∃ i₀ ∈ Finset.range R, 2 ≤ (S ∩ P i₀).card
  · rcases h_ex with ⟨i₀, hi₀, hc_i₀⟩
    have h_other_le_one : ∀ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card ≤ 1 := by
      intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hi_mem : i ∈ Finset.range R := (Finset.mem_erase.mp hi).2
      rw [Finset.mem_range] at hi_mem hi₀
      by_contra! h_gt
      exact h_not_both i₀ hi₀ i hi_mem hne.symm ⟨hc_i₀, h_gt⟩
    have h_sum_split : ∑ i ∈ Finset.range R, (S ∩ P i).card =
        (S ∩ P i₀).card + ∑ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card :=
      (Finset.add_sum_erase _ _ hi₀).symm
    have h_erase_sum : ∑ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card ≤
        ((Finset.range R).erase i₀).card * 1 := by
      calc ∑ i ∈ (Finset.range R).erase i₀, (S ∩ P i).card
        _ ≤ ∑ _i ∈ (Finset.range R).erase i₀, 1 := Finset.sum_le_sum h_other_le_one
        _ = ((Finset.range R).erase i₀).card * 1 := by rw [Finset.sum_const, smul_eq_mul]
    have h_card_erase : ((Finset.range R).erase i₀).card + 1 = R := by
      rw [Finset.card_erase_add_one hi₀, Finset.card_range]
    have hi₀_le : (S ∩ P i₀).card ≤ 2 := h_le_two i₀ hi₀
    omega
  · have h_all_le_one : ∀ i ∈ Finset.range R, (S ∩ P i).card ≤ 1 := fun i hi ↦ by
      by_contra! h_gt
      exact h_ex ⟨i, hi, h_gt⟩
    have h_sum_le : ∑ i ∈ Finset.range R, (S ∩ P i).card ≤ R * 1 := by
      calc ∑ i ∈ Finset.range R, (S ∩ P i).card
        _ ≤ ∑ _i ∈ Finset.range R, 1 := Finset.sum_le_sum h_all_le_one
        _ = R * 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

/-- Natural-number version of `f3_cube_sum_identity` whenever `v^9 ≤ u^9 + 6*u^6*v^3 + 3*u^3*v^6`
and `u^9 ≤ v^9 + 6*v^6*u^3 + 3*v^3*u^6`. -/
lemma f3_nat_cube_sum_identity {u v : ℕ}
    (huv₁ : v ^ 9 ≤ u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6)
    (huv₂ : u ^ 9 ≤ v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    (g₁ * u) ^ 3 + (g₂ * u) ^ 3 = (g₃ * u) ^ 3 + (g₃ * v) ^ 3 := by
  intro g₁ g₂ g₃
  zify [g₁, g₂, g₃, huv₁, huv₂]
  exact f3_cube_sum_identity (u : ℤ) (v : ℤ)

/-- Natural-number version of `degree4_cube_diff_identity` for `u ≤ v` and `v^3 ≤ 2 * u^3`. -/
lemma degree4_nat_cube_diff_identity {u v : ℕ}
    (huv : u ≤ v) (hv : v ^ 3 ≤ 2 * u ^ 3) :
    (v * (2 * u ^ 3 - v ^ 3)) ^ 3 + (v ^ 3 + u ^ 3) ^ 3 * (v ^ 3 - u ^ 3) =
      (u * (2 * v ^ 3 - u ^ 3)) ^ 3 := by
  have hu3 : u ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left huv 3
  have hu2v : u ^ 3 ≤ 2 * v ^ 3 := by omega
  have h_int := degree4_cube_diff_identity (u : ℤ) (v : ℤ)
  zify [hu3, hv, hu2v]
  linarith

/-- 1-Step Degree-4 Doubling of a 4-Edge:
Given a 4-edge `(a, c, d, b)` with `a ≤ c`, `d ≤ b`, `c^3 ≤ 2*a^3`, `b^3 ≤ 2*d^3`, and
`c^3 - a^3 = b^3 - d^3 = Δ`, scaling `(a, c, d, b)` by `s₁ * s₂` (`s₁ = c^3 + a^3`, `s₂ = b^3 + d^3`)
and applying the degree-4 map to `(a, c)` (scaled by `s₂`) and `(d, b)` (scaled by `s₁`) produces
two 4-edges `(a₀, c₀, d₀, b₀)` and `(a₁, c₁, d₁, b₁)` sharing the exact same `Δ₁`-invariant
`(s₁ * s₂)^3 * Δ`. -/
lemma degree4_four_edge_step {a c d b Δ : ℕ}
    (hac : a ≤ c) (hdb : d ≤ b)
    (hc : c ^ 3 ≤ 2 * a ^ 3) (hb : b ^ 3 ≤ 2 * d ^ 3)
    (hΔ₁ : c ^ 3 - a ^ 3 = Δ) (hΔ₂ : b ^ 3 - d ^ 3 = Δ) :
    let s₁ := c ^ 3 + a ^ 3
    let s₂ := b ^ 3 + d ^ 3
    let a₀ := s₁ * s₂ * a
    let c₀ := s₁ * s₂ * c
    let d₀ := s₁ * s₂ * d
    let b₀ := s₁ * s₂ * b
    let a₁ := s₂ * (c * (2 * a ^ 3 - c ^ 3))
    let c₁ := s₂ * (a * (2 * c ^ 3 - a ^ 3))
    let d₁ := s₁ * (b * (2 * d ^ 3 - b ^ 3))
    let b₁ := s₁ * (d * (2 * b ^ 3 - d ^ 3))
    c₀ ^ 3 - a₀ ^ 3 = (s₁ * s₂) ^ 3 * Δ ∧
    b₀ ^ 3 - d₀ ^ 3 = (s₁ * s₂) ^ 3 * Δ ∧
    c₁ ^ 3 - a₁ ^ 3 = (s₁ * s₂) ^ 3 * Δ ∧
    b₁ ^ 3 - d₁ ^ 3 = (s₁ * s₂) ^ 3 * Δ := by
  intro s₁ s₂ a₀ c₀ d₀ b₀ a₁ c₁ d₁ b₁
  have ha3 : a ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hac 3
  have hd3 : d ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hdb 3
  have h_ac := degree4_nat_cube_diff_identity hac hc
  have h_db := degree4_nat_cube_diff_identity hdb hb
  rw [hΔ₁] at h_ac
  rw [hΔ₂] at h_db
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc c₀ ^ 3 - a₀ ^ 3
      _ = (s₁ * s₂) ^ 3 * c ^ 3 - (s₁ * s₂) ^ 3 * a ^ 3 := by
        rw [show c₀ ^ 3 = (s₁ * s₂) ^ 3 * c ^ 3 by ring,
            show a₀ ^ 3 = (s₁ * s₂) ^ 3 * a ^ 3 by ring]
      _ = (s₁ * s₂) ^ 3 * (c ^ 3 - a ^ 3) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = (s₁ * s₂) ^ 3 * Δ := by rw [hΔ₁]
  · calc b₀ ^ 3 - d₀ ^ 3
      _ = (s₁ * s₂) ^ 3 * b ^ 3 - (s₁ * s₂) ^ 3 * d ^ 3 := by
        rw [show b₀ ^ 3 = (s₁ * s₂) ^ 3 * b ^ 3 by ring,
            show d₀ ^ 3 = (s₁ * s₂) ^ 3 * d ^ 3 by ring]
      _ = (s₁ * s₂) ^ 3 * (b ^ 3 - d ^ 3) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = (s₁ * s₂) ^ 3 * Δ := by rw [hΔ₂]
  · have hc1_eq : c₁ ^ 3 = s₂ ^ 3 * (c * (2 * a ^ 3 - c ^ 3)) ^ 3 + (s₁ * s₂) ^ 3 * Δ := by
      calc c₁ ^ 3
        _ = s₂ ^ 3 * (a * (2 * c ^ 3 - a ^ 3)) ^ 3 := by ring
        _ = s₂ ^ 3 * ((c * (2 * a ^ 3 - c ^ 3)) ^ 3 + s₁ ^ 3 * Δ) := by rw [← h_ac]
        _ = s₂ ^ 3 * (c * (2 * a ^ 3 - c ^ 3)) ^ 3 + (s₁ * s₂) ^ 3 * Δ := by ring
    have ha1_eq : a₁ ^ 3 = s₂ ^ 3 * (c * (2 * a ^ 3 - c ^ 3)) ^ 3 := by ring
    omega
  · have hb1_eq : b₁ ^ 3 = s₁ ^ 3 * (b * (2 * d ^ 3 - b ^ 3)) ^ 3 + (s₁ * s₂) ^ 3 * Δ := by
      calc b₁ ^ 3
        _ = s₁ ^ 3 * (d * (2 * b ^ 3 - d ^ 3)) ^ 3 := by ring
        _ = s₁ ^ 3 * ((b * (2 * d ^ 3 - b ^ 3)) ^ 3 + s₂ ^ 3 * Δ) := by rw [← h_db]
        _ = s₁ ^ 3 * (b * (2 * d ^ 3 - b ^ 3)) ^ 3 + (s₁ * s₂) ^ 3 * Δ := by ring
    have hd1_eq : d₁ ^ 3 = s₁ ^ 3 * (b * (2 * d ^ 3 - b ^ 3)) ^ 3 := by ring
    omega

/-- Exact Algebraic Factorizations for the Strict Ordering `0 < u' < v' < u₀ < v₀` of the
Degree-4 Cube-Difference Map `(u, v) ↦ (v*(2*u^3 - v^3), u*(2*v^3 - u^3))`:
1. `v' - u' = (v - u) * (v + u)^3`
2. `u₀ - v' = u * (2 * u^3 - v^3)`
3. `v₀ - u₀ = (v^3 + u^3) * (v - u)`. -/
lemma degree4_pair_order_identities (u v : ℤ) :
    let u' := v * (2 * u ^ 3 - v ^ 3)
    let v' := u * (2 * v ^ 3 - u ^ 3)
    let u₀ := (v ^ 3 + u ^ 3) * u
    let v₀ := (v ^ 3 + u ^ 3) * v
    v' - u' = (v - u) * (v + u) ^ 3 ∧
    u₀ - v' = u * (2 * u ^ 3 - v ^ 3) ∧
    v₀ - u₀ = (v ^ 3 + u ^ 3) * (v - u) := by
  intro u' v' u₀ v₀
  refine ⟨by ring, by ring, by ring⟩

/-- For any `0 < u < v` with `v^3 < 2 * u^3`, the degree-4 map produces a strictly ordered 4-edge
`0 < u' < v' < u₀ < v₀` satisfying `u'^3 + v₀^3 = v'^3 + u₀^3`. -/
lemma degree4_nat_strict_four_edge {u v : ℕ}
    (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3) :
    let u' := v * (2 * u ^ 3 - v ^ 3)
    let v' := u * (2 * v ^ 3 - u ^ 3)
    let u₀ := (v ^ 3 + u ^ 3) * u
    let v₀ := (v ^ 3 + u ^ 3) * v
    0 < u' ∧ u' < v' ∧ v' < u₀ ∧ u₀ < v₀ ∧ u' ^ 3 + v₀ ^ 3 = v' ^ 3 + u₀ ^ 3 := by
  intro u' v' u₀ v₀
  have hu3 : u ^ 3 < v ^ 3 := Nat.pow_lt_pow_left huv (by decide)
  have hu2v : u ^ 3 < 2 * v ^ 3 := by omega
  have h_id := degree4_pair_order_identities (u : ℤ) (v : ℤ)
  have h_cube := degree4_cube_diff_identity (u : ℤ) (v : ℤ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (hu.trans huv) (by omega)
  · zify [u', v', le_of_lt hv, le_of_lt hu2v]
    have h1 := h_id.1
    have h_pos : (0 : ℤ) < ((v : ℤ) - (u : ℤ)) * ((v : ℤ) + (u : ℤ)) ^ 3 := by
      apply mul_pos (by omega)
      positivity
    linarith
  · zify [v', u₀, le_of_lt hu2v]
    have h2 := h_id.2.1
    have h_pos : (0 : ℤ) < (u : ℤ) * (2 * (u : ℤ) ^ 3 - (v : ℤ) ^ 3) := by
      apply mul_pos (by omega)
      zify at hv
      linarith
    linarith
  · exact Nat.mul_lt_mul_of_pos_left huv (by positivity)
  · zify [u', v', u₀, v₀, le_of_lt hv, le_of_lt hu2v]
    linarith

/-- For any `0 < u < v` with `v^3 < 2 * u^3`, the `F₃` 3-multiplication map produces a strictly
ordered 4-edge `0 < g₁ * u < g₃ * u < g₃ * v < g₂ * u` satisfying
`(g₁ * u)^3 + (g₂ * u)^3 = (g₃ * u)^3 + (g₃ * v)^3`. -/
lemma f3_nat_strict_four_edge {u v : ℕ}
    (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    0 < g₁ * u ∧ g₁ * u < g₃ * u ∧ g₃ * u < g₃ * v ∧ g₃ * v < g₂ * u ∧
      (g₁ * u) ^ 3 + (g₂ * u) ^ 3 = (g₃ * u) ^ 3 + (g₃ * v) ^ 3 := by
  intro g₁ g₂ g₃
  have hu3 : u ^ 3 < v ^ 3 := Nat.pow_lt_pow_left huv (by decide)
  have hv9 : v ^ 9 < 8 * u ^ 9 := by
    calc v ^ 9
      _ = (v ^ 3) ^ 3 := by ring
      _ < (2 * u ^ 3) ^ 3 := Nat.pow_lt_pow_left hv (by decide)
      _ = 8 * u ^ 9 := by ring
  have hu6v3 : 6 * u ^ 9 < 6 * u ^ 6 * v ^ 3 := by
    calc 6 * u ^ 9 = 6 * u ^ 6 * u ^ 3 := by ring
    _ < 6 * u ^ 6 * v ^ 3 := Nat.mul_lt_mul_of_pos_left hu3 (by positivity)
  have hu3v6 : 3 * u ^ 9 < 3 * u ^ 3 * v ^ 6 := by
    have hu6 : u ^ 6 < v ^ 6 := Nat.pow_lt_pow_left huv (by decide)
    calc 3 * u ^ 9 = 3 * u ^ 3 * u ^ 6 := by ring
    _ < 3 * u ^ 3 * v ^ 6 := Nat.mul_lt_mul_of_pos_left hu6 (by positivity)
  have huv₁ : v ^ 9 < u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 := by omega
  have huv₂ : u ^ 9 < v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 := by
    have hu9 : u ^ 9 < v ^ 9 := Nat.pow_lt_pow_left huv (by decide)
    omega
  have hv_pos : 0 < v := hu.trans huv
  have hg₁_pos : 0 < g₁ := by omega
  have hg₃_pos : 0 < g₃ := by positivity
  have hg₁_lt_g₃ : g₁ < g₃ := by
    zify [g₁, g₃, le_of_lt huv₁]
    have h_gap := f3_gap_identity (u : ℤ) (v : ℤ)
    have h_pos1 : (0 : ℤ) < 3 * (u : ℤ) ^ 2 * ((v : ℤ) - (u : ℤ)) *
        ((u : ℤ) ^ 6 + (u : ℤ) ^ 3 * (v : ℤ) ^ 3 + (v : ℤ) ^ 6) := by
      apply mul_pos
      · apply mul_pos (by positivity) (by omega)
      · positivity
    have h_pos2 : (0 : ℤ) ≤ ((v : ℤ) ^ 3 - (u : ℤ) ^ 3) ^ 2 * ((v : ℤ) ^ 3 + 2 * (u : ℤ) ^ 3) := by
      positivity
    linarith
  have hlt1 : g₁ * u < g₃ * u := Nat.mul_lt_mul_of_pos_right hg₁_lt_g₃ hu
  have hlt2 : g₃ * u < g₃ * v := Nat.mul_lt_mul_of_pos_left huv hg₃_pos
  have h_sum : (g₁ * u) ^ 3 + (g₂ * u) ^ 3 = (g₃ * u) ^ 3 + (g₃ * v) ^ 3 :=
    f3_nat_cube_sum_identity (le_of_lt huv₁) (le_of_lt huv₂)
  have hlt3 : g₃ * v < g₂ * u := by
    have h_cube_lt1 : (g₁ * u) ^ 3 < (g₃ * u) ^ 3 := Nat.pow_lt_pow_left hlt1 (by decide)
    have h_cube_lt3 : (g₃ * v) ^ 3 < (g₂ * u) ^ 3 := by omega
    by_contra! h_le
    have : (g₂ * u) ^ 3 ≤ (g₃ * v) ^ 3 := Nat.pow_le_pow_left h_le 3
    omega
  exact ⟨Nat.mul_pos hg₁_pos hu, hlt1, hlt2, hlt3, h_sum⟩

/-- Inductive step for building an `(R + 1)`-way cube-difference collision from an `R`-way
cube-difference collision via `degree4_nat_strict_four_edge`. -/
lemma degree4_extend_diff_collision {x y : ℕ → ℕ} {Δ : ℕ}
    (hx₀ : 0 < x 0) (hxy₀ : x 0 < y 0) (hy₀ : (y 0) ^ 3 < 2 * (x 0) ^ 3)
    (hΔ : ∀ i, (y i) ^ 3 - (x i) ^ 3 = Δ) :
    let s := (y 0) ^ 3 + (x 0) ^ 3
    let x' (j : ℕ) : ℕ :=
      if j = 0 then y 0 * (2 * (x 0) ^ 3 - (y 0) ^ 3) else s * x (j - 1)
    let y' (j : ℕ) : ℕ :=
      if j = 0 then x 0 * (2 * (y 0) ^ 3 - (x 0) ^ 3) else s * y (j - 1)
    0 < x' 0 ∧ x' 0 < y' 0 ∧ y' 0 < x' 1 ∧ x' 1 < y' 1 ∧
      ∀ j, (y' j) ^ 3 - (x' j) ^ 3 = s ^ 3 * Δ := by
  intro s x' y'
  have h_four := degree4_nat_strict_four_edge hx₀ hxy₀ hy₀
  have h_diff0 := degree4_nat_cube_diff_identity (le_of_lt hxy₀) (le_of_lt hy₀)
  rw [hΔ 0] at h_diff0
  refine ⟨h_four.1, h_four.2.1, h_four.2.2.1, h_four.2.2.2.1, ?_⟩
  intro j
  rcases j with _ | i
  · simp only [x', y', ↓reduceIte]
    change (x 0 * (2 * (y 0) ^ 3 - (x 0) ^ 3)) ^ 3 - (y 0 * (2 * (x 0) ^ 3 - (y 0) ^ 3)) ^ 3 =
      ((y 0) ^ 3 + (x 0) ^ 3) ^ 3 * Δ
    omega
  · simp only [x', y', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    calc (s * y i) ^ 3 - (s * x i) ^ 3
      _ = s ^ 3 * (y i) ^ 3 - s ^ 3 * (x i) ^ 3 := by
        rw [show (s * y i) ^ 3 = s ^ 3 * (y i) ^ 3 by ring,
            show (s * x i) ^ 3 = s ^ 3 * (x i) ^ 3 by ring]
      _ = s ^ 3 * ((y i) ^ 3 - (x i) ^ 3) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = s ^ 3 * Δ := by rw [hΔ i]

/-- Inductive step for building an `(R + 1)`-way cube-sum collision from an `R`-way
cube-sum collision via `f3_nat_strict_four_edge`. -/
lemma f3_extend_sum_collision {x y : ℕ → ℕ} {s₀ : ℕ}
    (hx₀ : 0 < x 0) (hxy₀ : x 0 < y 0) (hy₀ : (y 0) ^ 3 < 2 * (x 0) ^ 3)
    (hs₀ : ∀ i, (x i) ^ 3 + (y i) ^ 3 = s₀) :
    let u := x 0
    let v := y 0
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    let x' (j : ℕ) : ℕ := if j = 0 then g₁ * u else g₃ * x (j - 1)
    let y' (j : ℕ) : ℕ := if j = 0 then g₂ * u else g₃ * y (j - 1)
    0 < x' 0 ∧ x' 0 < x' 1 ∧ x' 1 < y' 1 ∧ y' 1 < y' 0 ∧
      ∀ j, (x' j) ^ 3 + (y' j) ^ 3 = g₃ ^ 3 * s₀ := by
  intro u v g₁ g₂ g₃ x' y'
  have h_four := f3_nat_strict_four_edge hx₀ hxy₀ hy₀
  refine ⟨h_four.1, h_four.2.1, h_four.2.2.1, h_four.2.2.2.1, ?_⟩
  intro j
  rcases j with _ | i
  · simp only [x', y', ↓reduceIte]
    calc (g₁ * u) ^ 3 + (g₂ * u) ^ 3
      _ = (g₃ * u) ^ 3 + (g₃ * v) ^ 3 := h_four.2.2.2.2
      _ = g₃ ^ 3 * (u ^ 3 + v ^ 3) := by ring
      _ = g₃ ^ 3 * s₀ := by rw [hs₀ 0]
  · simp only [x', y', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    calc (g₃ * x i) ^ 3 + (g₃ * y i) ^ 3
      _ = g₃ ^ 3 * ((x i) ^ 3 + (y i) ^ 3) := by ring
      _ = g₃ ^ 3 * s₀ := by rw [hs₀ i]

/-- Unconstrained Binet-Dickson 3-Parameter Cube-Sum Identity over `ℤ`. -/
lemma binet_cube_sum_identity (u v C : ℤ) :
    let M := u ^ 2 + u * v + v ^ 2
    (3 * C * (u * M - 3 * C ^ 3)) ^ 3 + (M ^ 2 - 9 * u * C ^ 3) ^ 3 =
      (3 * C * (v * M - 3 * C ^ 3)) ^ 3 + (M ^ 2 - 9 * v * C ^ 3) ^ 3 := by
  intro M
  ring

/-- Unconstrained Symmetric `Φ_{k, m}` 4-Parameter Cube-Sum Identity over `ℤ`. -/
lemma phi_family_cube_sum_identity (k m u v : ℤ) :
    let phi (a b x y : ℤ) : ℤ :=
      a * ((a ^ 3 + b ^ 3) * y ^ 2 + 6 * b ^ 3 * x * y + 3 * (a ^ 3 - b ^ 3) * x ^ 2)
    (phi k m u v) ^ 3 + (phi m k (-u) v) ^ 3 =
      (phi k m (-u) v) ^ 3 + (phi m k u v) ^ 3 := by
  intro phi
  dsimp only [phi]
  ring

/-- `(U, V, S, T)` Norm-Factorization Identity for the Fermat Cubic Surface over `ℤ`. -/
lemma norm_factorization_cube_diff_identity (U V S T : ℤ) :
    let c₀ := S * (U - 3 * V) - T ^ 2
    let a := S * (U + 3 * V) - T ^ 2
    let b := S ^ 2 - T * (U + 3 * V)
    let d := S ^ 2 - T * (U - 3 * V)
    a ^ 3 + b ^ 3 - (c₀ ^ 3 + d ^ 3) =
      18 * V * (S ^ 3 - T ^ 3) * (U ^ 2 + 3 * V ^ 2 - S * T) := by
  intro c₀ a b d
  ring

/-- Master Elliptic Difference Identity on `E_ρ : (X - ρ)(X^2 + 3) = Z^3`. -/
lemma master_elliptic_diff_identity (s t C A₀ x₀ : ℤ) :
    let μ := s ^ 2 + 3 * t ^ 2
    let A := C * A₀
    let x := C * μ * x₀
    let B := s * A₀ + t * μ * x₀
    let y := C ^ 3 * x₀
    (A + x) ^ 3 - (A - x) ^ 3 - ((B + y) ^ 3 - (B - y) ^ 3) =
      2 * C ^ 3 * x₀ * (3 * t * A₀ - (s * μ - C ^ 3) * x₀) *
        (3 * t * A₀ - (s * μ + C ^ 3) * x₀) := by
  intro μ A x B y
  ring

/-- Master Elliptic Sum Identity on `E_ρ : (X - ρ)(X^2 + 3) = Z^3`. -/
lemma master_elliptic_sum_identity (s t C A₀ x₀ : ℤ) :
    let μ := s ^ 2 + 3 * t ^ 2
    let A' := C * μ * A₀
    let x' := C * x₀
    let B' := C ^ 3 * A₀
    let y' := s * x₀ + t * μ * A₀
    (A' + x') ^ 3 + (A' - x') ^ 3 - ((B' + y') ^ 3 + (B' - y') ^ 3) =
      2 * C ^ 3 * A₀ * (3 * t * x₀ - (s * μ - C ^ 3) * A₀) *
        (3 * t * x₀ - (s * μ + C ^ 3) * A₀) := by
  intro μ A' x' B' y'
  ring

/-- Walsh-Hadamard Inversion Formula reconstructing `(2*a^3, 2*c^3, 2*d^3, 2*b^3)` from the
three invariants `s₀ = a^3 + b^3`, `Δ₁ = c^3 - a^3`, `Δ₂ = d^3 - a^3` of a 4-edge `a^3 + b^3 = c^3 + d^3`. -/
lemma walsh_hadamard_cube_invariants {a c d b : ℤ}
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    let s₀ := a ^ 3 + b ^ 3
    let Δ₁ := c ^ 3 - a ^ 3
    let Δ₂ := d ^ 3 - a ^ 3
    2 * a ^ 3 = s₀ - Δ₁ - Δ₂ ∧
    2 * c ^ 3 = s₀ + Δ₁ - Δ₂ ∧
    2 * d ^ 3 = s₀ - Δ₁ + Δ₂ ∧
    2 * b ^ 3 = s₀ + Δ₁ + Δ₂ := by
  intro s₀ Δ₁ Δ₂
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Uniqueness of a 4-edge `(a, c, d, b)` in `ℕ^4` from its three invariants `(s₀, Δ₁, Δ₂)`:
if two 4-edges share the same `(s₀, Δ₁, Δ₂)`, then they are identical. -/
lemma four_edge_eq_of_invariants_eq {a₁ c₁ d₁ b₁ a₂ c₂ d₂ b₂ s₀ Δ₁ Δ₂ : ℕ}
    (hac₁ : a₁ ≤ c₁) (had₁ : a₁ ≤ d₁)
    (hac₂ : a₂ ≤ c₂) (had₂ : a₂ ≤ d₂)
    (heq₁ : a₁ ^ 3 + b₁ ^ 3 = c₁ ^ 3 + d₁ ^ 3)
    (heq₂ : a₂ ^ 3 + b₂ ^ 3 = c₂ ^ 3 + d₂ ^ 3)
    (hs₀ : a₁ ^ 3 + b₁ ^ 3 = s₀ ∧ a₂ ^ 3 + b₂ ^ 3 = s₀)
    (hΔ₁ : c₁ ^ 3 - a₁ ^ 3 = Δ₁ ∧ c₂ ^ 3 - a₂ ^ 3 = Δ₁)
    (hΔ₂ : d₁ ^ 3 - a₁ ^ 3 = Δ₂ ∧ d₂ ^ 3 - a₂ ^ 3 = Δ₂) :
    a₁ = a₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ b₁ = b₂ := by
  have ha₁c₁ : a₁ ^ 3 ≤ c₁ ^ 3 := Nat.pow_le_pow_left hac₁ 3
  have ha₁d₁ : a₁ ^ 3 ≤ d₁ ^ 3 := Nat.pow_le_pow_left had₁ 3
  have ha₂c₂ : a₂ ^ 3 ≤ c₂ ^ 3 := Nat.pow_le_pow_left hac₂ 3
  have ha₂d₂ : a₂ ^ 3 ≤ d₂ ^ 3 := Nat.pow_le_pow_left had₂ 3
  have ha3 : a₁ ^ 3 = a₂ ^ 3 := by omega
  have hc3 : c₁ ^ 3 = c₂ ^ 3 := by omega
  have hd3 : d₁ ^ 3 = d₂ ^ 3 := by omega
  have hb3 : b₁ ^ 3 = b₂ ^ 3 := by omega
  exact ⟨cube_injective ha3, cube_injective hc3, cube_injective hd3, cube_injective hb3⟩

/-- Fourth-Vertex Exclusion Lemma:
If `S` is cube-Sidon and `u, x, y ∈ S` with `u < x < y`, then any `w : ℕ` satisfying
`u^3 + y^3 = x^3 + w^3` must lie outside `S` (`w ∉ S`). -/
lemma fourth_vertex_not_mem_of_isCubeSidon {S : Finset ℕ} (hS : IsCubeSidon S)
    {u x y w : ℕ} (hu : u ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hux : u < x) (hxy : x < y)
    (heq : u ^ 3 + y ^ 3 = x ^ 3 + w ^ 3) :
    w ∉ S := by
  intro hw
  rcases hS u hu y hy x hx w hw heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Fourth-Vertex Injectivity Lemma:
For a fixed `u : ℕ` and a cube-Sidon set `S`, if two strictly ordered pairs `(x₁, y₁)` and `(x₂, y₂)`
in `S × S` produce the same fourth vertex `w` via `u^3 + yᵢ^3 = xᵢ^3 + w^3`, then
`x₁ = x₂` and `y₁ = y₂`. -/
lemma fourth_vertex_injOn_of_isCubeSidon {S : Finset ℕ} (hS : IsCubeSidon S)
    {u x₁ y₁ x₂ y₂ w : ℕ}
    (hx₁ : x₁ ∈ S) (hy₁ : y₁ ∈ S) (hx₂ : x₂ ∈ S) (hy₂ : y₂ ∈ S)
    (hlt₁ : x₁ < y₁) (hlt₂ : x₂ < y₂)
    (heq₁ : u ^ 3 + y₁ ^ 3 = x₁ ^ 3 + w ^ 3)
    (heq₂ : u ^ 3 + y₂ ^ 3 = x₂ ^ 3 + w ^ 3) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hle₁ : x₁ ^ 3 ≤ y₁ ^ 3 := Nat.pow_le_pow_left (le_of_lt hlt₁) 3
  have hle₂ : x₂ ^ 3 ≤ y₂ ^ 3 := Nat.pow_le_pow_left (le_of_lt hlt₂) 3
  have hdiff : y₁ ^ 3 - x₁ ^ 3 = y₂ ^ 3 - x₂ ^ 3 := by omega
  exact cube_diff_injOn_of_isCubeSidon hS hx₁ hy₁ hx₂ hy₂ hlt₁ hlt₂ hdiff

/-- Link-Graph Excluded-Vertex Lower Bound:
Given `S ⊆ V` with `IsCubeSidon S`, a base vertex `u ∈ S`, and a family of link edges
`(x i, y i)` with fourth vertices `w i ∈ V` (`i ∈ I`) satisfying `u < x i < y i` and
`u^3 + (y i)^3 = (x i)^3 + (w i)^3`, if `i ↦ (x i, y i)` is injective on `I`, then every active
link edge `i ∈ I` with `x i ∈ S ∧ y i ∈ S` maps injectively to a distinct excluded vertex
`w i ∈ V \ S`, so `S.card + (I.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)).card ≤ V.card`. -/
lemma link_graph_sdiff_card_ge {V S I : Finset ℕ} {u : ℕ} {x y w : ℕ → ℕ}
    (hS_sub : S ⊆ V) (hS_sidon : IsCubeSidon S) (hu : u ∈ S)
    (hux : ∀ i ∈ I, u < x i) (hxy : ∀ i ∈ I, x i < y i)
    (hw_mem : ∀ i ∈ I, w i ∈ V)
    (heq : ∀ i ∈ I, u ^ 3 + (y i) ^ 3 = (x i) ^ 3 + (w i) ^ 3)
    (hxy_inj : ∀ i ∈ I, ∀ j ∈ I, x i = x j → y i = y j → i = j) :
    S.card + (I.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)).card ≤ V.card := by
  let I_S := I.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)
  have hw_inj : Set.InjOn w I_S := by
    intro i hi j hj hwij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    have h_pair := fourth_vertex_injOn_of_isCubeSidon hS_sidon
      hi.2.1 hi.2.2 hj.2.1 hj.2.2 (hxy i hi.1) (hxy j hj.1)
      (heq i hi.1) ((heq j hj.1).trans (by rw [hwij]))
    exact hxy_inj i hi.1 j hj.1 h_pair.1 h_pair.2
  have hw_sub : I_S.image w ⊆ V \ S := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_sdiff]
    exact ⟨hw_mem i hi.1, fourth_vertex_not_mem_of_isCubeSidon hS_sidon hu
      hi.2.1 hi.2.2 (hux i hi.1) (hxy i hi.1) (heq i hi.1)⟩
  have h_sdiff_ge : I_S.card ≤ (V \ S).card := by
    rw [← Finset.card_image_of_injOn hw_inj]
    exact Finset.card_le_card hw_sub
  have h_part : (V \ S).card + S.card = V.card :=
    Finset.card_sdiff_add_card_eq_card hS_sub
  change S.card + I_S.card ≤ V.card
  omega

/-- Target-Fiber Link Bound:
Even when `x i, y i` lie outside the target fiber `V₀`, if `w i ∈ V₀` and
`u^3 + (y i)^3 = (x i)^3 + (w i)^3` with `u ∈ S`, `u ≠ x i`, and `x i < y i`,
then `(S ∩ V₀).card + (I.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)).card ≤ V₀.card`. -/
lemma target_fiber_link_card_le {V₀ S I : Finset ℕ} {u : ℕ} {x y w : ℕ → ℕ}
    (hS_sidon : IsCubeSidon S) (hu : u ∈ S)
    (hux : ∀ i ∈ I, u ≠ x i) (hxy : ∀ i ∈ I, x i < y i)
    (hw_mem : ∀ i ∈ I, w i ∈ V₀)
    (heq : ∀ i ∈ I, u ^ 3 + (y i) ^ 3 = (x i) ^ 3 + (w i) ^ 3)
    (hxy_inj : ∀ i ∈ I, ∀ j ∈ I, x i = x j → y i = y j → i = j) :
    (S ∩ V₀).card + (I.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)).card ≤ V₀.card := by
  let I_S := I.filter (fun i ↦ x i ∈ S ∧ y i ∈ S)
  have hw_inj : Set.InjOn w I_S := by
    intro i hi j hj hwij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    have h_pair := fourth_vertex_injOn_of_isCubeSidon hS_sidon
      hi.2.1 hi.2.2 hj.2.1 hj.2.2 (hxy i hi.1) (hxy j hj.1)
      (heq i hi.1) ((heq j hj.1).trans (by rw [hwij]))
    exact hxy_inj i hi.1 j hj.1 h_pair.1 h_pair.2
  have hw_sub : I_S.image w ⊆ V₀ \ (S ∩ V₀) := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨hw_mem i hi.1, ?_⟩
    rintro ⟨hwS, _⟩
    have hne_ux := hux i hi.1
    have hlt_xy := hxy i hi.1
    rcases hS_sidon u hu (y i) hi.2.2 (x i) hi.2.1 (w i) hwS (heq i hi.1) with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_ux h1
    · omega
  have h_sdiff_ge : I_S.card ≤ (V₀ \ (S ∩ V₀)).card := by
    rw [← Finset.card_image_of_injOn hw_inj]
    exact Finset.card_le_card hw_sub
  have h_part : (V₀ \ (S ∩ V₀)).card + (S ∩ V₀).card = V₀.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  change (S ∩ V₀).card + I_S.card ≤ V₀.card
  omega

/-- For any finite set of natural numbers `A : Finset ℕ`, twice the number of strictly ordered
pairs `(x, y) ∈ A ×ˢ A` with `x < y` plus `A.card` equals `A.card * A.card`. -/
lemma two_mul_card_lt_add_card_eq_sq (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card + A.card = A.card * A.card := by
  let L := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let G := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.2 < p.1)
  let D := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 = p.2)
  have h_swap_card : G.card = L.card := by
    let swap (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)
    have h_inj : Set.InjOn swap G := by
      intro p₁ _ p₂ _ h
      ext <;> [exact (Prod.ext_iff.mp h).2; exact (Prod.ext_iff.mp h).1]
    have h_img : G.image swap = L := by
      ext ⟨a, b⟩
      simp only [G, L, swap, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, heq⟩
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨⟨hy, hx⟩, hlt⟩
      · rintro ⟨⟨ha, hb⟩, hlt⟩
        exact ⟨b, a, ⟨⟨hb, ha⟩, hlt⟩, rfl⟩
    rw [← h_img, Finset.card_image_of_injOn h_inj]
  have h_diag_card : D.card = A.card := by
    let diag (x : ℕ) : ℕ × ℕ := (x, x)
    have h_inj : Function.Injective diag := fun x y h ↦ (Prod.ext_iff.mp h).1
    have h_img : A.image diag = D := by
      ext ⟨a, b⟩
      simp only [D, diag, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨x, hx, heq⟩
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
        exact ⟨⟨hx, hx⟩, rfl⟩
      · rintro ⟨⟨ha, _⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [← h_img, Finset.card_image_of_injective _ h_inj]
  have h_disj_LG : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hpL hpG
    simp only [L, G, Finset.mem_filter] at hpL hpG
    omega
  have h_disj_LGD : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_left]
    intro p hpLG hpD
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter] at hpLG hpD
    rcases hpLG with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  have h_union : (L ∪ G) ∪ D = A ×ˢ A := by
    ext ⟨a, b⟩
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  have h_total : L.card + G.card + D.card = A.card * A.card := by
    rw [← Finset.card_union_of_disjoint h_disj_LG,
        ← Finset.card_union_of_disjoint h_disj_LGD,
        h_union, Finset.card_product]
  change 2 * L.card + A.card = A.card * A.card
  omega

/-- Clique Link-Graph Quadratic Exclusion Bound:
Given a set `U : Finset ℕ`, a target set `V₀ : Finset ℕ`, a cube-Sidon set `S`, and a base vertex
`u ∈ S \ U`, if for every strictly ordered pair `(x, y)` in `U` (`x < y`) there is a fourth vertex
`w (x, y) ∈ V₀` with `u^3 + y^3 = x^3 + (w (x, y))^3`, then
`2 * (S ∩ V₀).card + (S ∩ U).card * (S ∩ U).card ≤ 2 * V₀.card + (S ∩ U).card`. -/
lemma clique_link_quadratic_card_le {U V₀ S : Finset ℕ} {u : ℕ} {w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S) (huS : u ∈ S) (huU : u ∉ U)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      u ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3) :
    2 * (S ∩ V₀).card + (S ∩ U).card * (S ∩ U).card ≤ 2 * V₀.card + (S ∩ U).card := by
  let A := S ∩ U
  let P_A := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have hPA_sub : P_A ⊆ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2) := by
    intro p hp
    simp only [P_A, A, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp ⊢
    exact ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2⟩
  have hw_inj : Set.InjOn w P_A := by
    intro p₁ hp₁ p₂ hp₂ hwp
    have hp₁U := hPA_sub hp₁
    have hp₂U := hPA_sub hp₂
    simp only [P_A, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
      Finset.mem_inter] at hp₁ hp₂
    have h_eq := fourth_vertex_injOn_of_isCubeSidon hS_sidon
      hp₁.1.1.1 hp₁.1.2.1 hp₂.1.1.1 hp₂.1.2.1 hp₁.2 hp₂.2
      (heq p₁ hp₁U) ((heq p₂ hp₂U).trans (by rw [hwp]))
    exact Prod.ext h_eq.1 h_eq.2
  have hw_sub : P_A.image w ⊆ V₀ \ (S ∩ V₀) := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨p, hp, rfl⟩
    have hpU := hPA_sub hp
    simp only [P_A, A, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp
    rw [Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨hw_mem p hpU, ?_⟩
    rintro ⟨hwS, _⟩
    have hne_ux : u ≠ p.1 := fun h ↦ huU (h ▸ hp.1.1.2)
    have hlt_xy : p.1 < p.2 := hp.2
    rcases hS_sidon u huS p.2 hp.1.2.1 p.1 hp.1.1.1 (w p) hwS (heq p hpU) with
      ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_ux h1
    · omega
  have h_sdiff_ge : P_A.card ≤ (V₀ \ (S ∩ V₀)).card := by
    rw [← Finset.card_image_of_injOn hw_inj]
    exact Finset.card_le_card hw_sub
  have h_part : (V₀ \ (S ∩ V₀)).card + (S ∩ V₀).card = V₀.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have h_sq := two_mul_card_lt_add_card_eq_sq A
  change 2 * P_A.card + A.card = A.card * A.card at h_sq
  change 2 * (S ∩ V₀).card + A.card * A.card ≤ 2 * V₀.card + A.card
  omega

/-- Clique Disjoint Partner-Pairs Quadratic Exclusion Bound:
Given a clique `U : Finset ℕ`, a target set `V₀ : Finset ℕ`, and a cube-Sidon set `S`, if every
strictly ordered pair `p = (x, y)` in `U` (`x < y`) has a partner pair `{u p, w p} ⊆ V₀` with
`u p ≠ x`, `(u p)^3 + y^3 = x^3 + (w p)^3`, and the partner pairs `{u p, w p}` are pairwise
disjoint across `p`, then every active pair `p` in `S ∩ U` excludes at least one vertex from
`{u p, w p} ⊆ V₀`, yielding
`2 * (S ∩ V₀).card + (S ∩ U).card * (S ∩ U).card ≤ 2 * V₀.card + (S ∩ U).card`. -/
lemma clique_partner_pairs_card_le {U V₀ S : Finset ℕ} {u w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S)
    (hu_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p ∈ V₀)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (hux : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p ≠ p.1)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      (u p) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3)
    (h_disj : ∀ p₁ ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ p₂ ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), p₁ ≠ p₂ →
        Disjoint ({u p₁, w p₁} : Finset ℕ) ({u p₂, w p₂} : Finset ℕ)) :
    2 * (S ∩ V₀).card + (S ∩ U).card * (S ∩ U).card ≤ 2 * V₀.card + (S ∩ U).card := by
  let A := S ∩ U
  let P_A := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  let block (p : ℕ × ℕ) : Finset ℕ := ({u p, w p} : Finset ℕ) \ (S ∩ V₀)
  have hPA_sub : P_A ⊆ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2) := by
    intro p hp
    simp only [P_A, A, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp ⊢
    exact ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2⟩
  have h_pw_disj : (P_A : Set (ℕ × ℕ)).PairwiseDisjoint block := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁U := hPA_sub hp₁
    have hp₂U := hPA_sub hp₂
    exact (h_disj p₁ hp₁U p₂ hp₂U hne).mono Finset.sdiff_subset Finset.sdiff_subset
  have h_block_ge_one : ∀ p ∈ P_A, 1 ≤ (block p).card := by
    intro p hp
    have hpU := hPA_sub hp
    simp only [P_A, A, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at hp
    rw [Finset.one_le_card]
    by_cases huS : u p ∈ S
    · refine ⟨w p, ?_⟩
      simp only [block, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_inter, or_true, true_and]
      rintro ⟨hwS, _⟩
      have hne_ux := hux p hpU
      have hlt_xy : p.1 < p.2 := hp.2
      rcases hS_sidon (u p) huS p.2 hp.1.2.1 p.1 hp.1.1.1 (w p) hwS (heq p hpU) with
        ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne_ux h1
      · omega
    · refine ⟨u p, ?_⟩
      simp only [block, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_inter, true_or, true_and]
      rintro ⟨huS', _⟩
      exact huS huS'
  have h_union_sub : P_A.biUnion block ⊆ V₀ \ (S ∩ V₀) := by
    intro z hz
    simp only [block, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hz ⊢
    rcases hz with ⟨p, hp, ⟨rfl | rfl, hz_not⟩⟩
    · exact ⟨hu_mem p (hPA_sub hp), hz_not⟩
    · exact ⟨hw_mem p (hPA_sub hp), hz_not⟩
  have h_sdiff_ge : P_A.card ≤ (V₀ \ (S ∩ V₀)).card := by
    calc P_A.card
      _ = ∑ _p ∈ P_A, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ P_A, (block p).card := Finset.sum_le_sum h_block_ge_one
      _ = (P_A.biUnion block).card := (Finset.card_biUnion h_pw_disj).symm
      _ ≤ (V₀ \ (S ∩ V₀)).card := Finset.card_le_card h_union_sub
  have h_part : (V₀ \ (S ∩ V₀)).card + (S ∩ V₀).card = V₀.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have h_sq := two_mul_card_lt_add_card_eq_sq A
  change 2 * P_A.card + A.card = A.card * A.card at h_sq
  change 2 * (S ∩ V₀).card + A.card * A.card ≤ 2 * V₀.card + A.card
  omega

/-- The set of scaled cube differences `γ^3 * (y^3 - x^3)` generated by strictly ordered pairs
`(x, y)` in `fiber S B γ`. -/
def scaledCubeDiffs (S B : Finset ℕ) (γ : ℕ) : Finset ℕ :=
  (((fiber S B γ) ×ˢ (fiber S B γ)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).image
    (fun p : ℕ × ℕ ↦ (γ * p.2) ^ 3 - (γ * p.1) ^ 3)

/-- Exact Quadratic Cardinality of `scaledCubeDiffs S B γ`:
For any cube-Sidon set `S` and `0 < γ`,
`2 * (scaledCubeDiffs S B γ).card + (fiber S B γ).card = (fiber S B γ).card * (fiber S B γ).card`. -/
lemma two_mul_card_scaledCubeDiffs_add_card_eq_sq {S B : Finset ℕ} {γ : ℕ}
    (hγ : 0 < γ) (hS : IsCubeSidon S) :
    2 * (scaledCubeDiffs S B γ).card + (fiber S B γ).card =
      (fiber S B γ).card * (fiber S B γ).card := by
  let A := fiber S B γ
  let L := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have h_inj : Set.InjOn (fun p : ℕ × ℕ ↦ (γ * p.2) ^ 3 - (γ * p.1) ^ 3) L := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [L, A, fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hlt₁ : γ * p₁.1 < γ * p₁.2 := Nat.mul_lt_mul_of_pos_left hp₁.2 hγ
    have hlt₂ : γ * p₂.1 < γ * p₂.2 := Nat.mul_lt_mul_of_pos_left hp₂.2 hγ
    have h_eq := cube_diff_injOn_of_isCubeSidon hS
      hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hlt₁ hlt₂ heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hγ h_eq.1) (Nat.eq_of_mul_eq_mul_left hγ h_eq.2)
  have h_card : (scaledCubeDiffs S B γ).card = L.card :=
    Finset.card_image_of_injOn h_inj
  rw [h_card]
  exact two_mul_card_lt_add_card_eq_sq A

/-- Disjointness of `scaledCubeDiffs S B γ` across disjoint fibers `γ₁ * B` and `γ₂ * B`:
If `B.image (γ₁ * ·)` and `B.image (γ₂ * ·)` are disjoint and `S` is cube-Sidon, then
`scaledCubeDiffs S B γ₁` and `scaledCubeDiffs S B γ₂` are disjoint. -/
lemma disjoint_scaledCubeDiffs_of_disjoint_fibers {S B : Finset ℕ} {γ₁ γ₂ : ℕ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hS : IsCubeSidon S)
    (h_disj : Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    Disjoint (scaledCubeDiffs S B γ₁) (scaledCubeDiffs S B γ₂) := by
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  simp only [scaledCubeDiffs, fiber, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists] at hd₁ hd₂
  rcases hd₁ with ⟨x₁, y₁, ⟨⟨⟨hx₁B, hx₁S⟩, ⟨hy₁B, hy₁S⟩⟩, hlt₁⟩, rfl⟩
  rcases hd₂ with ⟨x₂, y₂, ⟨⟨⟨hx₂B, hx₂S⟩, ⟨hy₂B, hy₂S⟩⟩, hlt₂⟩, heq⟩
  have h_mul_lt₁ : γ₁ * x₁ < γ₁ * y₁ := Nat.mul_lt_mul_of_pos_left hlt₁ hγ₁
  have h_mul_lt₂ : γ₂ * x₂ < γ₂ * y₂ := Nat.mul_lt_mul_of_pos_left hlt₂ hγ₂
  have h_eq := cube_diff_injOn_of_isCubeSidon hS hx₁S hy₁S hx₂S hy₂S h_mul_lt₁ h_mul_lt₂ heq.symm
  rw [Finset.disjoint_left] at h_disj
  exact h_disj (Finset.mem_image_of_mem _ hx₁B) (h_eq.1 ▸ Finset.mem_image_of_mem _ hx₂B)

/-- Exact Multi-Fiber Sum-of-Squares Identity for `scaledCubeDiffs`:
Across any collection `Γ` of positive multipliers whose fibers `B.image (γ * ·)` are pairwise
disjoint, the sum of squares of fiber cardinalities `(fiber S B γ).card^2` equals
`2 * (Γ.biUnion (scaledCubeDiffs S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card`. -/
lemma sum_fiber_sq_eq_two_mul_card_biUnion_scaledCubeDiffs {S B Γ : Finset ℕ}
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ) (hS : IsCubeSidon S)
    (h_disj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    2 * (Γ.biUnion (scaledCubeDiffs S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card =
      ∑ γ ∈ Γ, (fiber S B γ).card * (fiber S B γ).card := by
  have h_pw : (Γ : Set ℕ).PairwiseDisjoint (scaledCubeDiffs S B) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    rw [Finset.mem_coe] at hγ₁ hγ₂
    exact disjoint_scaledCubeDiffs_of_disjoint_fibers
      (hγ_pos γ₁ hγ₁) (hγ_pos γ₂ hγ₂) hS (h_disj γ₁ hγ₁ γ₂ hγ₂ hne)
  rw [Finset.card_biUnion h_pw, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ hγ
  exact two_mul_card_scaledCubeDiffs_add_card_eq_sq (hγ_pos γ hγ) hS

/-- The set of scaled cube sums `(γ * x)^3 + (γ * y)^3` generated by strictly ordered pairs
`(x, y)` in `fiber S B γ`. -/
def scaledCubeSums (S B : Finset ℕ) (γ : ℕ) : Finset ℕ :=
  (((fiber S B γ) ×ˢ (fiber S B γ)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).image
    (fun p : ℕ × ℕ ↦ (γ * p.1) ^ 3 + (γ * p.2) ^ 3)

/-- Exact Quadratic Cardinality of `scaledCubeSums S B γ`:
For any cube-Sidon set `S` and `0 < γ`,
`2 * (scaledCubeSums S B γ).card + (fiber S B γ).card = (fiber S B γ).card * (fiber S B γ).card`. -/
lemma two_mul_card_scaledCubeSums_add_card_eq_sq {S B : Finset ℕ} {γ : ℕ}
    (hγ : 0 < γ) (hS : IsCubeSidon S) :
    2 * (scaledCubeSums S B γ).card + (fiber S B γ).card =
      (fiber S B γ).card * (fiber S B γ).card := by
  let A := fiber S B γ
  let L := (A ×ˢ A).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
  have h_inj : Set.InjOn (fun p : ℕ × ℕ ↦ (γ * p.1) ^ 3 + (γ * p.2) ^ 3) L := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [L, A, fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    have hle₁ : γ * p₁.1 ≤ γ * p₁.2 := Nat.mul_le_mul_left γ (le_of_lt hp₁.2)
    have hle₂ : γ * p₂.1 ≤ γ * p₂.2 := Nat.mul_le_mul_left γ (le_of_lt hp₂.2)
    have h_eq := cube_sum_injOn_of_isCubeSidon hS
      hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hle₁ hle₂ heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hγ h_eq.1) (Nat.eq_of_mul_eq_mul_left hγ h_eq.2)
  have h_card : (scaledCubeSums S B γ).card = L.card :=
    Finset.card_image_of_injOn h_inj
  rw [h_card]
  exact two_mul_card_lt_add_card_eq_sq A

/-- Disjointness of `scaledCubeSums S B γ` across disjoint fibers `γ₁ * B` and `γ₂ * B`. -/
lemma disjoint_scaledCubeSums_of_disjoint_fibers {S B : Finset ℕ} {γ₁ γ₂ : ℕ}
    (hS : IsCubeSidon S)
    (h_disj : Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    Disjoint (scaledCubeSums S B γ₁) (scaledCubeSums S B γ₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  simp only [scaledCubeSums, fiber, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists] at hs₁ hs₂
  rcases hs₁ with ⟨x₁, y₁, ⟨⟨⟨hx₁B, hx₁S⟩, ⟨hy₁B, hy₁S⟩⟩, hlt₁⟩, rfl⟩
  rcases hs₂ with ⟨x₂, y₂, ⟨⟨⟨hx₂B, hx₂S⟩, ⟨hy₂B, hy₂S⟩⟩, hlt₂⟩, heq⟩
  have h_mul_le₁ : γ₁ * x₁ ≤ γ₁ * y₁ := Nat.mul_le_mul_left γ₁ (le_of_lt hlt₁)
  have h_mul_le₂ : γ₂ * x₂ ≤ γ₂ * y₂ := Nat.mul_le_mul_left γ₂ (le_of_lt hlt₂)
  have h_eq := cube_sum_injOn_of_isCubeSidon hS hx₁S hy₁S hx₂S hy₂S h_mul_le₁ h_mul_le₂ heq.symm
  rw [Finset.disjoint_left] at h_disj
  exact h_disj (Finset.mem_image_of_mem _ hx₁B) (h_eq.1 ▸ Finset.mem_image_of_mem _ hx₂B)

/-- Exact Multi-Fiber Sum-of-Squares Identity for `scaledCubeSums`. -/
lemma sum_fiber_sq_eq_two_mul_card_biUnion_scaledCubeSums {S B Γ : Finset ℕ}
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ) (hS : IsCubeSidon S)
    (h_disj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    2 * (Γ.biUnion (scaledCubeSums S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card =
      ∑ γ ∈ Γ, (fiber S B γ).card * (fiber S B γ).card := by
  have h_pw : (Γ : Set ℕ).PairwiseDisjoint (scaledCubeSums S B) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    rw [Finset.mem_coe] at hγ₁ hγ₂
    exact disjoint_scaledCubeSums_of_disjoint_fibers hS (h_disj γ₁ hγ₁ γ₂ hγ₂ hne)
  rw [Finset.card_biUnion h_pw, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ hγ
  exact two_mul_card_scaledCubeSums_add_card_eq_sq (hγ_pos γ hγ) hS

/-- Order Disjointness of Scaled Fibers:
If every element of `γ₁ * B` is strictly less than every element of `γ₂ * B`, then
`B.image (γ₁ * ·)` and `B.image (γ₂ * ·)` are disjoint. -/
lemma disjoint_image_mul_of_lt {B : Finset ℕ} {γ₁ γ₂ : ℕ}
    (hlt : ∀ x ∈ B, ∀ y ∈ B, γ₁ * x < γ₂ * y) :
    Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [Finset.mem_image] at hz₁ hz₂
  rcases hz₁ with ⟨x, hx, rfl⟩
  rcases hz₂ with ⟨y, hy, heq⟩
  have := hlt x hx y hy
  omega

/-- Short-Interval Order Disjointness of Scaled Fibers:
If `B ⊆ Icc T (T + d)` and `γ₁ < γ₂` with `γ₁ * d < (γ₂ - γ₁) * T`, then
`B.image (γ₁ * ·)` and `B.image (γ₂ * ·)` are disjoint. -/
lemma disjoint_image_mul_of_short_interval {B : Finset ℕ} {T d γ₁ γ₂ : ℕ}
    (hB_sub : ∀ b ∈ B, T ≤ b ∧ b ≤ T + d)
    (hγ_lt : γ₁ < γ₂)
    (h_short : γ₁ * d < (γ₂ - γ₁) * T) :
    Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b)) := by
  apply disjoint_image_mul_of_lt
  intro x hx y hy
  have hx_le : x ≤ T + d := (hB_sub x hx).2
  have hy_ge : T ≤ y := (hB_sub y hy).1
  have h1 : γ₁ * x ≤ γ₁ * (T + d) := Nat.mul_le_mul_left γ₁ hx_le
  have h2 : γ₂ * T ≤ γ₂ * y := Nat.mul_le_mul_left γ₂ hy_ge
  have h3 : γ₁ * T + (γ₂ - γ₁) * T = γ₂ * T := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (le_of_lt hγ_lt)]
  have h4 : γ₁ * (T + d) = γ₁ * T + γ₁ * d := Nat.left_distrib γ₁ T d
  omega

/-- Row-Column Fiber Duality (`sum_fiber_comm`):
For any `S Γ B : Finset ℕ`, the sum of horizontal fiber cardinalities `(fiber S B γ).card` over
`γ ∈ Γ` equals the sum of vertical column-slice cardinalities `(fiber S Γ b).card` over `b ∈ B`. -/
lemma sum_fiber_comm (S Γ B : Finset ℕ) :
    ∑ γ ∈ Γ, (fiber S B γ).card = ∑ b ∈ B, (fiber S Γ b).card := by
  have h_row : ∀ γ ∈ Γ, (fiber S B γ).card = ∑ b ∈ B, if γ * b ∈ S then 1 else 0 := by
    intro γ _
    simp only [fiber, Finset.card_filter]
  have h_col : ∀ b ∈ B, (fiber S Γ b).card = ∑ γ ∈ Γ, if γ * b ∈ S then 1 else 0 := by
    intro b _
    simp only [fiber, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro γ _
    rw [mul_comm]
  rw [Finset.sum_congr rfl h_row, Finset.sum_congr rfl h_col, Finset.sum_comm]

/-- Dual Row-Column Upper Bound on `S ⊆ Γ * B`:
If every cube-Sidon subset of `B` has cardinality `≤ K_B` and every cube-Sidon subset of `Γ` has
cardinality `≤ K_Γ`, then any cube-Sidon subset `S ⊆ Γ.biUnion (fun γ ↦ B.image (γ * ·))` satisfies
`S.card ≤ min (Γ.card * K_B) (B.card * K_Γ)`. -/
lemma card_le_min_row_col_of_subset_mul {S Γ B : Finset ℕ} {K_B K_Γ : ℕ}
    (hS_sidon : IsCubeSidon S)
    (hS_sub : S ⊆ Γ.biUnion (fun γ ↦ B.image (fun b ↦ γ * b)))
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hB_bound : ∀ A ⊆ B, IsCubeSidon A → A.card ≤ K_B)
    (hΓ_bound : ∀ C ⊆ Γ, IsCubeSidon C → C.card ≤ K_Γ) :
    S.card ≤ min (Γ.card * K_B) (B.card * K_Γ) := by
  have hS_eq : S = Γ.biUnion (fun γ ↦ S ∩ B.image (fun b ↦ γ * b)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp (hS_sub hx) with ⟨γ, hγ, hxB⟩
      exact ⟨γ, hγ, hx, hxB⟩
    · rintro ⟨γ, _, hx, _⟩
      exact hx
  have h_card_le : S.card ≤ ∑ γ ∈ Γ, (fiber S B γ).card := by
    calc S.card
      _ = (Γ.biUnion (fun γ ↦ S ∩ B.image (fun b ↦ γ * b))).card := by rw [← hS_eq]
      _ ≤ ∑ γ ∈ Γ, (S ∩ B.image (fun b ↦ γ * b)).card := Finset.card_biUnion_le
      _ = ∑ γ ∈ Γ, (fiber S B γ).card := by
        apply Finset.sum_congr rfl
        intro γ hγ
        exact card_inter_image_eq_card_fiber (hγ_pos γ hγ)
  have h_row_bound : ∑ γ ∈ Γ, (fiber S B γ).card ≤ Γ.card * K_B := by
    calc ∑ γ ∈ Γ, (fiber S B γ).card
      _ ≤ ∑ _γ ∈ Γ, K_B := by
        apply Finset.sum_le_sum
        intro γ hγ
        exact hB_bound (fiber S B γ) (fiber_subset S B γ) (fiber_isCubeSidon (hγ_pos γ hγ) hS_sidon)
      _ = Γ.card * K_B := by rw [Finset.sum_const, smul_eq_mul]
  have h_col_bound : ∑ b ∈ B, (fiber S Γ b).card ≤ B.card * K_Γ := by
    calc ∑ b ∈ B, (fiber S Γ b).card
      _ ≤ ∑ _b ∈ B, K_Γ := by
        apply Finset.sum_le_sum
        intro b hb
        exact hΓ_bound (fiber S Γ b) (fiber_subset S Γ b) (fiber_isCubeSidon (hb_pos b hb) hS_sidon)
      _ = B.card * K_Γ := by rw [Finset.sum_const, smul_eq_mul]
  rw [le_min_iff]
  refine ⟨h_card_le.trans h_row_bound, ?_⟩
  rw [sum_fiber_comm] at h_card_le
  exact h_card_le.trans h_col_bound

/-- L-Shaped `F₃` 3-to-1 Exclusion Lemma:
For `0 < u < v` with `v^3 < 2 * u^3`, let `(g₁, g₂, g₃)` be the `F₃` multipliers of `(u, v)`.
In any cube-Sidon set `S`, if `u * z` belongs to the three fibers of `g₁`, `g₂`, and `g₃`
(`g₁ * (u * z) ∈ S`, `g₂ * (u * z) ∈ S`, `g₃ * (u * z) ∈ S` for `0 < z`), then `v * z` is
excluded from the fiber of `g₃` (`g₃ * (v * z) ∉ S`). -/
lemma f3_three_to_one_not_mem {S : Finset ℕ} (hS : IsCubeSidon S)
    {u v z : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3) (hz : 0 < z) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    g₁ * (u * z) ∈ S → g₂ * (u * z) ∈ S → g₃ * (u * z) ∈ S → g₃ * (v * z) ∉ S := by
  intro g₁ g₂ g₃ h1 h2 h3 h4
  have h_four := f3_nat_strict_four_edge hu huv hv
  have hlt1 : g₁ * (u * z) < g₃ * (u * z) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h_four.2.1 hz
  have hlt2 : g₃ * (u * z) < g₃ * (v * z) := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h_four.2.2.1 hz
  have h_eq : (g₁ * (u * z)) ^ 3 + (g₂ * (u * z)) ^ 3 =
      (g₃ * (u * z)) ^ 3 + (g₃ * (v * z)) ^ 3 := by
    calc (g₁ * (u * z)) ^ 3 + (g₂ * (u * z)) ^ 3
      _ = ((g₁ * u) ^ 3 + (g₂ * u) ^ 3) * z ^ 3 := by ring
      _ = ((g₃ * u) ^ 3 + (g₃ * v) ^ 3) * z ^ 3 := by rw [h_four.2.2.2.2]
      _ = (g₃ * (u * z)) ^ 3 + (g₃ * (v * z)) ^ 3 := by ring
  rcases hS (g₁ * (u * z)) h1 (g₂ * (u * z)) h2 (g₃ * (u * z)) h3 (g₃ * (v * z)) h4 h_eq with
    ⟨heq1, _⟩ | ⟨heq1, _⟩ <;> omega

/-- Quantitative `r`-Wise Overlap Lower Bound across `M` subsets `F i ⊆ B`:
For any `1 ≤ r`, let `C x = ((range M).filter (fun i ↦ x ∈ F i)).card` be the cover multiplicity
of `x ∈ B`. Then
`∑ i ∈ range M, (F i).card ≤ (r - 1) * B.card + M * (B.filter (fun x ↦ r ≤ C x)).card`. -/
lemma sum_card_le_mul_pred_add_filter_multiplicity {B : Finset ℕ} {M r : ℕ}
    {F : ℕ → Finset ℕ} (hr : 1 ≤ r) (h_sub : ∀ i ∈ Finset.range M, F i ⊆ B) :
    let C (x : ℕ) : ℕ := ((Finset.range M).filter (fun i ↦ x ∈ F i)).card
    ∑ i ∈ Finset.range M, (F i).card ≤
      (r - 1) * B.card + M * (B.filter (fun x ↦ r ≤ C x)).card := by
  intro C
  have h_row : ∀ i ∈ Finset.range M, (F i).card = ∑ x ∈ B, if x ∈ F i then 1 else 0 := by
    intro i hi
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (h_sub i hi)]
  have h_col : ∀ x ∈ B, C x = ∑ i ∈ Finset.range M, if x ∈ F i then 1 else 0 := by
    intro x _
    simp only [C, Finset.card_filter]
  have h_sum_eq : ∑ i ∈ Finset.range M, (F i).card = ∑ x ∈ B, C x := by
    rw [Finset.sum_congr rfl h_row, Finset.sum_comm, ← Finset.sum_congr rfl h_col]
  have h_C_le_M : ∀ x ∈ B, C x ≤ M := by
    intro x _
    calc C x
      _ ≤ (Finset.range M).card := Finset.card_filter_le _ _
      _ = M := Finset.card_range M
  have h_pointwise : ∀ x ∈ B, C x ≤ (r - 1) + M * (if r ≤ C x then 1 else 0) := by
    intro x hx
    by_cases hrx : r ≤ C x
    · simp only [hrx, ↓reduceIte, mul_one]
      have := h_C_le_M x hx
      omega
    · simp only [hrx, ↓reduceIte, mul_zero, add_zero]
      omega
  calc ∑ i ∈ Finset.range M, (F i).card
    _ = ∑ x ∈ B, C x := h_sum_eq
    _ ≤ ∑ x ∈ B, ((r - 1) + M * (if r ≤ C x then 1 else 0)) := Finset.sum_le_sum h_pointwise
    _ = (∑ _x ∈ B, (r - 1)) + M * ∑ x ∈ B, (if r ≤ C x then 1 else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (r - 1) * B.card + M * (B.filter (fun x ↦ r ≤ C x)).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm B.card, Finset.card_filter]

/-- Existence of an `r`-Wise Overlap Point:
If `1 ≤ r`, `F i ⊆ B` for all `i ∈ range M`, and `(r - 1) * B.card < ∑ i ∈ range M, (F i).card`,
then there exists `x ∈ B` belonging to at least `r` of the sets `F i` (`i ∈ range M`). -/
lemma exists_multiplicity_ge_of_sum_card_gt {B : Finset ℕ} {M r : ℕ}
    {F : ℕ → Finset ℕ} (hr : 1 ≤ r) (h_sub : ∀ i ∈ Finset.range M, F i ⊆ B)
    (h_gt : (r - 1) * B.card < ∑ i ∈ Finset.range M, (F i).card) :
    ∃ x ∈ B, r ≤ ((Finset.range M).filter (fun i ↦ x ∈ F i)).card := by
  have h_bound := sum_card_le_mul_pred_add_filter_multiplicity hr h_sub
  dsimp only at h_bound
  have h_pos : 0 < (B.filter (fun x ↦ r ≤ ((Finset.range M).filter (fun i ↦ x ∈ F i)).card)).card := by
    by_contra h_zero
    have h_eq_zero : (B.filter (fun x ↦ r ≤ ((Finset.range M).filter (fun i ↦ x ∈ F i)).card)).card = 0 :=
      Nat.eq_zero_of_not_pos h_zero
    rw [h_eq_zero, mul_zero, add_zero] at h_bound
    omega
  rcases Finset.card_pos.mp h_pos with ⟨x, hx⟩
  rw [Finset.mem_filter] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- 2-to-2 `degree4` Exclusion Lemma:
For `0 < u < v` with `v^3 < 2 * u^3`, let `h₁ = 2 * v^3 - u^3`, `h₂ = 2 * u^3 - v^3`,
and `h₃ = v^3 + u^3`. In any cube-Sidon set `S`, if `u * z` belongs to the fibers of `h₁` and `h₃`
and `v * z` belongs to the fiber of `h₂` (for `0 < z`), then `v * z` is excluded from the fiber of `h₃`. -/
lemma degree4_two_to_two_not_mem {S : Finset ℕ} (hS : IsCubeSidon S)
    {u v z : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3) (hz : 0 < z) :
    let h₁ := 2 * v ^ 3 - u ^ 3
    let h₂ := 2 * u ^ 3 - v ^ 3
    let h₃ := v ^ 3 + u ^ 3
    h₁ * (u * z) ∈ S → h₃ * (u * z) ∈ S → h₂ * (v * z) ∈ S → h₃ * (v * z) ∉ S := by
  intro h₁ h₂ h₃ hm1 hm2 hm3 hm4
  have h_four := degree4_nat_strict_four_edge hu huv hv
  dsimp only at h_four
  have hlt1 : (v * h₂) * z < (u * h₁) * z :=
    Nat.mul_lt_mul_of_pos_right h_four.2.1 hz
  have hlt2 : (u * h₁) * z < (h₃ * u) * z :=
    Nat.mul_lt_mul_of_pos_right h_four.2.2.1 hz
  have hlt3 : (h₃ * u) * z < (h₃ * v) * z :=
    Nat.mul_lt_mul_of_pos_right h_four.2.2.2.1 hz
  have h_eq : (h₁ * (u * z)) ^ 3 + (h₃ * (u * z)) ^ 3 =
      (h₂ * (v * z)) ^ 3 + (h₃ * (v * z)) ^ 3 := by
    calc (h₁ * (u * z)) ^ 3 + (h₃ * (u * z)) ^ 3
      _ = ((u * h₁) ^ 3 + (h₃ * u) ^ 3) * z ^ 3 := by ring
      _ = ((v * h₂) ^ 3 + (h₃ * v) ^ 3) * z ^ 3 := by rw [← h_four.2.2.2.2]
      _ = (h₂ * (v * z)) ^ 3 + (h₃ * (v * z)) ^ 3 := by ring
  have h_ne1 : h₁ * (u * z) ≠ h₂ * (v * z) := by
    have h_lhs : (v * h₂) * z = h₂ * (v * z) := by ring
    have h_rhs : (u * h₁) * z = h₁ * (u * z) := by ring
    omega
  have h_ne2 : h₁ * (u * z) ≠ h₃ * (v * z) := by
    have : (u * h₁) * z < (h₃ * v) * z := hlt2.trans hlt3
    have h_lhs : (u * h₁) * z = h₁ * (u * z) := by ring
    have h_rhs : (h₃ * v) * z = h₃ * (v * z) := by ring
    omega
  rcases hS (h₁ * (u * z)) hm1 (h₃ * (u * z)) hm2 (h₂ * (v * z)) hm3 (h₃ * (v * z)) hm4 h_eq with
    ⟨heq1, _⟩ | ⟨heq1, _⟩
  · exact h_ne1 heq1
  · exact h_ne2 heq1

/-- Fiber-Level `F₃` 3-to-1 Cardinality Bound:
For `0 < u < v` with `v^3 < 2 * u^3` and `(g₁, g₂, g₃)` the `F₃` multipliers of `(u, v)`,
if `Z` is a set of positive integers such that `u * z ∈ fiber S B g₁ ∩ fiber S B g₂ ∩ fiber S B g₃`
and `v * z ∈ B` for all `z ∈ Z`, then `(fiber S B g₃).card + Z.card ≤ B.card`. -/
lemma f3_fiber_card_add_le {S B Z : Finset ℕ} (hS : IsCubeSidon S)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3)
    (hZ_pos : ∀ z ∈ Z, 0 < z)
    (hZ_Bv : ∀ z ∈ Z, v * z ∈ B) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    (∀ z ∈ Z, u * z ∈ fiber S B g₁ ∧ u * z ∈ fiber S B g₂ ∧ u * z ∈ fiber S B g₃) →
    (fiber S B g₃).card + Z.card ≤ B.card := by
  intro g₁ g₂ g₃ hZ_mem
  have hv_pos : 0 < v := Nat.lt_trans hu huv
  have h_sub_sdiff : Z.image (fun z ↦ v * z) ⊆ B \ fiber S B g₃ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rw [Finset.mem_sdiff, fiber, Finset.mem_filter]
    refine ⟨hZ_Bv z hz, ?_⟩
    intro ⟨_, h_in_S⟩
    obtain ⟨hm1, hm2, hm3⟩ := hZ_mem z hz
    rw [fiber, Finset.mem_filter] at hm1 hm2 hm3
    exact f3_three_to_one_not_mem hS hu huv hv (hZ_pos z hz) hm1.2 hm2.2 hm3.2 h_in_S
  have h_inj : Set.InjOn (fun z ↦ v * z) (Z : Set ℕ) := by
    intro z₁ _ z₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hv_pos heq
  have h_img_card : (Z.image (fun z ↦ v * z)).card = Z.card :=
    Finset.card_image_of_injOn h_inj
  have h_sdiff_le : Z.card ≤ (B \ fiber S B g₃).card := by
    rw [← h_img_card]
    exact Finset.card_le_card h_sub_sdiff
  have h_part : (B \ fiber S B g₃).card + (fiber S B g₃).card = B.card := by
    have := Finset.card_sdiff_add_card_inter B (fiber S B g₃)
    rwa [Finset.inter_eq_right.mpr (fiber_subset S B g₃)] at this
  omega

/-- Strengthened Quantitative `r`-Wise Overlap Bound across `M` subsets `F i ⊆ B` (`1 ≤ r ≤ M`):
Since `C x ≤ M`, every `x ∈ B` with `r ≤ C x` satisfies `C x ≤ (r - 1) + (M + 1 - r)`, yielding
`∑ i ∈ range M, (F i).card ≤ (r - 1) * B.card + (M + 1 - r) * (B.filter (fun x ↦ r ≤ C x)).card`. -/
lemma sum_card_le_mul_pred_add_sub_mul_filter_multiplicity {B : Finset ℕ} {M r : ℕ}
    {F : ℕ → Finset ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (h_sub : ∀ i ∈ Finset.range M, F i ⊆ B) :
    let C (x : ℕ) : ℕ := ((Finset.range M).filter (fun i ↦ x ∈ F i)).card
    ∑ i ∈ Finset.range M, (F i).card ≤
      (r - 1) * B.card + (M + 1 - r) * (B.filter (fun x ↦ r ≤ C x)).card := by
  intro C
  have h_row : ∀ i ∈ Finset.range M, (F i).card = ∑ x ∈ B, if x ∈ F i then 1 else 0 := by
    intro i hi
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (h_sub i hi)]
  have h_col : ∀ x ∈ B, C x = ∑ i ∈ Finset.range M, if x ∈ F i then 1 else 0 := by
    intro x _
    simp only [C, Finset.card_filter]
  have h_sum_eq : ∑ i ∈ Finset.range M, (F i).card = ∑ x ∈ B, C x := by
    rw [Finset.sum_congr rfl h_row, Finset.sum_comm, ← Finset.sum_congr rfl h_col]
  have h_C_le_M : ∀ x ∈ B, C x ≤ M := by
    intro x _
    calc C x
      _ ≤ (Finset.range M).card := Finset.card_filter_le _ _
      _ = M := Finset.card_range M
  have h_pointwise : ∀ x ∈ B, C x ≤ (r - 1) + (M + 1 - r) * (if r ≤ C x then 1 else 0) := by
    intro x hx
    by_cases hrx : r ≤ C x
    · simp only [hrx, ↓reduceIte, mul_one]
      have := h_C_le_M x hx
      omega
    · simp only [hrx, ↓reduceIte, mul_zero, add_zero]
      omega
  calc ∑ i ∈ Finset.range M, (F i).card
    _ = ∑ x ∈ B, C x := h_sum_eq
    _ ≤ ∑ x ∈ B, ((r - 1) + (M + 1 - r) * (if r ≤ C x then 1 else 0)) := Finset.sum_le_sum h_pointwise
    _ = (∑ _x ∈ B, (r - 1)) + (M + 1 - r) * ∑ x ∈ B, (if r ≤ C x then 1 else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (r - 1) * B.card + (M + 1 - r) * (B.filter (fun x ↦ r ≤ C x)).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm B.card, Finset.card_filter]

/-- 3-Predicate Filter Intersection Inequality:
For any finite set `U` and predicates `P₁, P₂, P₃`,
`(U.filter P₁).card + (U.filter P₂).card + (U.filter P₃).card ≤ 2 * U.card + (U.filter (fun z ↦ P₁ z ∧ P₂ z ∧ P₃ z)).card`. -/
lemma three_filter_card_le_two_mul_add_inter {α : Type*} (U : Finset α)
    (P₁ P₂ P₃ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃] :
    (U.filter P₁).card + (U.filter P₂).card + (U.filter P₃).card ≤
      2 * U.card + (U.filter (fun z ↦ P₁ z ∧ P₂ z ∧ P₃ z)).card := by
  have h_pt : ∀ z ∈ U,
      (if P₁ z then 1 else 0) + (if P₂ z then 1 else 0) + (if P₃ z then 1 else 0) ≤
        2 + (if P₁ z ∧ P₂ z ∧ P₃ z then 1 else 0) := by
    intro z _
    by_cases h1 : P₁ z <;> by_cases h2 : P₂ z <;> by_cases h3 : P₃ z <;> simp [h1, h2, h3]
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h_sum
  simp only [Finset.card_filter, Finset.sum_const, smul_eq_mul] at h_sum ⊢
  linarith

/-- Combined `F₃` Four-Fiber Sum Bound:
For `0 < u < v` with `v^3 < 2 * u^3` and `(g₁, g₂, g₃)` the `F₃` multipliers of `(u, v)`,
if `U` is a finite set of positive integers with `v * z ∈ B` for all `z ∈ U`, then
`(U.filter (fun z ↦ u * z ∈ fiber S B g₁)).card + (U.filter (fun z ↦ u * z ∈ fiber S B g₂)).card + (U.filter (fun z ↦ u * z ∈ fiber S B g₃)).card + (fiber S B g₃).card ≤ 2 * U.card + B.card`. -/
lemma f3_four_fiber_sum_card_le {S B U : Finset ℕ} (hS : IsCubeSidon S)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3)
    (hU_pos : ∀ z ∈ U, 0 < z)
    (hU_Bv : ∀ z ∈ U, v * z ∈ B) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    (U.filter (fun z ↦ u * z ∈ fiber S B g₁)).card +
      (U.filter (fun z ↦ u * z ∈ fiber S B g₂)).card +
      (U.filter (fun z ↦ u * z ∈ fiber S B g₃)).card +
      (fiber S B g₃).card ≤ 2 * U.card + B.card := by
  intro g₁ g₂ g₃
  let Z := U.filter (fun z ↦ u * z ∈ fiber S B g₁ ∧ u * z ∈ fiber S B g₂ ∧ u * z ∈ fiber S B g₃)
  have hZ_pos : ∀ z ∈ Z, 0 < z := fun z hz ↦ hU_pos z (Finset.mem_of_mem_filter z hz)
  have hZ_Bv : ∀ z ∈ Z, v * z ∈ B := fun z hz ↦ hU_Bv z (Finset.mem_of_mem_filter z hz)
  have hZ_mem : ∀ z ∈ Z, u * z ∈ fiber S B g₁ ∧ u * z ∈ fiber S B g₂ ∧ u * z ∈ fiber S B g₃ :=
    fun z hz ↦ (Finset.mem_filter.mp hz).2
  have h_f3 : (fiber S B g₃).card + Z.card ≤ B.card :=
    f3_fiber_card_add_le hS hu huv hv hZ_pos hZ_Bv hZ_mem
  have h_three :
      (U.filter (fun z ↦ u * z ∈ fiber S B g₁)).card +
        (U.filter (fun z ↦ u * z ∈ fiber S B g₂)).card +
        (U.filter (fun z ↦ u * z ∈ fiber S B g₃)).card ≤
      2 * U.card + Z.card :=
    three_filter_card_le_two_mul_add_inter U
      (fun z ↦ u * z ∈ fiber S B g₁)
      (fun z ↦ u * z ∈ fiber S B g₂)
      (fun z ↦ u * z ∈ fiber S B g₃)
  omega

/-- Fiber-Level `degree4` 2-to-2 Cardinality Bound:
For `0 < u < v` with `v^3 < 2 * u^3` and `h₁ = 2 * v^3 - u^3`, `h₂ = 2 * u^3 - v^3`, `h₃ = v^3 + u^3`,
if `Z` is a set of positive integers such that `u * z ∈ fiber S B h₁`, `u * z ∈ fiber S B h₃`,
`v * z ∈ fiber S B h₂`, and `v * z ∈ B` for all `z ∈ Z`, then `(fiber S B h₃).card + Z.card ≤ B.card`. -/
lemma degree4_fiber_card_add_le {S B Z : Finset ℕ} (hS : IsCubeSidon S)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3)
    (hZ_pos : ∀ z ∈ Z, 0 < z)
    (hZ_Bv : ∀ z ∈ Z, v * z ∈ B) :
    let h₁ := 2 * v ^ 3 - u ^ 3
    let h₂ := 2 * u ^ 3 - v ^ 3
    let h₃ := v ^ 3 + u ^ 3
    (∀ z ∈ Z, u * z ∈ fiber S B h₁ ∧ u * z ∈ fiber S B h₃ ∧ v * z ∈ fiber S B h₂) →
    (fiber S B h₃).card + Z.card ≤ B.card := by
  intro h₁ h₂ h₃ hZ_mem
  have hv_pos : 0 < v := Nat.lt_trans hu huv
  have h_sub_sdiff : Z.image (fun z ↦ v * z) ⊆ B \ fiber S B h₃ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rw [Finset.mem_sdiff, fiber, Finset.mem_filter]
    refine ⟨hZ_Bv z hz, ?_⟩
    intro ⟨_, h_in_S⟩
    obtain ⟨hm1, hm2, hm3⟩ := hZ_mem z hz
    rw [fiber, Finset.mem_filter] at hm1 hm2 hm3
    exact degree4_two_to_two_not_mem hS hu huv hv (hZ_pos z hz) hm1.2 hm2.2 hm3.2 h_in_S
  have h_inj : Set.InjOn (fun z ↦ v * z) (Z : Set ℕ) := by
    intro z₁ _ z₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hv_pos heq
  have h_img_card : (Z.image (fun z ↦ v * z)).card = Z.card :=
    Finset.card_image_of_injOn h_inj
  have h_sdiff_le : Z.card ≤ (B \ fiber S B h₃).card := by
    rw [← h_img_card]
    exact Finset.card_le_card h_sub_sdiff
  have h_part : (B \ fiber S B h₃).card + (fiber S B h₃).card = B.card := by
    have := Finset.card_sdiff_add_card_inter B (fiber S B h₃)
    rwa [Finset.inter_eq_right.mpr (fiber_subset S B h₃)] at this
  omega

/-- Combined `degree4` Four-Fiber Sum Bound:
For `0 < u < v` with `v^3 < 2 * u^3` and `h₁ = 2 * v^3 - u^3`, `h₂ = 2 * u^3 - v^3`, `h₃ = v^3 + u^3`,
if `U` is a finite set of positive integers with `v * z ∈ B` for all `z ∈ U`, then
`(U.filter (fun z ↦ u * z ∈ fiber S B h₁)).card + (U.filter (fun z ↦ u * z ∈ fiber S B h₃)).card + (U.filter (fun z ↦ v * z ∈ fiber S B h₂)).card + (fiber S B h₃).card ≤ 2 * U.card + B.card`. -/
lemma degree4_four_fiber_sum_card_le {S B U : Finset ℕ} (hS : IsCubeSidon S)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3)
    (hU_pos : ∀ z ∈ U, 0 < z)
    (hU_Bv : ∀ z ∈ U, v * z ∈ B) :
    let h₁ := 2 * v ^ 3 - u ^ 3
    let h₂ := 2 * u ^ 3 - v ^ 3
    let h₃ := v ^ 3 + u ^ 3
    (U.filter (fun z ↦ u * z ∈ fiber S B h₁)).card +
      (U.filter (fun z ↦ u * z ∈ fiber S B h₃)).card +
      (U.filter (fun z ↦ v * z ∈ fiber S B h₂)).card +
      (fiber S B h₃).card ≤ 2 * U.card + B.card := by
  intro h₁ h₂ h₃
  let Z := U.filter (fun z ↦ u * z ∈ fiber S B h₁ ∧ u * z ∈ fiber S B h₃ ∧ v * z ∈ fiber S B h₂)
  have hZ_pos : ∀ z ∈ Z, 0 < z := fun z hz ↦ hU_pos z (Finset.mem_of_mem_filter z hz)
  have hZ_Bv : ∀ z ∈ Z, v * z ∈ B := fun z hz ↦ hU_Bv z (Finset.mem_of_mem_filter z hz)
  have hZ_mem : ∀ z ∈ Z, u * z ∈ fiber S B h₁ ∧ u * z ∈ fiber S B h₃ ∧ v * z ∈ fiber S B h₂ :=
    fun z hz ↦ (Finset.mem_filter.mp hz).2
  have h_d4 : (fiber S B h₃).card + Z.card ≤ B.card :=
    degree4_fiber_card_add_le hS hu huv hv hZ_pos hZ_Bv hZ_mem
  have h_three :
      (U.filter (fun z ↦ u * z ∈ fiber S B h₁)).card +
        (U.filter (fun z ↦ u * z ∈ fiber S B h₃)).card +
        (U.filter (fun z ↦ v * z ∈ fiber S B h₂)).card ≤
      2 * U.card + Z.card :=
    three_filter_card_le_two_mul_add_inter U
      (fun z ↦ u * z ∈ fiber S B h₁)
      (fun z ↦ u * z ∈ fiber S B h₃)
      (fun z ↦ v * z ∈ fiber S B h₂)
  omega

/-- Dual Fiber Sum Bound:
For any cube-Sidon set `S`, multiplier set `Γ`, positive base set `B`, and ceiling `K_Γ`,
if every cube-Sidon subset `C ⊆ Γ` has `C.card ≤ K_Γ`, then
`∑ γ ∈ Γ, (fiber S B γ).card ≤ B.card * K_Γ` (without requiring disjointness of `B.image (γ * ·)`). -/
lemma sum_fiber_le_card_mul_of_bound {S Γ B : Finset ℕ} {K_Γ : ℕ}
    (hS_sidon : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hΓ_bound : ∀ C ⊆ Γ, IsCubeSidon C → C.card ≤ K_Γ) :
    ∑ γ ∈ Γ, (fiber S B γ).card ≤ B.card * K_Γ := by
  rw [sum_fiber_comm]
  calc ∑ b ∈ B, (fiber S Γ b).card
    _ ≤ ∑ _b ∈ B, K_Γ := by
      apply Finset.sum_le_sum
      intro b hb
      exact hΓ_bound (fiber S Γ b) (fiber_subset S Γ b) (fiber_isCubeSidon (hb_pos b hb) hS_sidon)
    _ = B.card * K_Γ := by rw [Finset.sum_const, smul_eq_mul]

/-- Four-Edge Fiber Sum Bound:
If `a < c < d < b` satisfies `a^3 + b^3 = c^3 + d^3` and `B` consists of positive integers,
then for any cube-Sidon set `S`,
`(fiber S B a).card + (fiber S B c).card + (fiber S B d).card + (fiber S B b).card ≤ 3 * B.card`. -/
lemma sum_fiber_four_edge_le {S B : Finset ℕ} {a c d b : ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ x ∈ B, 0 < x)
    (hac : a < c) (hcd : c < d) (hdb : d < b)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (fiber S B a).card + (fiber S B c).card + (fiber S B d).card + (fiber S B b).card ≤
      3 * B.card := by
  let Γ : Finset ℕ := {a, c, d, b}
  have h_bound : ∑ γ ∈ Γ, (fiber S B γ).card ≤ B.card * 3 := by
    apply sum_fiber_le_card_mul_of_bound hS hb_pos
    intro C hC hC_sidon
    exact four_edge_card_le_three hac hcd hdb heq hC hC_sidon
  have hac_ne : a ≠ c := ne_of_lt hac
  have had_ne : a ≠ d := ne_of_lt (hac.trans hcd)
  have hab_ne : a ≠ b := ne_of_lt ((hac.trans hcd).trans hdb)
  have hcd_ne : c ≠ d := ne_of_lt hcd
  have hcb_ne : c ≠ b := ne_of_lt (hcd.trans hdb)
  have hdb_ne : d ≠ b := ne_of_lt hdb
  have h_sum_Γ : ∑ γ ∈ Γ, (fiber S B γ).card =
      (fiber S B a).card + (fiber S B c).card + (fiber S B d).card + (fiber S B b).card := by
    dsimp only [Γ]
    rw [Finset.sum_insert (by simp [hac_ne, had_ne, hab_ne]),
        Finset.sum_insert (by simp [hcd_ne, hcb_ne]),
        Finset.sum_insert (by simp [hdb_ne]),
        Finset.sum_singleton]
    ring
  linarith

/-- Shared-Difference Pairs Fiber Sum Bound:
If `(u i, v i)` (`i < R`) are pairwise disjoint pairs with `(v i)^3 - (u i)^3 = D`,
and `B` consists of positive integers, then for any cube-Sidon set `S`,
`∑ γ ∈ (range R).biUnion (fun i ↦ {u i, v i}), (fiber S B γ).card ≤ B.card * (R + 1)`. -/
lemma sum_fiber_disjoint_pairs_shared_diff_le {S B : Finset ℕ} {R D : ℕ} {u v : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ x ∈ B, 0 < x)
    (h_lt : ∀ i < R, u i < v i)
    (h_diff : ∀ i < R, (v i) ^ 3 - (u i) ^ 3 = D)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({u i, v i} : Finset ℕ) ({u j, v j} : Finset ℕ)) :
    ∑ γ ∈ (Finset.range R).biUnion (fun i ↦ ({u i, v i} : Finset ℕ)), (fiber S B γ).card ≤
      B.card * (R + 1) := by
  apply sum_fiber_le_card_mul_of_bound hS hb_pos
  intro C hC hC_sidon
  exact disjoint_pairs_shared_diff_card_le hC_sidon hC h_lt h_diff h_disj

/-- Shared-Sum Pairs Fiber Sum Bound:
If `(u i, v i)` (`i < R`) are pairwise disjoint pairs with `(u i)^3 + (v i)^3 = Sigma`,
and `B` consists of positive integers, then for any cube-Sidon set `S`,
`∑ γ ∈ (range R).biUnion (fun i ↦ {u i, v i}), (fiber S B γ).card ≤ B.card * (R + 1)`. -/
lemma sum_fiber_disjoint_pairs_shared_sum_le {S B : Finset ℕ} {R Sigma : ℕ} {u v : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ x ∈ B, 0 < x)
    (h_le : ∀ i < R, u i ≤ v i)
    (h_sum : ∀ i < R, (u i) ^ 3 + (v i) ^ 3 = Sigma)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({u i, v i} : Finset ℕ) ({u j, v j} : Finset ℕ)) :
    ∑ γ ∈ (Finset.range R).biUnion (fun i ↦ ({u i, v i} : Finset ℕ)), (fiber S B γ).card ≤
      B.card * (R + 1) := by
  apply sum_fiber_le_card_mul_of_bound hS hb_pos
  intro C hC hC_sidon
  exact disjoint_pairs_shared_sum_card_le hC_sidon hC h_le h_sum h_disj

/-- Shared-`Δ₁` Four-Edges Fiber Sum Bound:
If `(a i, c i, d i, b i)` (`i < R`) are pairwise disjoint 4-edges sharing the same
`Δ₁`-invariant `(c i)^3 - (a i)^3 = (b i)^3 - (d i)^3 = D`, and `B` consists of positive integers,
then for any cube-Sidon set `S`,
`∑ γ ∈ (range R).biUnion (fun i ↦ {a i, c i, d i, b i}), (fiber S B γ).card ≤ B.card * (2 * R + 1)`. -/
lemma sum_fiber_disjoint_four_edges_shared_diff1_le {S B : Finset ℕ} {R D : ℕ} {a c d b : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ x ∈ B, 0 < x)
    (hac : ∀ i < R, a i < c i)
    (hcd : ∀ i < R, c i < d i)
    (hdb : ∀ i < R, d i < b i)
    (hΔ₁ : ∀ i < R, (c i) ^ 3 - (a i) ^ 3 = D)
    (hΔ₂ : ∀ i < R, (b i) ^ 3 - (d i) ^ 3 = D)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({a i, c i, d i, b i} : Finset ℕ) ({a j, c j, d j, b j} : Finset ℕ)) :
    ∑ γ ∈ (Finset.range R).biUnion (fun i ↦ ({a i, c i, d i, b i} : Finset ℕ)), (fiber S B γ).card ≤
      B.card * (2 * R + 1) := by
  apply sum_fiber_le_card_mul_of_bound hS hb_pos
  intro C hC hC_sidon
  exact disjoint_four_edges_shared_diff1_card_le hC_sidon hC hac hcd hdb hΔ₁ hΔ₂ h_disj

/-- Master 3-Invariant Four-Edges Fiber Sum Bound:
For `R` pairwise disjoint 4-edges `E i = {a i, c i, d i, b i}` (`i < R`) with invariants `s₀ i`, `Δ₁ i`, `Δ₂ i`,
and any positive base set `B`, any cube-Sidon set `S` satisfies
`∑ γ ∈ (range R).biUnion E, (fiber S B γ).card ≤ B.card * (R + ((range R).image s₀).card + ((range R).image Δ₁).card + ((range R).image Δ₂).card)`. -/
lemma sum_fiber_disjoint_four_edges_three_invariants_le {S B : Finset ℕ} {R : ℕ}
    {a c d b s₀ Δ₁ Δ₂ : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ x ∈ B, 0 < x)
    (hlt₁ : ∀ i < R, a i < c i)
    (hlt₂ : ∀ i < R, c i < d i)
    (hlt₃ : ∀ i < R, d i < b i)
    (hs₀₁ : ∀ i < R, (a i) ^ 3 + (b i) ^ 3 = s₀ i)
    (hs₀₂ : ∀ i < R, (c i) ^ 3 + (d i) ^ 3 = s₀ i)
    (hΔ₁₁ : ∀ i < R, (c i) ^ 3 - (a i) ^ 3 = Δ₁ i)
    (hΔ₁₂ : ∀ i < R, (b i) ^ 3 - (d i) ^ 3 = Δ₁ i)
    (hΔ₂₁ : ∀ i < R, (d i) ^ 3 - (a i) ^ 3 = Δ₂ i)
    (hΔ₂₂ : ∀ i < R, (b i) ^ 3 - (c i) ^ 3 = Δ₂ i)
    (h_disj : ∀ i < R, ∀ j < R, i ≠ j →
      Disjoint ({a i, c i, d i, b i} : Finset ℕ) ({a j, c j, d j, b j} : Finset ℕ)) :
    ∑ γ ∈ (Finset.range R).biUnion (fun i ↦ ({a i, c i, d i, b i} : Finset ℕ)), (fiber S B γ).card ≤
      B.card * (R + ((Finset.range R).image s₀).card +
        ((Finset.range R).image Δ₁).card + ((Finset.range R).image Δ₂).card) := by
  apply sum_fiber_le_card_mul_of_bound hS hb_pos
  intro C hC hC_sidon
  exact disjoint_four_edges_three_invariants_card_le hC_sidon hC
    hlt₁ hlt₂ hlt₃ hs₀₁ hs₀₂ hΔ₁₁ hΔ₁₂ hΔ₂₁ hΔ₂₂ h_disj

/-- Functoriality of Fiber Pullback:
If `u * z ∈ B` for all `z ∈ U`, then pulling back `fiber S B γ` along `u` on `U` is
identical to pulling back `S` along `γ * u` on `U`:
`fiber (fiber S B γ) U u = fiber S U (γ * u)` and
`U.filter (fun z ↦ u * z ∈ fiber S B γ) = fiber S U (γ * u)`. -/
lemma fiber_fiber_eq {S B U : Finset ℕ} {γ u : ℕ} (hU : ∀ z ∈ U, u * z ∈ B) :
    fiber (fiber S B γ) U u = fiber S U (γ * u) := by
  ext z
  simp only [fiber, Finset.mem_filter, mul_assoc]
  constructor
  · rintro ⟨hzU, _, hS⟩
    exact ⟨hzU, hS⟩
  · rintro ⟨hzU, hS⟩
    exact ⟨hzU, hU z hzU, hS⟩

lemma filter_mul_mem_fiber_eq {S B U : Finset ℕ} {γ u : ℕ} (hU : ∀ z ∈ U, u * z ∈ B) :
    U.filter (fun z ↦ u * z ∈ fiber S B γ) = fiber S U (γ * u) :=
  fiber_fiber_eq hU

/-- Two-Scale `F₃` Fiber Sum Inequality:
If `0 < u < v` with `v^3 < 2 * u^3`, `(g₁, g₂, g₃)` are the `F₃` multipliers of `(u, v)`,
and `U` is a finite set of positive integers with `u * z ∈ B` and `v * z ∈ B` for all `z ∈ U`, then
`(fiber S U (g₁ * u)).card + (fiber S U (g₂ * u)).card + (fiber S U (g₃ * u)).card + (fiber S B g₃).card ≤ 2 * U.card + B.card`. -/
lemma f3_two_scale_fiber_sum_le {S B U : Finset ℕ} (hS : IsCubeSidon S)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3)
    (hU_pos : ∀ z ∈ U, 0 < z)
    (hU_Bu : ∀ z ∈ U, u * z ∈ B)
    (hU_Bv : ∀ z ∈ U, v * z ∈ B) :
    let g₁ := u ^ 9 + 6 * u ^ 6 * v ^ 3 + 3 * u ^ 3 * v ^ 6 - v ^ 9
    let g₂ := v ^ 9 + 6 * v ^ 6 * u ^ 3 + 3 * v ^ 3 * u ^ 6 - u ^ 9
    let g₃ := 3 * u ^ 2 * v * (u ^ 6 + u ^ 3 * v ^ 3 + v ^ 6)
    (fiber S U (g₁ * u)).card + (fiber S U (g₂ * u)).card +
      (fiber S U (g₃ * u)).card + (fiber S B g₃).card ≤ 2 * U.card + B.card := by
  intro g₁ g₂ g₃
  have h := f3_four_fiber_sum_card_le hS hu huv hv hU_pos hU_Bv
  dsimp only at h
  rwa [filter_mul_mem_fiber_eq hU_Bu, filter_mul_mem_fiber_eq hU_Bu,
       filter_mul_mem_fiber_eq hU_Bu] at h

/-- Two-Scale `degree4` Fiber Sum Inequality:
If `0 < u < v` with `v^3 < 2 * u^3`, `h₁ = 2 * v^3 - u^3`, `h₂ = 2 * u^3 - v^3`, `h₃ = v^3 + u^3`,
and `U` is a finite set of positive integers with `u * z ∈ B` and `v * z ∈ B` for all `z ∈ U`, then
`(fiber S U (h₁ * u)).card + (fiber S U (h₃ * u)).card + (fiber S U (h₂ * v)).card + (fiber S B h₃).card ≤ 2 * U.card + B.card`. -/
lemma degree4_two_scale_fiber_sum_le {S B U : Finset ℕ} (hS : IsCubeSidon S)
    {u v : ℕ} (hu : 0 < u) (huv : u < v) (hv : v ^ 3 < 2 * u ^ 3)
    (hU_pos : ∀ z ∈ U, 0 < z)
    (hU_Bu : ∀ z ∈ U, u * z ∈ B)
    (hU_Bv : ∀ z ∈ U, v * z ∈ B) :
    let h₁ := 2 * v ^ 3 - u ^ 3
    let h₂ := 2 * u ^ 3 - v ^ 3
    let h₃ := v ^ 3 + u ^ 3
    (fiber S U (h₁ * u)).card + (fiber S U (h₃ * u)).card +
      (fiber S U (h₂ * v)).card + (fiber S B h₃).card ≤ 2 * U.card + B.card := by
  intro h₁ h₂ h₃
  have h := degree4_four_fiber_sum_card_le hS hu huv hv hU_pos hU_Bv
  dsimp only at h
  rwa [filter_mul_mem_fiber_eq hU_Bu, filter_mul_mem_fiber_eq hU_Bu,
       filter_mul_mem_fiber_eq hU_Bv] at h

/-- Discrete Cauchy-Schwarz Inequality in `ℕ`:
For any finite set `s` and function `f : α → ℕ`,
`(∑ x ∈ s, f x) * (∑ x ∈ s, f x) ≤ s.card * ∑ x ∈ s, f x * f x`. -/
lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) * (∑ x ∈ s, f x) ≤ s.card * ∑ x ∈ s, f x * f x := by
  have h_pt : ∀ x ∈ s, ∀ y ∈ s, 2 * (f x * f y) ≤ f x * f x + f y * f y := by
    intro x _ y _
    zify
    have : 0 ≤ (f x : ℤ) * (f x : ℤ) + (f y : ℤ) * (f y : ℤ) - 2 * ((f x : ℤ) * (f y : ℤ)) := by
      calc (f x : ℤ) * (f x : ℤ) + (f y : ℤ) * (f y : ℤ) - 2 * ((f x : ℤ) * (f y : ℤ))
        _ = ((f x : ℤ) - (f y : ℤ)) ^ 2 := by ring
        _ ≥ 0 := sq_nonneg _
    linarith
  have h_inner : ∀ x ∈ s,
      2 * (f x * ∑ y ∈ s, f y) ≤ s.card * (f x * f x) + ∑ y ∈ s, f y * f y := by
    intro x hx
    calc 2 * (f x * ∑ y ∈ s, f y)
      _ = ∑ y ∈ s, 2 * (f x * f y) := by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ y ∈ s, (f x * f x + f y * f y) := Finset.sum_le_sum (h_pt x hx)
      _ = s.card * (f x * f x) + ∑ y ∈ s, f y * f y := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have h_outer :
      2 * ((∑ x ∈ s, f x) * (∑ y ∈ s, f y)) ≤ 2 * (s.card * ∑ x ∈ s, f x * f x) := by
    calc 2 * ((∑ x ∈ s, f x) * (∑ y ∈ s, f y))
      _ = ∑ x ∈ s, 2 * (f x * ∑ y ∈ s, f y) := by rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ ∑ x ∈ s, (s.card * (f x * f x) + ∑ y ∈ s, f y * f y) := Finset.sum_le_sum h_inner
      _ = s.card * (∑ x ∈ s, f x * f x) + s.card * (∑ y ∈ s, f y * f y) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      _ = 2 * (s.card * ∑ x ∈ s, f x * f x) := by ring
  omega

/-- Cauchy-Schwarz Lower Bound on Disjoint-Fiber `scaledCubeDiffs`:
Across any collection `Γ` of positive multipliers with pairwise disjoint fibers `B.image (γ * ·)`,
`(∑ γ ∈ Γ, (fiber S B γ).card)^2 ≤ Γ.card * (2 * (Γ.biUnion (scaledCubeDiffs S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card)`. -/
lemma sq_sum_fiber_le_card_mul_scaledCubeDiffs {S B Γ : Finset ℕ}
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ) (hS : IsCubeSidon S)
    (h_disj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    (∑ γ ∈ Γ, (fiber S B γ).card) * (∑ γ ∈ Γ, (fiber S B γ).card) ≤
      Γ.card * (2 * (Γ.biUnion (scaledCubeDiffs S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card) := by
  rw [sum_fiber_sq_eq_two_mul_card_biUnion_scaledCubeDiffs hγ_pos hS h_disj]
  exact sq_sum_le_card_mul_sum_sq Γ (fun γ ↦ (fiber S B γ).card)

/-- Cauchy-Schwarz Lower Bound on Disjoint-Fiber `scaledCubeSums`:
Across any collection `Γ` of positive multipliers with pairwise disjoint fibers `B.image (γ * ·)`,
`(∑ γ ∈ Γ, (fiber S B γ).card)^2 ≤ Γ.card * (2 * (Γ.biUnion (scaledCubeSums S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card)`. -/
lemma sq_sum_fiber_le_card_mul_scaledCubeSums {S B Γ : Finset ℕ}
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ) (hS : IsCubeSidon S)
    (h_disj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    (∑ γ ∈ Γ, (fiber S B γ).card) * (∑ γ ∈ Γ, (fiber S B γ).card) ≤
      Γ.card * (2 * (Γ.biUnion (scaledCubeSums S B)).card + ∑ γ ∈ Γ, (fiber S B γ).card) := by
  rw [sum_fiber_sq_eq_two_mul_card_biUnion_scaledCubeSums hγ_pos hS h_disj]
  exact sq_sum_le_card_mul_sum_sq Γ (fun γ ↦ (fiber S B γ).card)

/-- Exact Fiber Decomposition of `S.card` across Disjoint Scaled Fibers:
If `S ⊆ Γ.biUnion (fun γ ↦ B.image (γ * ·))`, `0 < γ` for all `γ ∈ Γ`, and the scaled copies
`B.image (γ * ·)` are pairwise disjoint on `Γ`, then `S.card = ∑ γ ∈ Γ, (fiber S B γ).card`. -/
lemma card_eq_sum_fiber_of_disjoint {S B Γ : Finset ℕ}
    (hS_sub : S ⊆ Γ.biUnion (fun γ ↦ B.image (fun b ↦ γ * b)))
    (hγ_pos : ∀ γ ∈ Γ, 0 < γ)
    (h_disj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
      Disjoint (B.image (fun b ↦ γ₁ * b)) (B.image (fun b ↦ γ₂ * b))) :
    S.card = ∑ γ ∈ Γ, (fiber S B γ).card := by
  have hS_eq : S = Γ.biUnion (fun γ ↦ S ∩ B.image (fun b ↦ γ * b)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp (hS_sub hx) with ⟨γ, hγ, hxB⟩
      exact ⟨γ, hγ, hx, hxB⟩
    · rintro ⟨γ, _, hx, _⟩
      exact hx
  have h_pw : (Γ : Set ℕ).PairwiseDisjoint (fun γ ↦ S ∩ B.image (fun b ↦ γ * b)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    rw [Finset.mem_coe] at hγ₁ hγ₂
    exact (h_disj γ₁ hγ₁ γ₂ hγ₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card
    _ = (Γ.biUnion (fun γ ↦ S ∩ B.image (fun b ↦ γ * b))).card := by rw [← hS_eq]
    _ = ∑ γ ∈ Γ, (S ∩ B.image (fun b ↦ γ * b)).card := Finset.card_biUnion h_pw
    _ = ∑ γ ∈ Γ, (fiber S B γ).card := by
      apply Finset.sum_congr rfl
      intro γ hγ
      exact card_inter_image_eq_card_fiber (hγ_pos γ hγ)

/-- Restriction of a Fiber to a Subset `U ⊆ A`:
If `U ⊆ A`, then `fiber S A b ∩ U = fiber S U b`. -/
lemma fiber_inter_eq {S A U : Finset ℕ} {b : ℕ} (hUA : U ⊆ A) :
    fiber S A b ∩ U = fiber S U b := by
  ext x
  simp only [fiber, Finset.mem_inter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨_, hxS⟩, hxU⟩
    exact ⟨hxU, hxS⟩
  · rintro ⟨hxU, hxS⟩
    exact ⟨⟨hUA hxU, hxS⟩, hxU⟩

/-- Column-Wise Sum-of-Squares Clique Partner-Pairs Fiber Bound:
Given a clique `U : Finset ℕ`, a target multiplier set `V₀ : Finset ℕ`, a positive base set `B`,
and a cube-Sidon set `S`, if every strictly ordered pair `p = (x, y)` in `U` (`x < y`) has a
partner pair `{u p, w p} ⊆ V₀` with `u p ≠ x`, `(u p)^3 + y^3 = x^3 + (w p)^3`, and the partner
pairs `{u p, w p}` are pairwise disjoint across `p`, then
`2 * (∑ γ ∈ V₀, (fiber S B γ).card) + ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card ≤ 2 * B.card * V₀.card + ∑ γ ∈ U, (fiber S B γ).card`. -/
lemma sum_fiber_clique_partner_pairs_sum_sq_le {U V₀ B S : Finset ℕ} {u w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hu_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p ∈ V₀)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (hux : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p ≠ p.1)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      (u p) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3)
    (h_disj : ∀ p₁ ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ p₂ ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), p₁ ≠ p₂ →
        Disjoint ({u p₁, w p₁} : Finset ℕ) ({u p₂, w p₂} : Finset ℕ)) :
    2 * (∑ γ ∈ V₀, (fiber S B γ).card) + ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card ≤
      2 * B.card * V₀.card + ∑ γ ∈ U, (fiber S B γ).card := by
  have h_pt : ∀ b ∈ B,
      2 * (fiber S V₀ b).card + (fiber S U b).card * (fiber S U b).card ≤
        2 * V₀.card + (fiber S U b).card := by
    intro b hb
    have h_col := clique_partner_pairs_card_le
      (@fiber_isCubeSidon S (U ∪ V₀) b (hb_pos b hb) hS_sidon) hu_mem hw_mem hux heq h_disj
    rw [fiber_inter_eq (Finset.subset_union_right : V₀ ⊆ U ∪ V₀),
        fiber_inter_eq (Finset.subset_union_left : U ⊆ U ∪ V₀)] at h_col
    exact h_col
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, ← mul_assoc, mul_comm B.card 2,
      ← sum_fiber_comm S V₀ B, ← sum_fiber_comm S U B] at h_sum
  exact h_sum

/-- Cauchy-Schwarz Quadratic Fiber Trade-Off between a Clique `U` and Partner Pairs `V₀`:
Under the hypotheses of `sum_fiber_clique_partner_pairs_sum_sq_le`,
`2 * B.card * (∑ γ ∈ V₀, (fiber S B γ).card) + (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤ 2 * B.card * B.card * V₀.card + B.card * (∑ γ ∈ U, (fiber S B γ).card)`. -/
lemma sum_fiber_clique_partner_pairs_quadratic_le {U V₀ B S : Finset ℕ} {u w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hu_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p ∈ V₀)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (hux : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p ≠ p.1)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      (u p) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3)
    (h_disj : ∀ p₁ ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ p₂ ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), p₁ ≠ p₂ →
        Disjoint ({u p₁, w p₁} : Finset ℕ) ({u p₂, w p₂} : Finset ℕ)) :
    2 * B.card * (∑ γ ∈ V₀, (fiber S B γ).card) +
      (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤
      2 * B.card * B.card * V₀.card + B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  have h_sum_sq := sum_fiber_clique_partner_pairs_sum_sq_le
    hS_sidon hb_pos hu_mem hw_mem hux heq h_disj
  have h_mul := Nat.mul_le_mul_left B.card h_sum_sq
  have h_cs := sq_sum_le_card_mul_sum_sq B (fun b ↦ (fiber S U b).card)
  rw [← sum_fiber_comm S U B] at h_cs
  nlinarith

/-- Scaled `degree4` Partner-Pair Construction:
For any `0 < m₁ < m₂` with `m₂^3 < 2 * m₁^3` and any positive multiplier `0 < q`,
`u = q * (m₂ * (2 * m₁^3 - m₂^3))`, `w = q * (m₁ * (2 * m₂^3 - m₁^3))`,
`x = q * ((m₂^3 + m₁^3) * m₁)`, and `y = q * ((m₂^3 + m₁^3) * m₂)` satisfy
`0 < u ∧ u < w ∧ w < x ∧ x < y ∧ u^3 + y^3 = x^3 + w^3`. -/
lemma degree4_scaled_partner_pair {m₁ m₂ q : ℕ}
    (hm₁ : 0 < m₁) (hlt : m₁ < m₂) (hm₂ : m₂ ^ 3 < 2 * m₁ ^ 3) (hq : 0 < q) :
    let u := q * (m₂ * (2 * m₁ ^ 3 - m₂ ^ 3))
    let w := q * (m₁ * (2 * m₂ ^ 3 - m₁ ^ 3))
    let x := q * ((m₂ ^ 3 + m₁ ^ 3) * m₁)
    let y := q * ((m₂ ^ 3 + m₁ ^ 3) * m₂)
    0 < u ∧ u < w ∧ w < x ∧ x < y ∧ u ^ 3 + y ^ 3 = x ^ 3 + w ^ 3 := by
  intro u w x y
  have h_four := degree4_nat_strict_four_edge hm₁ hlt hm₂
  dsimp only at h_four
  refine ⟨Nat.mul_pos hq h_four.1,
    Nat.mul_lt_mul_of_pos_left h_four.2.1 hq,
    Nat.mul_lt_mul_of_pos_left h_four.2.2.1 hq,
    Nat.mul_lt_mul_of_pos_left h_four.2.2.2.1 hq, ?_⟩
  calc u ^ 3 + y ^ 3
    _ = q ^ 3 * ((m₂ * (2 * m₁ ^ 3 - m₂ ^ 3)) ^ 3 + ((m₂ ^ 3 + m₁ ^ 3) * m₂) ^ 3) := by ring
    _ = q ^ 3 * ((m₁ * (2 * m₂ ^ 3 - m₁ ^ 3)) ^ 3 + ((m₂ ^ 3 + m₁ ^ 3) * m₁) ^ 3) := by
      rw [h_four.2.2.2.2]
    _ = x ^ 3 + w ^ 3 := by ring

/-- LCM-Normalized `degree4` Partner-Pair Construction for Clique Vertices `L * m₁ < L * m₂`:
If `0 < m₁ < m₂`, `m₂^3 < 2 * m₁^3`, `0 < L`, and `m₂^3 + m₁^3 ∣ L`, then with
`q = L / (m₂^3 + m₁^3)`, `u = q * (m₂ * (2 * m₁^3 - m₂^3))`, and `w = q * (m₁ * (2 * m₂^3 - m₁^3))`,
we have `0 < u ∧ u < w ∧ w < L * m₁ ∧ L * m₁ < L * m₂ ∧ u^3 + (L * m₂)^3 = (L * m₁)^3 + w^3`. -/
lemma degree4_lcm_partner_pair {m₁ m₂ L : ℕ}
    (hm₁ : 0 < m₁) (hlt : m₁ < m₂) (hm₂ : m₂ ^ 3 < 2 * m₁ ^ 3)
    (hL_pos : 0 < L) (hdvd : m₂ ^ 3 + m₁ ^ 3 ∣ L) :
    let q := L / (m₂ ^ 3 + m₁ ^ 3)
    let u := q * (m₂ * (2 * m₁ ^ 3 - m₂ ^ 3))
    let w := q * (m₁ * (2 * m₂ ^ 3 - m₁ ^ 3))
    0 < u ∧ u < w ∧ w < L * m₁ ∧ L * m₁ < L * m₂ ∧
      u ^ 3 + (L * m₂) ^ 3 = (L * m₁) ^ 3 + w ^ 3 := by
  intro q u w
  have h_sum_pos : 0 < m₂ ^ 3 + m₁ ^ 3 := by positivity
  have hq_mul : q * (m₂ ^ 3 + m₁ ^ 3) = L := Nat.div_mul_cancel hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq, zero_mul] at hq_mul
    omega
  have h_sc := degree4_scaled_partner_pair hm₁ hlt hm₂ hq_pos
  dsimp only at h_sc
  have hx_eq : q * ((m₂ ^ 3 + m₁ ^ 3) * m₁) = L * m₁ := by
    rw [← mul_assoc, hq_mul]
  have hy_eq : q * ((m₂ ^ 3 + m₁ ^ 3) * m₂) = L * m₂ := by
    rw [← mul_assoc, hq_mul]
  rw [hx_eq, hy_eq] at h_sc
  exact h_sc

/-- Base-Vertex Conditional Clique Link Sum-of-Squares Bound on `B₀ = fiber S B u₀`:
Given a base multiplier `u₀ ∉ U`, a clique `U`, a target multiplier set `V₀`, a positive base set `B`,
and a cube-Sidon set `S`, if for every pair `p = (x, y)` in `U` (`x < y`) there is `w p ∈ V₀` with
`u₀^3 + y^3 = x^3 + (w p)^3`, then on `B₀ = fiber S B u₀` (with no disjointness hypothesis on `w p`),
`2 * (∑ γ ∈ V₀, (fiber S B₀ γ).card) + ∑ b ∈ B₀, (fiber S U b).card * (fiber S U b).card ≤ 2 * B₀.card * V₀.card + ∑ γ ∈ U, (fiber S B₀ γ).card`. -/
lemma sum_fiber_clique_link_sum_sq_le {U V₀ B S : Finset ℕ} {u₀ : ℕ} {w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hu₀U : u₀ ∉ U)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      u₀ ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3) :
    let B₀ := fiber S B u₀
    2 * (∑ γ ∈ V₀, (fiber S B₀ γ).card) + ∑ b ∈ B₀, (fiber S U b).card * (fiber S U b).card ≤
      2 * B₀.card * V₀.card + ∑ γ ∈ U, (fiber S B₀ γ).card := by
  intro B₀
  let A_all := insert u₀ (U ∪ V₀)
  have hU_sub : U ⊆ A_all := Finset.subset_union_left.trans (Finset.subset_insert u₀ _)
  have hV_sub : V₀ ⊆ A_all := Finset.subset_union_right.trans (Finset.subset_insert u₀ _)
  have h_pt : ∀ b ∈ B₀,
      2 * (fiber S V₀ b).card + (fiber S U b).card * (fiber S U b).card ≤
        2 * V₀.card + (fiber S U b).card := by
    intro b hb
    have hbB : b ∈ B := fiber_subset S B u₀ hb
    have hu₀_mem : u₀ ∈ fiber S A_all b := by
      rw [fiber, Finset.mem_filter]
      have hb_f : b ∈ fiber S B u₀ := hb
      rw [fiber, Finset.mem_filter] at hb_f
      refine ⟨Finset.mem_insert_self u₀ _, ?_⟩
      rw [mul_comm]
      exact hb_f.2
    have h_col := clique_link_quadratic_card_le
      (@fiber_isCubeSidon S A_all b (hb_pos b hbB) hS_sidon) hu₀_mem hu₀U hw_mem heq
    rw [fiber_inter_eq hV_sub, fiber_inter_eq hU_sub] at h_col
    exact h_col
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, ← mul_assoc, mul_comm B₀.card 2,
      ← sum_fiber_comm S V₀ B₀, ← sum_fiber_comm S U B₀] at h_sum
  exact h_sum

/-- Cauchy-Schwarz Quadratic Clique Link Bound on `B₀ = fiber S B u₀` (No Disjointness Hypothesis on `w`):
Under the hypotheses of `sum_fiber_clique_link_sum_sq_le`, with `B₀ = fiber S B u₀`,
`2 * B₀.card * (∑ γ ∈ V₀, (fiber S B₀ γ).card) + (∑ γ ∈ U, (fiber S B₀ γ).card)^2 ≤ 2 * B₀.card^2 * V₀.card + B₀.card * (∑ γ ∈ U, (fiber S B₀ γ).card)`. -/
lemma sum_fiber_clique_link_quadratic_le {U V₀ B S : Finset ℕ} {u₀ : ℕ} {w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hu₀U : u₀ ∉ U)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      u₀ ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3) :
    let B₀ := fiber S B u₀
    2 * B₀.card * (∑ γ ∈ V₀, (fiber S B₀ γ).card) +
      (∑ γ ∈ U, (fiber S B₀ γ).card) * (∑ γ ∈ U, (fiber S B₀ γ).card) ≤
      2 * B₀.card * B₀.card * V₀.card + B₀.card * (∑ γ ∈ U, (fiber S B₀ γ).card) := by
  intro B₀
  have h_sum_sq := sum_fiber_clique_link_sum_sq_le hS_sidon hb_pos hu₀U hw_mem heq
  dsimp only at h_sum_sq
  have h_mul := Nat.mul_le_mul_left B₀.card h_sum_sq
  have h_cs := sq_sum_le_card_mul_sum_sq B₀ (fun b ↦ (fiber S U b).card)
  rw [← sum_fiber_comm S U B₀] at h_cs
  nlinarith

/-- Iterated Fiber on the Same Base Set `B` is Intersection of Fibers:
`fiber S (fiber S B u₀) γ = fiber S B u₀ ∩ fiber S B γ`. -/
lemma fiber_fiber_inter_eq (S B : Finset ℕ) (u₀ γ : ℕ) :
    fiber S (fiber S B u₀) γ = fiber S B u₀ ∩ fiber S B γ := by
  ext b
  simp only [fiber, Finset.mem_inter, Finset.mem_filter]
  tauto

/-- Inclusion-Exclusion Lower Bound on Iterated Fiber Cardinality:
`(fiber S B u₀).card + (fiber S B γ).card ≤ B.card + (fiber S (fiber S B u₀) γ).card`. -/
lemma card_fiber_add_card_fiber_le (S B : Finset ℕ) (u₀ γ : ℕ) :
    (fiber S B u₀).card + (fiber S B γ).card ≤ B.card + (fiber S (fiber S B u₀) γ).card := by
  rw [fiber_fiber_inter_eq]
  have h_union : fiber S B u₀ ∪ fiber S B γ ⊆ B :=
    Finset.union_subset (fiber_subset S B u₀) (fiber_subset S B γ)
  have h_le : (fiber S B u₀ ∪ fiber S B γ).card ≤ B.card := Finset.card_le_card h_union
  have h_ie := Finset.card_union_add_card_inter (fiber S B u₀) (fiber S B γ)
  omega

/-- Summed Inclusion-Exclusion Lower Bound across a Multiplier Set `Γ`:
`Γ.card * (fiber S B u₀).card + ∑ γ ∈ Γ, (fiber S B γ).card ≤ Γ.card * B.card + ∑ γ ∈ Γ, (fiber S (fiber S B u₀) γ).card`. -/
lemma sum_fiber_add_mul_card_le (S B Γ : Finset ℕ) (u₀ : ℕ) :
    Γ.card * (fiber S B u₀).card + ∑ γ ∈ Γ, (fiber S B γ).card ≤
      Γ.card * B.card + ∑ γ ∈ Γ, (fiber S (fiber S B u₀) γ).card := by
  have h_sum := Finset.sum_le_sum (fun γ (_ : γ ∈ Γ) ↦ card_fiber_add_card_fiber_le S B u₀ γ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h_sum
  exact h_sum

/-- Cancelled Unconditional Clique-Link Quadratic Fiber Inequality:
Combining `sum_fiber_clique_link_quadratic_le` with `sum_fiber_add_mul_card_le` on `V₀` cancels
`2 * B₀.card^2 * V₀.card` from both sides, yielding for `B₀ = fiber S B u₀`:
`2 * B₀.card * (∑ γ ∈ V₀, (fiber S B γ).card) + (∑ γ ∈ U, (fiber S B₀ γ).card)^2 ≤ 2 * B₀.card * B.card * V₀.card + B₀.card * (∑ γ ∈ U, (fiber S B₀ γ).card)`. -/
lemma sum_fiber_clique_link_unconditional_quadratic_le {U V₀ B S : Finset ℕ}
    {u₀ : ℕ} {w : ℕ × ℕ → ℕ}
    (hS_sidon : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hu₀U : u₀ ∉ U)
    (hw_mem : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), w p ∈ V₀)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      u₀ ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3) :
    let B₀ := fiber S B u₀
    2 * B₀.card * (∑ γ ∈ V₀, (fiber S B γ).card) +
      (∑ γ ∈ U, (fiber S B₀ γ).card) * (∑ γ ∈ U, (fiber S B₀ γ).card) ≤
      2 * B₀.card * B.card * V₀.card + B₀.card * (∑ γ ∈ U, (fiber S B₀ γ).card) := by
  intro B₀
  have h_quad := sum_fiber_clique_link_quadratic_le hS_sidon hb_pos hu₀U hw_mem heq
  dsimp only at h_quad
  have h_ie := sum_fiber_add_mul_card_le S B V₀ u₀
  have h_ie_mul := Nat.mul_le_mul_left (2 * B₀.card) h_ie
  nlinarith

/-- Pairwise Disjointness of Pair-Fiber Intersections under Shared Cube-Difference:
If `(u₁, v₁) ≠ (u₂, v₂)` (`u₁ < v₁`, `u₂ < v₂`) satisfy `v₁^3 - u₁^3 = v₂^3 - u₂^3`,
and `B` consists of positive integers, then for any cube-Sidon set `S`,
`fiber S B u₁ ∩ fiber S B v₁` and `fiber S B u₂ ∩ fiber S B v₂` are disjoint subsets of `B`. -/
lemma disjoint_inter_fiber_of_shared_diff {S B : Finset ℕ} {u₁ v₁ u₂ v₂ : ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hlt₁ : u₁ < v₁) (hlt₂ : u₂ < v₂)
    (h_diff : v₁ ^ 3 - u₁ ^ 3 = v₂ ^ 3 - u₂ ^ 3)
    (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    Disjoint (fiber S B u₁ ∩ fiber S B v₁) (fiber S B u₂ ∩ fiber S B v₂) := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  simp only [fiber, Finset.mem_inter, Finset.mem_filter] at hb₁ hb₂
  have hb : 0 < b := hb_pos b hb₁.1.1
  have h_mul_lt₁ : u₁ * b < v₁ * b := Nat.mul_lt_mul_of_pos_right hlt₁ hb
  have h_mul_lt₂ : u₂ * b < v₂ * b := Nat.mul_lt_mul_of_pos_right hlt₂ hb
  have h_mul_diff : (v₁ * b) ^ 3 - (u₁ * b) ^ 3 = (v₂ * b) ^ 3 - (u₂ * b) ^ 3 := by
    calc (v₁ * b) ^ 3 - (u₁ * b) ^ 3
      _ = v₁ ^ 3 * b ^ 3 - u₁ ^ 3 * b ^ 3 := by rw [mul_pow, mul_pow]
      _ = (v₁ ^ 3 - u₁ ^ 3) * b ^ 3 := (Nat.sub_mul (v₁ ^ 3) (u₁ ^ 3) (b ^ 3)).symm
      _ = (v₂ ^ 3 - u₂ ^ 3) * b ^ 3 := by rw [h_diff]
      _ = v₂ ^ 3 * b ^ 3 - u₂ ^ 3 * b ^ 3 := Nat.sub_mul (v₂ ^ 3) (u₂ ^ 3) (b ^ 3)
      _ = (v₂ * b) ^ 3 - (u₂ * b) ^ 3 := by rw [mul_pow, mul_pow]
  have h_eq := cube_diff_injOn_of_isCubeSidon hS
    hb₁.1.2 hb₁.2.2 hb₂.1.2 hb₂.2.2 h_mul_lt₁ h_mul_lt₂ h_mul_diff
  exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_right hb h_eq.1)
    (Nat.eq_of_mul_eq_mul_right hb h_eq.2))

/-- Pairwise Disjointness of Pair-Fiber Intersections under Shared Cube-Sum:
If `(u₁, v₁) ≠ (u₂, v₂)` (`u₁ ≤ v₁`, `u₂ ≤ v₂`) satisfy `u₁^3 + v₁^3 = u₂^3 + v₂^3`,
and `B` consists of positive integers, then for any cube-Sidon set `S`,
`fiber S B u₁ ∩ fiber S B v₁` and `fiber S B u₂ ∩ fiber S B v₂` are disjoint subsets of `B`. -/
lemma disjoint_inter_fiber_of_shared_sum {S B : Finset ℕ} {u₁ v₁ u₂ v₂ : ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hle₁ : u₁ ≤ v₁) (hle₂ : u₂ ≤ v₂)
    (h_sum : u₁ ^ 3 + v₁ ^ 3 = u₂ ^ 3 + v₂ ^ 3)
    (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    Disjoint (fiber S B u₁ ∩ fiber S B v₁) (fiber S B u₂ ∩ fiber S B v₂) := by
  rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  simp only [fiber, Finset.mem_inter, Finset.mem_filter] at hb₁ hb₂
  have hb : 0 < b := hb_pos b hb₁.1.1
  have h_mul_le₁ : u₁ * b ≤ v₁ * b := Nat.mul_le_mul_right b hle₁
  have h_mul_le₂ : u₂ * b ≤ v₂ * b := Nat.mul_le_mul_right b hle₂
  have h_mul_sum : (u₁ * b) ^ 3 + (v₁ * b) ^ 3 = (u₂ * b) ^ 3 + (v₂ * b) ^ 3 := by
    calc (u₁ * b) ^ 3 + (v₁ * b) ^ 3
      _ = (u₁ ^ 3 + v₁ ^ 3) * b ^ 3 := by ring
      _ = (u₂ ^ 3 + v₂ ^ 3) * b ^ 3 := by rw [h_sum]
      _ = (u₂ * b) ^ 3 + (v₂ * b) ^ 3 := by ring
  have h_eq := cube_sum_injOn_of_isCubeSidon hS
    hb₁.1.2 hb₁.2.2 hb₂.1.2 hb₂.2.2 h_mul_le₁ h_mul_le₂ h_mul_sum
  exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_right hb h_eq.1)
    (Nat.eq_of_mul_eq_mul_right hb h_eq.2))

/-- Sum of Pair-Fiber Intersections under Shared Cube-Difference is at most `B.card`:
For `R` distinct pairs `(u i, v i)` (`u i < v i`) sharing `(v i)^3 - (u i)^3 = D`,
`∑ i ∈ range R, (fiber S B (u i) ∩ fiber S B (v i)).card ≤ B.card`. -/
lemma sum_card_inter_fiber_pairs_shared_diff_le {S B : Finset ℕ} {R D : ℕ} {u v : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hlt : ∀ i < R, u i < v i)
    (h_diff : ∀ i < R, (v i) ^ 3 - (u i) ^ 3 = D)
    (hne : ∀ i < R, ∀ j < R, i ≠ j → (u i, v i) ≠ (u j, v j)) :
    ∑ i ∈ Finset.range R, (fiber S B (u i) ∩ fiber S B (v i)).card ≤ B.card := by
  let F (i : ℕ) : Finset ℕ := fiber S B (u i) ∩ fiber S B (v i)
  have h_pw : (Finset.range R : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact disjoint_inter_fiber_of_shared_diff hS hb_pos (hlt i hi) (hlt j hj)
      ((h_diff i hi).trans (h_diff j hj).symm) (hne i hi j hj hij)
  have h_sub : (Finset.range R).biUnion F ⊆ B := by
    rw [Finset.biUnion_subset]
    intro i _
    exact Finset.inter_subset_left.trans (fiber_subset S B (u i))
  rw [← Finset.card_biUnion h_pw]
  exact Finset.card_le_card h_sub

/-- Sum of Pair-Fiber Intersections under Shared Cube-Sum is at most `B.card`:
For `R` distinct pairs `(u i, v i)` (`u i ≤ v i`) sharing `(u i)^3 + (v i)^3 = Sigma`,
`∑ i ∈ range R, (fiber S B (u i) ∩ fiber S B (v i)).card ≤ B.card`. -/
lemma sum_card_inter_fiber_pairs_shared_sum_le {S B : Finset ℕ} {R Sigma : ℕ} {u v : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hle : ∀ i < R, u i ≤ v i)
    (h_sum : ∀ i < R, (u i) ^ 3 + (v i) ^ 3 = Sigma)
    (hne : ∀ i < R, ∀ j < R, i ≠ j → (u i, v i) ≠ (u j, v j)) :
    ∑ i ∈ Finset.range R, (fiber S B (u i) ∩ fiber S B (v i)).card ≤ B.card := by
  let F (i : ℕ) : Finset ℕ := fiber S B (u i) ∩ fiber S B (v i)
  have h_pw : (Finset.range R : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact disjoint_inter_fiber_of_shared_sum hS hb_pos (hle i hi) (hle j hj)
      ((h_sum i hi).trans (h_sum j hj).symm) (hne i hi j hj hij)
  have h_sub : (Finset.range R).biUnion F ⊆ B := by
    rw [Finset.biUnion_subset]
    intro i _
    exact Finset.inter_subset_left.trans (fiber_subset S B (u i))
  rw [← Finset.card_biUnion h_pw]
  exact Finset.card_le_card h_sub

/-- Sum of Pair-Fiber Cardinalities under Shared Cube-Difference is at most `(R + 1) * B.card`:
For `R` distinct pairs `(u i, v i)` (`u i < v i`) sharing `(v i)^3 - (u i)^3 = D`,
`∑ i ∈ range R, ((fiber S B (u i)).card + (fiber S B (v i)).card) ≤ (R + 1) * B.card`. -/
lemma sum_add_card_fiber_pairs_shared_diff_le {S B : Finset ℕ} {R D : ℕ} {u v : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hlt : ∀ i < R, u i < v i)
    (h_diff : ∀ i < R, (v i) ^ 3 - (u i) ^ 3 = D)
    (hne : ∀ i < R, ∀ j < R, i ≠ j → (u i, v i) ≠ (u j, v j)) :
    ∑ i ∈ Finset.range R, ((fiber S B (u i)).card + (fiber S B (v i)).card) ≤
      (R + 1) * B.card := by
  have h_pt : ∀ i ∈ Finset.range R,
      (fiber S B (u i)).card + (fiber S B (v i)).card ≤
        B.card + (fiber S B (u i) ∩ fiber S B (v i)).card := by
    intro i _
    rw [← fiber_fiber_inter_eq]
    exact card_fiber_add_card_fiber_le S B (u i) (v i)
  have h_sum := Finset.sum_le_sum h_pt
  have h_inter := sum_card_inter_fiber_pairs_shared_diff_le hS hb_pos hlt h_diff hne
  calc ∑ i ∈ Finset.range R, ((fiber S B (u i)).card + (fiber S B (v i)).card)
    _ ≤ ∑ i ∈ Finset.range R, (B.card + (fiber S B (u i) ∩ fiber S B (v i)).card) := h_sum
    _ = R * B.card + ∑ i ∈ Finset.range R, (fiber S B (u i) ∩ fiber S B (v i)).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (R + 1) * B.card := by linarith

/-- Sum of Pair-Fiber Cardinalities under Shared Cube-Sum is at most `(R + 1) * B.card`:
For `R` distinct pairs `(u i, v i)` (`u i ≤ v i`) sharing `(u i)^3 + (v i)^3 = Sigma`,
`∑ i ∈ range R, ((fiber S B (u i)).card + (fiber S B (v i)).card) ≤ (R + 1) * B.card`. -/
lemma sum_add_card_fiber_pairs_shared_sum_le {S B : Finset ℕ} {R Sigma : ℕ} {u v : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hle : ∀ i < R, u i ≤ v i)
    (h_sum : ∀ i < R, (u i) ^ 3 + (v i) ^ 3 = Sigma)
    (hne : ∀ i < R, ∀ j < R, i ≠ j → (u i, v i) ≠ (u j, v j)) :
    ∑ i ∈ Finset.range R, ((fiber S B (u i)).card + (fiber S B (v i)).card) ≤
      (R + 1) * B.card := by
  have h_pt : ∀ i ∈ Finset.range R,
      (fiber S B (u i)).card + (fiber S B (v i)).card ≤
        B.card + (fiber S B (u i) ∩ fiber S B (v i)).card := by
    intro i _
    rw [← fiber_fiber_inter_eq]
    exact card_fiber_add_card_fiber_le S B (u i) (v i)
  have h_sum_le := Finset.sum_le_sum h_pt
  have h_inter := sum_card_inter_fiber_pairs_shared_sum_le hS hb_pos hle h_sum hne
  calc ∑ i ∈ Finset.range R, ((fiber S B (u i)).card + (fiber S B (v i)).card)
    _ ≤ ∑ i ∈ Finset.range R, (B.card + (fiber S B (u i) ∩ fiber S B (v i)).card) := h_sum_le
    _ = R * B.card + ∑ i ∈ Finset.range R, (fiber S B (u i) ∩ fiber S B (v i)).card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (R + 1) * B.card := by linarith

/-- Reduction of the Disproof of Erdős Problem 1206 (`erdos_1206.parts.i.disproof`) to
Cube-Sidon Density Decay (`IsCubeSidon A` for `A ⊆ Icc 1 N`):
If for every `c > 0` and `M : ℕ` there exists `N ≥ M` such that every cube-Sidon subset
`A ⊆ Icc 1 N` satisfies `(A.card : ℝ) < c * (N : ℝ)`, then `erdos_1206.parts.i` is false. -/
lemma disproof_of_isCubeSidon_upper_bound
    (h_decay : ∀ c : ℝ, 0 < c → ∀ M : ℕ, ∃ N ≥ M,
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → IsCubeSidon A → (A.card : ℝ) < c * (N : ℝ)) :
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)) := by
  rintro ⟨c, hc_pos, h_ev⟩
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨M, hM⟩
  rcases h_decay c hc_pos M with ⟨N, hNM, hN_bound⟩
  rcases hM N hNM with ⟨S, hS_sub, hS_sidon, hS_card⟩
  rcases pullback_cubeSidon hS_sub hS_sidon with ⟨A, hA_sub, hA_sidon, hA_card⟩
  have h_lt := hN_bound A hA_sub hA_sidon
  rw [hA_card] at h_lt
  linarith

/-- Disjointness-Free Single-Pair Partner Fiber Inequality (Cube-Difference Form):
If `x < y`, `u < w`, `(u, w) ≠ (x, y)`, and `u^3 + y^3 = x^3 + w^3`, then for any positive base
set `B` and cube-Sidon set `S`,
`(fiber S B x ∩ fiber S B y).card + (fiber S B u).card + (fiber S B w).card ≤ 2 * B.card`. -/
lemma card_inter_fiber_add_diff_partner_fibers_le {S B : Finset ℕ} {x y u w : ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hxy : x < y) (huw : u < w)
    (hne : (u, w) ≠ (x, y))
    (heq : u ^ 3 + y ^ 3 = x ^ 3 + w ^ 3) :
    (fiber S B x ∩ fiber S B y).card + (fiber S B u).card + (fiber S B w).card ≤
      2 * B.card := by
  have h_diff : w ^ 3 - u ^ 3 = y ^ 3 - x ^ 3 := by
    have hle_xy : x ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (le_of_lt hxy) 3
    have hle_uw : u ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left (le_of_lt huw) 3
    omega
  have h_disj := disjoint_inter_fiber_of_shared_diff hS hb_pos huw hxy h_diff hne
  have h_union_sub :
      (fiber S B u ∩ fiber S B w) ∪ (fiber S B x ∩ fiber S B y) ⊆ B :=
    Finset.union_subset
      (Finset.inter_subset_left.trans (fiber_subset S B u))
      (Finset.inter_subset_left.trans (fiber_subset S B x))
  have h_inter_sum :
      (fiber S B u ∩ fiber S B w).card + (fiber S B x ∩ fiber S B y).card ≤ B.card := by
    rw [← Finset.card_union_of_disjoint h_disj]
    exact Finset.card_le_card h_union_sub
  have h_ie : (fiber S B u).card + (fiber S B w).card ≤
      B.card + (fiber S B u ∩ fiber S B w).card := by
    rw [← fiber_fiber_inter_eq]
    exact card_fiber_add_card_fiber_le S B u w
  omega

/-- Disjointness-Free Single-Pair Partner Fiber Inequality (Cube-Sum Form):
If `x ≤ y`, `u ≤ w`, `(u, w) ≠ (x, y)`, and `x^3 + y^3 = u^3 + w^3`, then for any positive base
set `B` and cube-Sidon set `S`,
`(fiber S B x ∩ fiber S B y).card + (fiber S B u).card + (fiber S B w).card ≤ 2 * B.card`. -/
lemma card_inter_fiber_add_sum_partner_fibers_le {S B : Finset ℕ} {x y u w : ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hxy : x ≤ y) (huw : u ≤ w)
    (hne : (u, w) ≠ (x, y))
    (heq : x ^ 3 + y ^ 3 = u ^ 3 + w ^ 3) :
    (fiber S B x ∩ fiber S B y).card + (fiber S B u).card + (fiber S B w).card ≤
      2 * B.card := by
  have h_disj := disjoint_inter_fiber_of_shared_sum hS hb_pos huw hxy heq.symm hne
  have h_union_sub :
      (fiber S B u ∩ fiber S B w) ∪ (fiber S B x ∩ fiber S B y) ⊆ B :=
    Finset.union_subset
      (Finset.inter_subset_left.trans (fiber_subset S B u))
      (Finset.inter_subset_left.trans (fiber_subset S B x))
  have h_inter_sum :
      (fiber S B u ∩ fiber S B w).card + (fiber S B x ∩ fiber S B y).card ≤ B.card := by
    rw [← Finset.card_union_of_disjoint h_disj]
    exact Finset.card_le_card h_union_sub
  have h_ie : (fiber S B u).card + (fiber S B w).card ≤
      B.card + (fiber S B u ∩ fiber S B w).card := by
    rw [← fiber_fiber_inter_eq]
    exact card_fiber_add_card_fiber_le S B u w
  omega

/-- Exact Second-Moment Double-Counting Identity for Pairwise Fiber Intersections:
For any finite sets `S B U : Finset ℕ`, with `P_U = (U ×ˢ U).filter (fun p ↦ p.1 < p.2)`,
`2 * (∑ p ∈ P_U, (fiber S B p.1 ∩ fiber S B p.2).card) + ∑ γ ∈ U, (fiber S B γ).card = ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card`. -/
lemma two_mul_sum_inter_fiber_add_sum_fiber_eq_sum_sq (S B U : Finset ℕ) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * (∑ p ∈ P_U, (fiber S B p.1 ∩ fiber S B p.2).card) + ∑ γ ∈ U, (fiber S B γ).card =
      ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card := by
  intro P_U
  have h_pair_row : ∀ p ∈ P_U,
      (fiber S B p.1 ∩ fiber S B p.2).card =
        ∑ b ∈ B, if (p.1 * b ∈ S ∧ p.2 * b ∈ S) then 1 else 0 := by
    intro p _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext b
    simp only [fiber, Finset.mem_inter, Finset.mem_filter]
    tauto
  have h_pair_col : ∀ b ∈ B,
      ∑ p ∈ P_U, (if (p.1 * b ∈ S ∧ p.2 * b ∈ S) then 1 else 0) =
        (((fiber S U b) ×ˢ (fiber S U b)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card := by
    intro b _
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext p
    simp only [P_U, fiber, Finset.mem_filter, Finset.mem_product, mul_comm b]
    tauto
  have h_pair_comm :
      ∑ p ∈ P_U, (fiber S B p.1 ∩ fiber S B p.2).card =
        ∑ b ∈ B, (((fiber S U b) ×ˢ (fiber S U b)).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)).card := by
    rw [Finset.sum_congr rfl h_pair_row, Finset.sum_comm, ← Finset.sum_congr rfl h_pair_col]
  rw [h_pair_comm, Finset.mul_sum, sum_fiber_comm S U B, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  exact two_mul_card_lt_add_card_eq_sq (fiber S U b)

/-- Disjointness-Free Clique Partner-Pair Sum-of-Squares Inequality:
For any clique `U`, positive base set `B`, cube-Sidon set `S`, and partner-pair maps `u, w` on
`P_U = (U ×ˢ U).filter (p.1 < p.2)` satisfying `u p < w p`, `(u p, w p) ≠ p`, and
`(u p)^3 + p.2^3 = p.1^3 + (w p)^3` (without any disjointness assumption across `p`),
`2 * (∑ p ∈ P_U, ((fiber S B (u p)).card + (fiber S B (w p)).card)) + ∑ b ∈ B, (fiber S U b).card^2 ≤ 4 * B.card * P_U.card + ∑ γ ∈ U, (fiber S B γ).card`. -/
lemma sum_clique_pairs_diff_partner_fibers_sum_sq_le {S B U : Finset ℕ} {u w : ℕ × ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p < w p)
    (hne : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), (u p, w p) ≠ p)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      (u p) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * (∑ p ∈ P_U, ((fiber S B (u p)).card + (fiber S B (w p)).card)) +
      ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card ≤
      4 * B.card * P_U.card + ∑ γ ∈ U, (fiber S B γ).card := by
  intro P_U
  have h_pt : ∀ p ∈ P_U,
      (fiber S B p.1 ∩ fiber S B p.2).card +
        ((fiber S B (u p)).card + (fiber S B (w p)).card) ≤ 2 * B.card := by
    intro p hp
    have hlt_p : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have h_single := card_inter_fiber_add_diff_partner_fibers_le
      hS hb_pos hlt_p (huw p hp) (hne p hp) (heq p hp)
    omega
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h_sum
  have h_m2 :
      2 * (∑ p ∈ P_U, (fiber S B p.1 ∩ fiber S B p.2).card) + ∑ γ ∈ U, (fiber S B γ).card =
        ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card :=
    two_mul_sum_inter_fiber_add_sum_fiber_eq_sum_sq S B U
  linarith

/-- Disjointness-Free Clique Partner-Pair Quadratic Fiber Inequality:
Under the hypotheses of `sum_clique_pairs_diff_partner_fibers_sum_sq_le` (with no disjointness
assumption on `{u p, w p}` across `p`),
`2 * B.card * (∑ p ∈ P_U, ((fiber S B (u p)).card + (fiber S B (w p)).card)) + (∑ γ ∈ U, (fiber S B γ).card)^2 ≤ 4 * B.card^2 * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card)`. -/
lemma sum_clique_pairs_diff_partner_fibers_quadratic_le {S B U : Finset ℕ} {u w : ℕ × ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), u p < w p)
    (hne : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), (u p, w p) ≠ p)
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      (u p) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ((fiber S B (u p)).card + (fiber S B (w p)).card)) +
      (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤
      4 * B.card * B.card * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_sum_sq :
      2 * (∑ p ∈ P_U, ((fiber S B (u p)).card + (fiber S B (w p)).card)) +
        ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card ≤
        4 * B.card * P_U.card + ∑ γ ∈ U, (fiber S B γ).card :=
    sum_clique_pairs_diff_partner_fibers_sum_sq_le hS hb_pos huw hne heq
  have h_mul := Nat.mul_le_mul_left B.card h_sum_sq
  have h_cs := sq_sum_le_card_mul_sum_sq B (fun b ↦ (fiber S U b).card)
  rw [← sum_fiber_comm S U B] at h_cs
  nlinarith

/-- Multi-Partner Single-Pair Fiber Inequality (`K` Partner Pairs Sharing `y^3 - x^3`):
If `x < y` and `(u k, w k)` (`k < K`) are `K` distinct pairs with `u k < w k`,
`(u k, w k) ≠ (x, y)`, and `(u k)^3 + y^3 = x^3 + (w k)^3`, then for any positive base set `B`
and cube-Sidon set `S`,
`(fiber S B x ∩ fiber S B y).card + ∑ k ∈ range K, ((fiber S B (u k)).card + (fiber S B (w k)).card) ≤ (K + 1) * B.card`. -/
lemma card_inter_fiber_add_multi_diff_partner_fibers_le {S B : Finset ℕ}
    {x y K : ℕ} {u w : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hxy : x < y)
    (huw : ∀ k < K, u k < w k)
    (hne_xy : ∀ k < K, (u k, w k) ≠ (x, y))
    (hne_kk : ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u k₁, w k₁) ≠ (u k₂, w k₂))
    (heq : ∀ k < K, (u k) ^ 3 + y ^ 3 = x ^ 3 + (w k) ^ 3) :
    (fiber S B x ∩ fiber S B y).card +
      ∑ k ∈ Finset.range K, ((fiber S B (u k)).card + (fiber S B (w k)).card) ≤
      (K + 1) * B.card := by
  let F (k : ℕ) : Finset ℕ := fiber S B (u k) ∩ fiber S B (w k)
  let F_xy : Finset ℕ := fiber S B x ∩ fiber S B y
  have h_diff : ∀ k < K, (w k) ^ 3 - (u k) ^ 3 = y ^ 3 - x ^ 3 := by
    intro k hk
    have hle_xy : x ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (le_of_lt hxy) 3
    have hle_uw : (u k) ^ 3 ≤ (w k) ^ 3 := Nat.pow_le_pow_left (le_of_lt (huw k hk)) 3
    have := heq k hk
    omega
  have h_pw : (Finset.range K : Set ℕ).PairwiseDisjoint F := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    exact disjoint_inter_fiber_of_shared_diff hS hb_pos (huw k₁ hk₁) (huw k₂ hk₂)
      ((h_diff k₁ hk₁).trans (h_diff k₂ hk₂).symm) (hne_kk k₁ hk₁ k₂ hk₂ hne)
  have h_disj_xy : Disjoint F_xy ((Finset.range K).biUnion F) := by
    rw [Finset.disjoint_biUnion_right]
    intro k hk
    rw [Finset.mem_range] at hk
    exact (disjoint_inter_fiber_of_shared_diff hS hb_pos (huw k hk) hxy
      (h_diff k hk) (hne_xy k hk)).symm
  have h_union_sub : F_xy ∪ (Finset.range K).biUnion F ⊆ B := by
    refine Finset.union_subset (Finset.inter_subset_left.trans (fiber_subset S B x)) ?_
    rw [Finset.biUnion_subset]
    intro k _
    exact Finset.inter_subset_left.trans (fiber_subset S B (u k))
  have h_inter_bound : F_xy.card + ∑ k ∈ Finset.range K, (F k).card ≤ B.card := by
    rw [← Finset.card_biUnion h_pw, ← Finset.card_union_of_disjoint h_disj_xy]
    exact Finset.card_le_card h_union_sub
  have h_ie_pt : ∀ k ∈ Finset.range K,
      (fiber S B (u k)).card + (fiber S B (w k)).card ≤ B.card + (F k).card := by
    intro k _
    dsimp only [F]
    rw [← fiber_fiber_inter_eq]
    exact card_fiber_add_card_fiber_le S B (u k) (w k)
  have h_ie_sum := Finset.sum_le_sum h_ie_pt
  calc F_xy.card + ∑ k ∈ Finset.range K, ((fiber S B (u k)).card + (fiber S B (w k)).card)
    _ ≤ F_xy.card + ∑ k ∈ Finset.range K, (B.card + (F k).card) :=
      Nat.add_le_add_left h_ie_sum _
    _ = F_xy.card + (K * B.card + ∑ k ∈ Finset.range K, (F k).card) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (K + 1) * B.card := by linarith

/-- Clique Multi-Partner Quadratic Fiber Inequality (`K` Partner Pairs per Clique Pair):
Given a clique `U`, positive base set `B`, cube-Sidon set `S`, and `K` partner pairs
`(u p k, w p k)` (`k < K`) for each `p ∈ P_U = (U ×ˢ U).filter (p.1 < p.2)` sharing
`(w p k)^3 - (u p k)^3 = p.2^3 - p.1^3` (with no disjointness assumption across distinct `p`),
`2 * B.card * (∑ p ∈ P_U, ∑ k ∈ range K, ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) + (∑ γ ∈ U, (fiber S B γ).card)^2 ≤ 2 * (K + 1) * B.card^2 * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card)`. -/
lemma sum_clique_pairs_multi_diff_partner_fibers_quadratic_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k < w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, (u p k) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤
      2 * (K + 1) * B.card * B.card * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_pt : ∀ p ∈ P_U,
      (fiber S B p.1 ∩ fiber S B p.2).card +
        ∑ k ∈ Finset.range K, ((fiber S B (u p k)).card + (fiber S B (w p k)).card) ≤
        (K + 1) * B.card := by
    intro p hp
    have hlt_p : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact card_inter_fiber_add_multi_diff_partner_fibers_le hS hb_pos hlt_p
      (huw p hp) (hne_xy p hp) (hne_kk p hp) (heq p hp)
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h_sum
  have h_m2 :
      2 * (∑ p ∈ P_U, (fiber S B p.1 ∩ fiber S B p.2).card) + ∑ γ ∈ U, (fiber S B γ).card =
        ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card :=
    two_mul_sum_inter_fiber_add_sum_fiber_eq_sum_sq S B U
  have h_sum_sq :
      2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card ≤
        2 * (K + 1) * B.card * P_U.card + ∑ γ ∈ U, (fiber S B γ).card := by
    nlinarith
  have h_mul := Nat.mul_le_mul_left B.card h_sum_sq
  have h_cs := sq_sum_le_card_mul_sum_sq B (fun b ↦ (fiber S U b).card)
  rw [← sum_fiber_comm S U B] at h_cs
  nlinarith

/-- Multi-Partner Single-Pair Fiber Inequality (`K` Partner Pairs Sharing `x^3 + y^3`):
If `x ≤ y` and `(u k, w k)` (`k < K`) are `K` distinct pairs with `u k ≤ w k`,
`(u k, w k) ≠ (x, y)`, and `x^3 + y^3 = (u k)^3 + (w k)^3`, then for any positive base set `B`
and cube-Sidon set `S`,
`(fiber S B x ∩ fiber S B y).card + ∑ k ∈ range K, ((fiber S B (u k)).card + (fiber S B (w k)).card) ≤ (K + 1) * B.card`. -/
lemma card_inter_fiber_add_multi_sum_partner_fibers_le {S B : Finset ℕ}
    {x y K : ℕ} {u w : ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (hxy : x ≤ y)
    (huw : ∀ k < K, u k ≤ w k)
    (hne_xy : ∀ k < K, (u k, w k) ≠ (x, y))
    (hne_kk : ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u k₁, w k₁) ≠ (u k₂, w k₂))
    (heq : ∀ k < K, x ^ 3 + y ^ 3 = (u k) ^ 3 + (w k) ^ 3) :
    (fiber S B x ∩ fiber S B y).card +
      ∑ k ∈ Finset.range K, ((fiber S B (u k)).card + (fiber S B (w k)).card) ≤
      (K + 1) * B.card := by
  let F (k : ℕ) : Finset ℕ := fiber S B (u k) ∩ fiber S B (w k)
  let F_xy : Finset ℕ := fiber S B x ∩ fiber S B y
  have h_pw : (Finset.range K : Set ℕ).PairwiseDisjoint F := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    exact disjoint_inter_fiber_of_shared_sum hS hb_pos (huw k₁ hk₁) (huw k₂ hk₂)
      ((heq k₁ hk₁).symm.trans (heq k₂ hk₂)) (hne_kk k₁ hk₁ k₂ hk₂ hne)
  have h_disj_xy : Disjoint F_xy ((Finset.range K).biUnion F) := by
    rw [Finset.disjoint_biUnion_right]
    intro k hk
    rw [Finset.mem_range] at hk
    exact (disjoint_inter_fiber_of_shared_sum hS hb_pos (huw k hk) hxy
      (heq k hk).symm (hne_xy k hk)).symm
  have h_union_sub : F_xy ∪ (Finset.range K).biUnion F ⊆ B := by
    refine Finset.union_subset (Finset.inter_subset_left.trans (fiber_subset S B x)) ?_
    rw [Finset.biUnion_subset]
    intro k _
    exact Finset.inter_subset_left.trans (fiber_subset S B (u k))
  have h_inter_bound : F_xy.card + ∑ k ∈ Finset.range K, (F k).card ≤ B.card := by
    rw [← Finset.card_biUnion h_pw, ← Finset.card_union_of_disjoint h_disj_xy]
    exact Finset.card_le_card h_union_sub
  have h_ie_pt : ∀ k ∈ Finset.range K,
      (fiber S B (u k)).card + (fiber S B (w k)).card ≤ B.card + (F k).card := by
    intro k _
    dsimp only [F]
    rw [← fiber_fiber_inter_eq]
    exact card_fiber_add_card_fiber_le S B (u k) (w k)
  have h_ie_sum := Finset.sum_le_sum h_ie_pt
  calc F_xy.card + ∑ k ∈ Finset.range K, ((fiber S B (u k)).card + (fiber S B (w k)).card)
    _ ≤ F_xy.card + ∑ k ∈ Finset.range K, (B.card + (F k).card) :=
      Nat.add_le_add_left h_ie_sum _
    _ = F_xy.card + (K * B.card + ∑ k ∈ Finset.range K, (F k).card) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (K + 1) * B.card := by linarith

/-- Clique Multi-Partner Quadratic Fiber Inequality (Cube-Sum Form):
Given a clique `U`, positive base set `B`, cube-Sidon set `S`, and `K` partner pairs
`(u p k, w p k)` (`k < K`) for each `p ∈ P_U = (U ×ˢ U).filter (p.1 < p.2)` sharing
`p.1^3 + p.2^3 = (u p k)^3 + (w p k)^3` (with no disjointness assumption across distinct `p`),
`2 * B.card * (∑ p ∈ P_U, ∑ k ∈ range K, ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) + (∑ γ ∈ U, (fiber S B γ).card)^2 ≤ 2 * (K + 1) * B.card^2 * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card)`. -/
lemma sum_clique_pairs_multi_sum_partner_fibers_quadratic_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k ≤ w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, p.1 ^ 3 + p.2 ^ 3 = (u p k) ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤
      2 * (K + 1) * B.card * B.card * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_pt : ∀ p ∈ P_U,
      (fiber S B p.1 ∩ fiber S B p.2).card +
        ∑ k ∈ Finset.range K, ((fiber S B (u p k)).card + (fiber S B (w p k)).card) ≤
        (K + 1) * B.card := by
    intro p hp
    have hle_p : p.1 ≤ p.2 := le_of_lt (Finset.mem_filter.mp hp).2
    exact card_inter_fiber_add_multi_sum_partner_fibers_le hS hb_pos hle_p
      (huw p hp) (hne_xy p hp) (hne_kk p hp) (heq p hp)
  have h_sum := Finset.sum_le_sum h_pt
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h_sum
  have h_m2 :
      2 * (∑ p ∈ P_U, (fiber S B p.1 ∩ fiber S B p.2).card) + ∑ γ ∈ U, (fiber S B γ).card =
        ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card :=
    two_mul_sum_inter_fiber_add_sum_fiber_eq_sum_sq S B U
  have h_sum_sq :
      2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        ∑ b ∈ B, (fiber S U b).card * (fiber S U b).card ≤
        2 * (K + 1) * B.card * P_U.card + ∑ γ ∈ U, (fiber S B γ).card := by
    nlinarith
  have h_mul := Nat.mul_le_mul_left B.card h_sum_sq
  have h_cs := sq_sum_le_card_mul_sum_sq B (fun b ↦ (fiber S U b).card)
  rw [← sum_fiber_comm S U B] at h_cs
  nlinarith

/-- Explicit `U.card * U.card` Form of `sum_clique_pairs_multi_diff_partner_fibers_quadratic_le`:
Substituting `2 * P_U.card + U.card = U.card * U.card` yields
`2 * B.card * (∑ p ∈ P_U, ∑ k ∈ range K, ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) + (∑ γ ∈ U, (fiber S B γ).card)^2 + (K + 1) * B.card^2 * U.card ≤ (K + 1) * B.card^2 * (U.card * U.card) + B.card * (∑ γ ∈ U, (fiber S B γ).card)`. -/
lemma sum_clique_multi_diff_partner_fibers_card_sq_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k < w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, (u p k) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) +
      (K + 1) * B.card * B.card * U.card ≤
      (K + 1) * B.card * B.card * (U.card * U.card) +
      B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_quad :
      2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤
        2 * (K + 1) * B.card * B.card * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card) :=
    sum_clique_pairs_multi_diff_partner_fibers_quadratic_le hS hb_pos huw hne_xy hne_kk heq
  have h_PU : 2 * P_U.card + U.card = U.card * U.card :=
    two_mul_card_lt_add_card_eq_sq U
  have h_PU_mul :
      2 * (K + 1) * B.card * B.card * P_U.card + (K + 1) * B.card * B.card * U.card =
        (K + 1) * B.card * B.card * (U.card * U.card) := by
    rw [← h_PU]
    ring
  linarith

/-- Explicit `U.card * U.card` Form of `sum_clique_pairs_multi_sum_partner_fibers_quadratic_le`:
Substituting `2 * P_U.card + U.card = U.card * U.card` yields
`2 * B.card * (∑ p ∈ P_U, ∑ k ∈ range K, ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) + (∑ γ ∈ U, (fiber S B γ).card)^2 + (K + 1) * B.card^2 * U.card ≤ (K + 1) * B.card^2 * (U.card * U.card) + B.card * (∑ γ ∈ U, (fiber S B γ).card)`. -/
lemma sum_clique_multi_sum_partner_fibers_card_sq_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ}
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k ≤ w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, p.1 ^ 3 + p.2 ^ 3 = (u p k) ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) +
      (K + 1) * B.card * B.card * U.card ≤
      (K + 1) * B.card * B.card * (U.card * U.card) +
      B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_quad :
      2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) ≤
        2 * (K + 1) * B.card * B.card * P_U.card + B.card * (∑ γ ∈ U, (fiber S B γ).card) :=
    sum_clique_pairs_multi_sum_partner_fibers_quadratic_le hS hb_pos huw hne_xy hne_kk heq
  have h_PU : 2 * P_U.card + U.card = U.card * U.card :=
    two_mul_card_lt_add_card_eq_sq U
  have h_PU_mul :
      2 * (K + 1) * B.card * B.card * P_U.card + (K + 1) * B.card * B.card * U.card =
        (K + 1) * B.card * B.card * (U.card * U.card) := by
    rw [← h_PU]
    ring
  linarith

/-- Elementary AM-GM / Tangent Line Inequality in `ℕ`: `2 * a * b ≤ a * a + b * b`. -/
lemma two_mul_le_sq_add_sq (a b : ℕ) : 2 * a * b ≤ a * a + b * b := by
  zify
  have : 0 ≤ (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) - 2 * (a : ℤ) * (b : ℤ) := by
    calc (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) - 2 * (a : ℤ) * (b : ℤ)
      _ = ((a : ℤ) - (b : ℤ)) ^ 2 := by ring
      _ ≥ 0 := sq_nonneg _
  linarith

/-- Linearized Weighted Fiber Capacity Bound for a Clique `U` and `K` Cube-Difference Partner Pairs:
For any tangent parameter `M : ℕ`, combining `sum_clique_multi_diff_partner_fibers_card_sq_le` with
`2 * M * S_U ≤ S_U^2 + M^2` yields the linear weighted fiber inequality:
`2 * B.card * S_W + 2 * M * S_U + (K + 1) * B.card^2 * U.card ≤ (K + 1) * B.card^2 * U.card^2 + M^2 + B.card * S_U`. -/
lemma linearized_clique_multi_diff_partner_fibers_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ} (M : ℕ)
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k < w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, (u p k) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      2 * M * (∑ γ ∈ U, (fiber S B γ).card) +
      (K + 1) * B.card * B.card * U.card ≤
      (K + 1) * B.card * B.card * (U.card * U.card) +
      M * M + B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_sq :
      2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) +
        (K + 1) * B.card * B.card * U.card ≤
        (K + 1) * B.card * B.card * (U.card * U.card) +
        B.card * (∑ γ ∈ U, (fiber S B γ).card) :=
    sum_clique_multi_diff_partner_fibers_card_sq_le hS hb_pos huw hne_xy hne_kk heq
  have h_amgm := two_mul_le_sq_add_sq M (∑ γ ∈ U, (fiber S B γ).card)
  linarith

/-- Linearized Weighted Fiber Capacity Bound for a Clique `U` and `K` Cube-Sum Partner Pairs:
For any tangent parameter `M : ℕ`, combining `sum_clique_multi_sum_partner_fibers_card_sq_le` with
`2 * M * S_U ≤ S_U^2 + M^2` yields the linear weighted fiber inequality:
`2 * B.card * S_W + 2 * M * S_U + (K + 1) * B.card^2 * U.card ≤ (K + 1) * B.card^2 * U.card^2 + M^2 + B.card * S_U`. -/
lemma linearized_clique_multi_sum_partner_fibers_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ} (M : ℕ)
    (hS : IsCubeSidon S)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k ≤ w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, p.1 ^ 3 + p.2 ^ 3 = (u p k) ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      2 * M * (∑ γ ∈ U, (fiber S B γ).card) +
      (K + 1) * B.card * B.card * U.card ≤
      (K + 1) * B.card * B.card * (U.card * U.card) +
      M * M + B.card * (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_sq :
      2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        (∑ γ ∈ U, (fiber S B γ).card) * (∑ γ ∈ U, (fiber S B γ).card) +
        (K + 1) * B.card * B.card * U.card ≤
        (K + 1) * B.card * B.card * (U.card * U.card) +
        B.card * (∑ γ ∈ U, (fiber S B γ).card) :=
    sum_clique_multi_sum_partner_fibers_card_sq_le hS hb_pos huw hne_xy hne_kk heq
  have h_amgm := two_mul_le_sq_add_sq M (∑ γ ∈ U, (fiber S B γ).card)
  linarith

/-- Scale-Reduced Linearized Weighted Fiber Capacity Bound (Cube-Difference Form):
Setting `M = B.card * m` in `linearized_clique_multi_diff_partner_fibers_le` and cancelling `0 < B.card`
yields for any `m : ℕ`:
`2 * S_W + 2 * m * S_U + (K + 1) * B.card * U.card ≤ ((K + 1) * (U.card * U.card) + m * m) * B.card + S_U`. -/
lemma scale_reduced_clique_multi_diff_partner_fibers_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ} (m : ℕ)
    (hS : IsCubeSidon S)
    (hB_nonempty : 0 < B.card)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k < w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, (u p k) ^ 3 + p.2 ^ 3 = p.1 ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      2 * m * (∑ γ ∈ U, (fiber S B γ).card) +
      (K + 1) * B.card * U.card ≤
      ((K + 1) * (U.card * U.card) + m * m) * B.card +
      (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_lin :
      2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        2 * (B.card * m) * (∑ γ ∈ U, (fiber S B γ).card) +
        (K + 1) * B.card * B.card * U.card ≤
        (K + 1) * B.card * B.card * (U.card * U.card) +
        (B.card * m) * (B.card * m) + B.card * (∑ γ ∈ U, (fiber S B γ).card) :=
    linearized_clique_multi_diff_partner_fibers_le (B.card * m) hS hb_pos huw hne_xy hne_kk heq
  have h_mul :
      B.card * (2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        2 * m * (∑ γ ∈ U, (fiber S B γ).card) +
        (K + 1) * B.card * U.card) ≤
      B.card * (((K + 1) * (U.card * U.card) + m * m) * B.card +
        (∑ γ ∈ U, (fiber S B γ).card)) := by
    calc B.card * (2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
            ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
          2 * m * (∑ γ ∈ U, (fiber S B γ).card) +
          (K + 1) * B.card * U.card)
      _ = 2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
            ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
          2 * (B.card * m) * (∑ γ ∈ U, (fiber S B γ).card) +
          (K + 1) * B.card * B.card * U.card := by ring
      _ ≤ (K + 1) * B.card * B.card * (U.card * U.card) +
          (B.card * m) * (B.card * m) + B.card * (∑ γ ∈ U, (fiber S B γ).card) := h_lin
      _ = B.card * (((K + 1) * (U.card * U.card) + m * m) * B.card +
          (∑ γ ∈ U, (fiber S B γ).card)) := by ring
  exact Nat.le_of_mul_le_mul_left h_mul hB_nonempty

/-- Scale-Reduced Linearized Weighted Fiber Capacity Bound (Cube-Sum Form):
Setting `M = B.card * m` in `linearized_clique_multi_sum_partner_fibers_le` and cancelling `0 < B.card`
yields for any `m : ℕ`:
`2 * S_W + 2 * m * S_U + (K + 1) * B.card * U.card ≤ ((K + 1) * (U.card * U.card) + m * m) * B.card + S_U`. -/
lemma scale_reduced_clique_multi_sum_partner_fibers_le {S B U : Finset ℕ}
    {K : ℕ} {u w : ℕ × ℕ → ℕ → ℕ} (m : ℕ)
    (hS : IsCubeSidon S)
    (hB_nonempty : 0 < B.card)
    (hb_pos : ∀ b ∈ B, 0 < b)
    (huw : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, u p k ≤ w p k)
    (hne_xy : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2), ∀ k < K, (u p k, w p k) ≠ p)
    (hne_kk : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k₁ < K, ∀ k₂ < K, k₁ ≠ k₂ → (u p k₁, w p k₁) ≠ (u p k₂, w p k₂))
    (heq : ∀ p ∈ (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2),
      ∀ k < K, p.1 ^ 3 + p.2 ^ 3 = (u p k) ^ 3 + (w p k) ^ 3) :
    let P_U := (U ×ˢ U).filter (fun p : ℕ × ℕ ↦ p.1 < p.2)
    2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
        ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
      2 * m * (∑ γ ∈ U, (fiber S B γ).card) +
      (K + 1) * B.card * U.card ≤
      ((K + 1) * (U.card * U.card) + m * m) * B.card +
      (∑ γ ∈ U, (fiber S B γ).card) := by
  intro P_U
  have h_lin :
      2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        2 * (B.card * m) * (∑ γ ∈ U, (fiber S B γ).card) +
        (K + 1) * B.card * B.card * U.card ≤
        (K + 1) * B.card * B.card * (U.card * U.card) +
        (B.card * m) * (B.card * m) + B.card * (∑ γ ∈ U, (fiber S B γ).card) :=
    linearized_clique_multi_sum_partner_fibers_le (B.card * m) hS hb_pos huw hne_xy hne_kk heq
  have h_mul :
      B.card * (2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
          ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
        2 * m * (∑ γ ∈ U, (fiber S B γ).card) +
        (K + 1) * B.card * U.card) ≤
      B.card * (((K + 1) * (U.card * U.card) + m * m) * B.card +
        (∑ γ ∈ U, (fiber S B γ).card)) := by
    calc B.card * (2 * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
            ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
          2 * m * (∑ γ ∈ U, (fiber S B γ).card) +
          (K + 1) * B.card * U.card)
      _ = 2 * B.card * (∑ p ∈ P_U, ∑ k ∈ Finset.range K,
            ((fiber S B (u p k)).card + (fiber S B (w p k)).card)) +
          2 * (B.card * m) * (∑ γ ∈ U, (fiber S B γ).card) +
          (K + 1) * B.card * B.card * U.card := by ring
      _ ≤ (K + 1) * B.card * B.card * (U.card * U.card) +
          (B.card * m) * (B.card * m) + B.card * (∑ γ ∈ U, (fiber S B γ).card) := h_lin
      _ = B.card * (((K + 1) * (U.card * U.card) + m * m) * B.card +
          (∑ γ ∈ U, (fiber S B γ).card)) := by ring
  exact Nat.le_of_mul_le_mul_left h_mul hB_nonempty

end Erdos1206
