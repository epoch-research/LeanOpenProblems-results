import Submission.AgentC_Blocks

/-!
# From finite quadratic blocks to one dense-often infinite Sidon set

The conclusion is deliberately only an unbounded sequence of dense scales,
not a lower bound at every sufficiently large scale. Thus it does not settle
or assume the density conjecture.
-/

open Set

namespace AgentC

/-- The availability of finite Sidon blocks of quadratic diameter. -/
def QuadraticSidonBlocks : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ B : Finset ℕ,
    m < B.card ∧ B ⊆ Finset.Icc 1 (8 * m ^ 2) ∧ IsSidon (B : Set ℕ)

/-- Every positive finite Sidon prefix has a much denser finite extension. -/
theorem dense_finite_extension (hblocks : QuadraticSidonBlocks)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) {M : ℕ}
    (hAinterval : A ⊆ Finset.Icc 1 M) :
    ∃ C : Finset ℕ, ∃ N : ℕ, A ⊆ C ∧ IsSidon (C : Set ℕ) ∧
      C ⊆ Finset.Icc 1 N ∧ M < N ∧ N ≤ 80 * C.card ^ 2 ∧
      ∀ x ∈ C, x ∈ A ∨ M ^ 4 < x := by
  let m := max 2 (max M (max (M ^ 4) (2 * A.card ^ 2 + 2)))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hMm : M ≤ m := (le_max_left M _).trans (le_max_right _ _)
  have hm4 : M ^ 4 ≤ m := (le_max_left _ _).trans ((le_max_right M _).trans (le_max_right _ _))
  have hmA : 2 * A.card ^ 2 + 2 ≤ m :=
    (le_max_right _ _).trans ((le_max_right M _).trans (le_max_right _ _))
  obtain ⟨B, hcard, hBinterval, hB⟩ := hblocks m hm2
  have hBbound : ∀ b ∈ B, b ≤ 8 * m ^ 2 := by
    intro b hb
    exact (Finset.mem_Icc.mp (hBinterval hb)).2
  obtain ⟨C, hAC, hC, hCinterval, hCcard, hCgap⟩ :=
    finite_sidon_extension A B hA hB hAinterval hBbound
  let N := 2 * M + 2 * (8 * m ^ 2) + 1
  have hmC : m ≤ 2 * C.card := by omega
  have hp : m ^ 2 ≤ (2 * C.card) ^ 2 := Nat.pow_le_pow_left hmC 2
  have hNbound : N ≤ 19 * m ^ 2 := by
    dsimp [N]
    nlinarith
  have hfinal : N ≤ 80 * C.card ^ 2 := by
    have hbound := hNbound.trans (Nat.mul_le_mul_left 19 hp)
    nlinarith
  refine ⟨C, N, hAC, hC, hCinterval, ?_, hfinal, ?_⟩
  · dsimp [N]
    omega
  · intro x hx
    rcases hCgap x hx with hxA | hlarge
    · exact Or.inl hxA
    · right
      have hguard : M ^ 4 < 2 * M + 8 * m ^ 2 + 1 := by nlinarith
      omega

/-- One finite stage together with the scale witnessing its dense growth. -/
structure DenseStage where
  block : Finset ℕ
  bound : ℕ
  sidon : IsSidon (block : Set ℕ)
  interval : block ⊆ Finset.Icc 1 bound
  dense : bound ≤ 80 * block.card ^ 2

noncomputable def initialStage : DenseStage where
  block := ∅
  bound := 0
  sidon := by simp [IsSidon]
  interval := by simp
  dense := by simp

/-- The next stage contains the old one and has a strictly larger scale. -/
noncomputable def nextStage (hblocks : QuadraticSidonBlocks) (s : DenseStage) :
    {t : DenseStage // s.block ⊆ t.block ∧ s.bound < t.bound ∧
      ∀ x ∈ t.block, x ∈ s.block ∨ s.bound ^ 4 < x} := by
  classical
  apply Classical.choice
  obtain ⟨C, N, hsub, hs, hinterval, hlarge, hdense, hgap⟩ :=
    dense_finite_extension hblocks s.block s.sidon s.interval
  exact ⟨⟨⟨C, N, hs, hinterval, hdense⟩, hsub, hlarge, hgap⟩⟩

noncomputable def stages (hblocks : QuadraticSidonBlocks) : ℕ → DenseStage
  | 0 => initialStage
  | n + 1 => (nextStage hblocks (stages hblocks n)).1

lemma stages_step_subset (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    (stages hblocks n).block ⊆ (stages hblocks (n + 1)).block :=
  (nextStage hblocks (stages hblocks n)).2.1

lemma stages_mono (hblocks : QuadraticSidonBlocks) :
    Monotone (fun n => (stages hblocks n).block) :=
  monotone_nat_of_le_succ (stages_step_subset hblocks)

lemma stages_step_lt (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    (stages hblocks n).bound < (stages hblocks (n + 1)).bound :=
  (nextStage hblocks (stages hblocks n)).2.2.1

lemma stages_step_gap (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    ∀ x ∈ (stages hblocks (n + 1)).block,
      x ∈ (stages hblocks n).block ∨ (stages hblocks n).bound ^ 4 < x :=
  (nextStage hblocks (stages hblocks n)).2.2.2

lemma stages_bound_mono (hblocks : QuadraticSidonBlocks) :
    Monotone (fun n => (stages hblocks n).bound) :=
  monotone_nat_of_le_succ (fun n => (stages_step_lt hblocks n).le)

lemma stages_bound_ge_index (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    n ≤ (stages hblocks n).bound := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hs := stages_step_lt hblocks n
    omega


lemma stages_long_gap (hblocks : QuadraticSidonBlocks) (i j : ℕ) (hij : i ≤ j) :
    ∀ x ∈ (stages hblocks j).block,
      x ∈ (stages hblocks i).block ∨ (stages hblocks i).bound ^ 4 < x := by
  induction j, hij using Nat.le_induction with
  | base =>
    intro x hx
    exact Or.inl hx
  | succ j hij ih =>
    intro x hx
    rcases stages_step_gap hblocks j x hx with hprev | hlarge
    · exact ih x hprev
    · right
      have hp : (stages hblocks i).bound ^ 4 ≤ (stages hblocks j).bound ^ 4 :=
        Nat.pow_le_pow_left (stages_bound_mono hblocks hij) 4
      exact lt_of_le_of_lt hp hlarge

noncomputable def denseUnion (hblocks : QuadraticSidonBlocks) : Set ℕ :=
  ⋃ n : ℕ, ((stages hblocks n).block : Set ℕ)

lemma stage_subset_denseUnion (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    ((stages hblocks n).block : Set ℕ) ⊆ denseUnion hblocks := by
  intro a ha
  exact Set.mem_iUnion.mpr ⟨n, ha⟩

lemma denseUnion_positive (hblocks : QuadraticSidonBlocks) :
    denseUnion hblocks ⊆ Set.Ici 1 := by
  intro x hx
  obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
  exact (Finset.mem_Icc.mp ((stages hblocks n).interval hx)).1


/-- Later stages never introduce elements into the deliberately reserved gap. -/
lemma denseUnion_gap (hblocks : QuadraticSidonBlocks) (i : ℕ) {x : ℕ}
    (hx : x ∈ denseUnion hblocks) :
    x ∈ (stages hblocks i).block ∨ (stages hblocks i).bound ^ 4 < x := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  by_cases hji : j ≤ i
  · exact Or.inl (stages_mono hblocks hji hj)
  · exact stages_long_gap hblocks i j (by omega) x hj

lemma tally_at_gap_le_bound (hblocks : QuadraticSidonBlocks) (i : ℕ) :
    tally (denseUnion hblocks) ((stages hblocks i).bound ^ 4) ≤ (stages hblocks i).bound := by
  have hsubset : Set.Icc 1 ((stages hblocks i).bound ^ 4) ∩ denseUnion hblocks ⊆
      ((stages hblocks i).block : Set ℕ) := by
    intro x hx
    rcases denseUnion_gap hblocks i hx.2 with h | h
    · exact h
    · have hxle : x ≤ (stages hblocks i).bound ^ 4 := hx.1.2
      omega
  have hcount := Set.ncard_le_ncard hsubset (Finset.finite_toSet _)
  have hsize : (stages hblocks i).block.card ≤ (stages hblocks i).bound := by
    have h := Finset.card_le_card (stages hblocks i).interval
    simpa using h
  have hcount' : tally (denseUnion hblocks) ((stages hblocks i).bound ^ 4) ≤
      (stages hblocks i).block.card := by
    simpa only [tally, Set.ncard_coe_finset] using hcount
  exact hcount'.trans hsize

/-- The same construction can simultaneously have dense scales and extremely
sparse scales: no fixed constant bounds `N` by a multiple of `A(N)^3`. -/
theorem denseUnion_deep_gaps (hblocks : QuadraticSidonBlocks) :
    ∀ C K : ℕ, ∃ N ≥ K, C * (tally (denseUnion hblocks) N) ^ 3 < N := by
  intro C K
  let n := max (C + 1) (K + 1)
  let M := (stages hblocks n).bound
  let N := M ^ 4
  have hcn : C + 1 ≤ n := le_max_left _ _
  have hkn : K + 1 ≤ n := le_max_right _ _
  have hnM : n ≤ M := stages_bound_ge_index hblocks n
  have hCM : C < M := by omega
  have hKM : K ≤ M := by omega
  have hMpos : 0 < M := by omega
  have hMN : M ≤ N := Nat.le_self_pow (by decide : 4 ≠ 0) M
  have hcard : tally (denseUnion hblocks) N ≤ M := tally_at_gap_le_bound hblocks n
  have hmul := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hcard 3)
  have hlt := Nat.mul_lt_mul_of_pos_right hCM (Nat.pow_pos (n := 3) hMpos)
  refine ⟨N, hKM.trans hMN, ?_⟩
  calc
    C * (tally (denseUnion hblocks) N) ^ 3 ≤ C * M ^ 3 := hmul
    _ < M * M ^ 3 := hlt
    _ = N := by dsimp [N]; ring

/-- Every finite subset of the increasing union is inside one finite Sidon stage. -/
lemma denseUnion_isSidon (hblocks : QuadraticSidonBlocks) : IsSidon (denseUnion hblocks) := by
  intro a ha b hb c hc d hd heq
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k, hck⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l, hdl⟩ := Set.mem_iUnion.mp hd
  let r := i + j + k + l
  have hia : a ∈ (stages hblocks r).block := stages_mono hblocks (by dsimp [r]; omega) hai
  have hjb : b ∈ (stages hblocks r).block := stages_mono hblocks (by dsimp [r]; omega) hbj
  have hkc : c ∈ (stages hblocks r).block := stages_mono hblocks (by dsimp [r]; omega) hck
  have hld : d ∈ (stages hblocks r).block := stages_mono hblocks (by dsimp [r]; omega) hdl
  exact (stages hblocks r).sidon a hia b hjb c hkc d hld heq

lemma stage_card_le_tally (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    (stages hblocks n).block.card ≤ tally (denseUnion hblocks) (stages hblocks n).bound := by
  have hsub : ((stages hblocks n).block : Set ℕ) ⊆
      Set.Icc 1 (stages hblocks n).bound ∩ denseUnion hblocks := by
    intro a ha
    exact ⟨by simpa only [Set.mem_Icc, Finset.mem_Icc] using
      (stages hblocks n).interval ha, stage_subset_denseUnion hblocks n ha⟩
  have hcard := Set.ncard_le_ncard hsub (counted_finite (denseUnion hblocks) _)
  simpa only [Set.ncard_coe_finset, tally] using hcard

lemma denseUnion_dense_scale (hblocks : QuadraticSidonBlocks) (n : ℕ) :
    (stages hblocks n).bound ≤
      80 * (tally (denseUnion hblocks) (stages hblocks n).bound) ^ 2 := by
  exact (stages hblocks n).dense.trans <|
    Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left (stage_card_le_tally hblocks n) 2)

lemma denseUnion_dense_often (hblocks : QuadraticSidonBlocks) :
    ∀ K : ℕ, ∃ N ≥ K, N ≤ 80 * (tally (denseUnion hblocks) N) ^ 2 := by
  intro K
  exact ⟨(stages hblocks K).bound, stages_bound_ge_index hblocks K,
    denseUnion_dense_scale hblocks K⟩

lemma denseUnion_infinite (hblocks : QuadraticSidonBlocks) : (denseUnion hblocks).Infinite := by
  intro hfinite
  let A := denseUnion hblocks
  obtain ⟨N, hN, hdense⟩ := denseUnion_dense_often hblocks (80 * A.ncard ^ 2 + 1)
  have hdense' : N ≤ 80 * (tally A N) ^ 2 := hdense
  have hcard : tally A N ≤ A.ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hfinite
  have hpower := Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left hcard 2)
  omega

/-- A single infinite Sidon set reaches square-root density at arbitrarily
large scales. This is weaker than a lower bound at every large scale. -/
theorem infinite_sidon_dense_often (hblocks : QuadraticSidonBlocks) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ K : ℕ, ∃ N ≥ K, N ≤ 80 * (tally A N) ^ 2 :=
  ⟨denseUnion hblocks, denseUnion_infinite hblocks,
    denseUnion_isSidon hblocks, denseUnion_dense_often hblocks⟩

/-- Deep cubic gaps force failure of the ordinary real cube-root lower bound. -/
lemma deep_gaps_not_powerBound {A : Set ℕ}
    (hgap : ∀ C K : ℕ, ∃ N ≥ K, C * (tally A N) ^ 3 < N) :
    ¬ powerBound A (1 / 6) := by
  intro h
  obtain ⟨c, hc, N₀, hbound⟩ := (powerBound_iff A (1 / 6)).1 h
  obtain ⟨C, hC⟩ := exists_nat_gt ((c⁻¹) ^ 3)
  obtain ⟨N, hN, hgapN⟩ := hgap C N₀
  have hr := hbound N hN
  have hexp : (1 : ℝ) / 2 - 1 / 6 = 1 / 3 := by norm_num
  rw [hexp] at hr
  have hroot : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ c⁻¹ * (tally A N : ℝ) := by
    have htmp := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hc.le)
    simpa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc)] using htmp
  have hnonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hcube := pow_le_pow_left₀ hnonneg hroot 3
  have hrootcube : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hreal : (N : ℝ) ≤ (c⁻¹) ^ 3 * (tally A N : ℝ) ^ 3 := by
    simpa only [mul_pow, hrootcube] using hcube
  have hcast : (C : ℝ) * (tally A N : ℝ) ^ 3 < (N : ℝ) := by
    exact_mod_cast hgapN
  have hmul : (c⁻¹) ^ 3 * (tally A N : ℝ) ^ 3 ≤
      (C : ℝ) * (tally A N : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (le_of_lt hC) (by positivity)
  exact (not_lt_of_ge (hreal.trans hmul)) hcast

/-- Even a Sidon set with square-root density on an unbounded sequence can
fail the required lower bound for the single exponent `ε = 1/6`. -/
theorem dense_often_not_near_half (hblocks : QuadraticSidonBlocks) :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      (∀ K : ℕ, ∃ N ≥ K, N ≤ 80 * (tally A N) ^ 2) ∧
      ¬ powerBound A (1 / 6) :=
  ⟨denseUnion hblocks, denseUnion_infinite hblocks, denseUnion_isSidon hblocks,
    denseUnion_dense_often hblocks, deep_gaps_not_powerBound (denseUnion_deep_gaps hblocks)⟩

end AgentC
