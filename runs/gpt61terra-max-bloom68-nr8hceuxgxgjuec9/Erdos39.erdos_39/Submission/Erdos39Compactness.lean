import Submission.AgentA_Asymptotics

/-!
A compactness principle for finite Sidon sets with a fixed lower-count envelope.
This is an exact reduction, not a proof that a near-square-root envelope exists.
-/

open Filter Asymptotics
noncomputable section
namespace Erdos39Compact

def windowCount (F : Finset ℕ) (N : ℕ) : ℕ := (Finset.Icc 1 N ∩ F).card

/-- A single lower envelope realizable at every finite horizon is realizable
by one (possibly infinite) Sidon set. -/
theorem sidon_compactness (b : ℕ → ℕ)
    (h : ∀ H, ∃ F : Finset ℕ, IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, b N ≤ windowCount F N) :
    ∃ A : Set ℕ, IsSidon A ∧ ∀ N, b N ≤ (Set.Icc 1 N ∩ A).ncard := by
  classical
  choose F hsid hbound using h
  let u := Filter.hyperfilter ℕ
  let A : Set ℕ := {x | ∀ᶠ H in u, x ∈ F H}
  have hmem (x : ℕ) : ∀ᶠ H in u, (x ∈ F H ↔ x ∈ A) := by
    by_cases hx : x ∈ A
    · filter_upwards [hx] with H hH
      simp [hH, hx]
    · have hnot : ∀ᶠ H in u, x ∉ F H := by
        apply Ultrafilter.eventually_not.mpr
        exact hx
      filter_upwards [hnot] with H hH
      simp [hH, hx]
  refine ⟨A, ?_, ?_⟩
  · intro a ha b hb c hc d hd heq
    have hevent := ha.and (hb.and (hc.and hd))
    obtain ⟨H, hF⟩ := hevent.exists
    exact hsid H a hF.1 b hF.2.1 c hF.2.2.1 d hF.2.2.2 heq
  · intro N
    have hwin : ∀ᶠ H in u, ∀ x ∈ Finset.Icc 1 N, (x ∈ F H ↔ x ∈ A) := by
      exact (eventually_all_finset _).2 fun x _ => hmem x
    have hsize : ∀ᶠ H in u, N ≤ H := Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
    obtain ⟨H, hF, hH⟩ := (hwin.and hsize).exists
    have heq : ((Finset.Icc 1 N ∩ F H : Finset ℕ) : Set ℕ) = Set.Icc 1 N ∩ A := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · rintro ⟨hx, hmemF⟩
        exact ⟨hx, (hF x (Finset.mem_Icc.mpr hx)).mp hmemF⟩
      · rintro ⟨hx, hmemA⟩
        exact ⟨hx, (hF x (Finset.mem_Icc.mpr hx)).mpr hmemA⟩
    have hcard := hbound H N hH
    unfold windowCount at hcard
    rw [← heq, Set.ncard_coe_finset]
    exact hcard

/-- A fixed count envelope is realized at every finite horizon iff it is
realized by one Sidon set.  The finite witnesses need not be nested. -/
theorem finite_envelope_iff (b : ℕ → ℕ) :
    (∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 H ∧ IsSidon (F : Set ℕ) ∧
      ∀ N ≤ H, b N ≤ windowCount F N) ↔
    (∃ A : Set ℕ, IsSidon A ∧ ∀ N, b N ≤ (Set.Icc 1 N ∩ A).ncard) := by
  classical
  constructor
  · intro h
    apply sidon_compactness b
    intro H
    obtain ⟨F, _, hSid, hbound⟩ := h H
    exact ⟨F, hSid, hbound⟩
  · rintro ⟨A, hSid, hbound⟩ H
    have hf : (Set.Icc 1 H ∩ A).Finite :=
      (Set.finite_Icc 1 H).subset Set.inter_subset_left
    refine ⟨hf.toFinset, ?_, ?_, ?_⟩
    · intro x hx
      have hx' := hf.mem_toFinset.mp hx
      exact Finset.mem_Icc.mpr hx'.1
    · apply Set.IsSidon.subset hSid
      rw [hf.coe_toFinset]
      exact Set.inter_subset_right
    · intro N hNH
      have heq : ((Finset.Icc 1 N ∩ hf.toFinset : Finset ℕ) : Set ℕ) =
          Set.Icc 1 N ∩ A := by
        rw [Finset.coe_inter, Finset.coe_Icc, hf.coe_toFinset]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro ⟨hx, _, hA⟩
          exact ⟨hx, hA⟩
        · rintro ⟨hx, hA⟩
          exact ⟨hx, ⟨hx.1, hx.2.trans hNH⟩, hA⟩
      have hn := hbound N
      unfold windowCount
      rw [← Set.ncard_coe_finset (Finset.Icc 1 N ∩ hf.toFinset), heq]
      exact hn

/-- The Erdős 39 assertion is equivalent to a *single* near-square-root
lower envelope that can be realized up to every finite horizon.  The common
envelope is essential: independently chosen finite bounds do not suffice. -/
theorem target_iff_finite_envelope :
    (∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ))) ↔
    (∃ b : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 / 2 - ε) ≤ (b N : ℝ)) ∧
      ∀ H, ∃ F : Finset ℕ, F ⊆ Finset.Icc 1 H ∧ IsSidon (F : Set ℕ) ∧
        ∀ N ≤ H, b N ≤ windowCount F N) := by
  constructor
  · rintro ⟨A, _, hSid, hall⟩
    refine ⟨fun N => (Set.Icc 1 N ∩ A).ncard, ?_, ?_⟩
    · exact (Erdos39AgentA.all_eps_iff_eventual_constant_one A).1 hall
    · exact (finite_envelope_iff _).2 ⟨A, hSid, fun _ => le_rfl⟩
  · rintro ⟨b, hpoint, hfinite⟩
    obtain ⟨A, hSid, hcount⟩ := (finite_envelope_iff b).1 hfinite
    have hpointA : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 / 2 - ε) ≤ Erdos39AgentA.counting A N := by
      intro ε hε
      filter_upwards [hpoint ε hε] with N hN
      apply hN.trans
      change (b N : ℝ) ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ)
      exact_mod_cast hcount N
    have hall := (Erdos39AgentA.all_eps_iff_eventual_constant_one A).2 hpointA
    have hinf : A.Infinite := by
      apply Erdos39AgentA.infinite_of_positive_power_isBigO A (s := (1 : ℝ) / 4) (by norm_num)
      convert hall ((1 : ℝ) / 4) (by norm_num) using 1; norm_num
    exact ⟨A, hinf, hSid, hall⟩

/-- The negation is equivalent to finite-horizon obstructions against every
single near-square-root envelope.  The obstructing horizon may depend on the
envelope. -/
theorem not_target_iff_finite_obstruction :
    (¬ ∃ (A : Set ℕ), A.Infinite ∧ IsSidon A ∧
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          (fun N => (((Set.Icc 1 N) ∩ A).ncard : ℝ))) ↔
    (∀ b : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 / 2 - ε) ≤ (b N : ℝ)) →
      ∃ H, ∀ F : Finset ℕ, F ⊆ Finset.Icc 1 H → IsSidon (F : Set ℕ) →
        ∃ N ≤ H, windowCount F N < b N) := by
  rw [target_iff_finite_envelope]
  push Not
  rfl

end Erdos39Compact
