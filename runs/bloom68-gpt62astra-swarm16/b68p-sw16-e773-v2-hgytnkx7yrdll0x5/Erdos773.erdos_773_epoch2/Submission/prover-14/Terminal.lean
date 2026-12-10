import Submission.Interfaces

/-! Transfer from a bounded inverse and the structured model to actual positive roots. -/
namespace Erdos773.Terminal
open Filter Clip DenseRoots
noncomputable section

private theorem bound_vec {n : ℕ} {a b c d : Word n} (ha : ∀ x, |a x| ≤ 1)
    (hb : ∀ x, |b x| ≤ 1) (hc : ∀ x, |c x| ≤ 1) (hd : ∀ x, |d x| ≤ 1) :
    ∀ i : Fin 4, ∀ x, |(![a,b,c,d] i) x| ≤ 1 := by
  intro i x
  fin_cases i
  · exact ha x
  · exact hb x
  · exact hc x
  · exact hd x

private theorem test_atomMean {n : ℕ} {u v : ℝ} {f : Word n}
    (ht : Tests Finset.univ (uniformWeight n) (terminalAtoms n) u f) (h : u ≤ v) :
    ∀ a b c : ℝ, |atomMean f a b c| ≤ v := by
  intro a b c
  rw [← inner_uniform_atom]
  exact (ht _ ⟨a,b,c,rfl⟩).trans h

private theorem paired_input {n : ℕ} {Q : FourForm (Fin n)} {K S B u : ℝ}
    (hm : MarginalsAt Q K) (hi : RuleAt Q S B) (hu : u ≤ 1/B)
    (f : Word n) (hf : ∀ x, |f x| ≤ 1) :
    PairBound (oddPair Q f) Finset.univ (uniformWeight n) (terminalAtoms n) K (1/S) u ∧
    PairBound (evenPair Q f) Finset.univ (uniformWeight n) (terminalAtoms n) K (1/S) u := by
  constructor
  · refine ⟨fun a b => (hm f hf a b).1, ?_⟩
    intro a b ha hb ht
    have H := test_atomMean ht hu
    exact ⟨hi ![a,f,f,b] (bound_vec ha hf hf hb) 0 H,
      hi ![b,f,f,a] (bound_vec hb hf hf ha) 3 H⟩
  · refine ⟨fun a b => (hm f hf a b).2, ?_⟩
    intro a b ha hb ht
    have H := test_atomMean ht hu
    exact ⟨hi ![f,a,b,f] (bound_vec hf ha hb hf) 1 H,
      hi ![f,b,a,f] (bound_vec hf hb ha hf) 2 H⟩

private theorem norm_err (K S T : ℝ) : errBound K (1 / S) T = slowBudgetErr K S T := by
  unfold errBound slowBudgetErr
  ring

/-- Pointwise contradiction. The same model lists used in the upper error estimate
must enter the structural lower comparison. All inputs in `RuleAt` are bounded by 1. -/
theorem model_contradiction {n : ℕ} (hn : 0 < n) (Q : FourForm (Fin n)) (f : Word n)
    (hf₀ : ∀ x, 0 ≤ f x) (hf : ∀ x, |f x| ≤ 1) {C A K T₁ T₂ D₁ D₂ S₁ S₂ B₁ B₂ : ℝ}
    (hA : 0 < A) (hK : 0 ≤ K) (hT₁ : 1 ≤ T₁) (hT₂ : 1 ≤ T₂) (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hmean : atomMean f 0 0 0 = 1 / A) (h0 : Q f f f f = 0)
    (hm : MarginalsAt Q K) (hi₁ : RuleAt Q S₁ B₁) (hi₂ : RuleAt Q S₂ B₂)
    (hu₁ : 1 / (D₁*T₁) ≤ 1/B₁) (hu₂ : 1 / (D₂*T₂) ≤ 1/B₂)
    (hm₁ : 1 / D₁ + 1/(2*T₁) ≤ 1/(100*A)) (hm₂ : 1 / D₂ + 1/(2*T₂) ≤ 1/(100*A))
    (herr : slowBudgetErr K S₁ T₁ + slowBudgetErr K S₂ T₂ * D₁^2 < 1/(C*A^4))
    (hp : ∀ l m : Model n, coeffMass l ≤ max D₁ D₂ → coeffMass m ≤ max D₁ D₂ →
      ((n:ℝ)/A)^2 ≤ parityScore (synthesis l) (synthesis m) →
      1/(C*A^4) ≤ Q (synthesis l) (synthesis m) (synthesis l) (synthesis m)) : False := by
  rw [← div_div] at hu₁ hu₂
  obtain ⟨l,m,hl,hm',hcl,hcm,herr'⟩ := two_stage_atom_models Q f (fun x _ => uniformWeight_nonneg n x)
    (sum_uniformWeight hn) hK hT₁ hT₂ (one_div_pos.mpr hD₁) (one_div_pos.mpr hD₂)
    hf terminalAtoms_bounded (paired_input hm hi₁ hu₁ f hf).1
    (fun a ha => (paired_input hm hi₂ hu₂ a ha).2)
  have hL := (terminal_correlation_iff ..).mp hcl
  have hM := (terminal_correlation_iff ..).mp hcm
  have hs := parityScore_lower hn f (synthesis l) (synthesis m) hf₀ A hA hmean
    (fun a b c => (hL a b c).trans hm₁) (fun a b c => (hM a b c).trans hm₂)
  simp only [one_div_div, div_one] at hl hm'
  have hlo := hp l m (hl.trans (le_max_left ..)) (hm'.trans (le_max_right ..)) hs
  rw [h0,zero_sub,abs_neg,norm_err,norm_err,div_pow,one_pow,div_div_eq_mul_div,div_one] at herr'
  exact (not_lt_of_ge hlo) ((le_abs_self _).trans_lt (herr'.trans_lt herr))

/-- End of the argument, phrased without using the positive conjecture as a theorem.
In particular, the choice of roots and of budgets is made *after* receiving `h`. -/
theorem reduction {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (Q : Forms N)
    (hi : Inverse Q) (hm : Marginals Q) (hp : StructuredPositive Q) (hz : CleanZero Q) : ¬ Target := by
  intro h
  obtain ⟨R,hR⟩ := exists_dense_roots h N hN
  let A := fun k => 1 / α N R k
  have hA : Slow N A := by
    refine ⟨?_,hR.eventually_recip_le⟩
    filter_upwards [hR.eventually_pos_le_one] with k hk
    exact (one_le_div hk.1).2 hk.2
  obtain ⟨K,hK,hm'⟩ := hm
  obtain ⟨C,hC,hpos⟩ := hp
  obtain ⟨T₁,T₂,D₁,D₂,S₁,S₂,B₁,B₂,hT₁,hT₂,hD₁,hD₂,_,_,_,_,hr₁,hr₂,hb⟩ :=
    exists_slow_budget_two_stage hN hK hA hC
      (fun S B => ∀ᶠ k : ℕ in atTop, RuleAt (Q k) (S k) (B k)) hi
  have he : ∀ᶠ _k : ℕ in atTop, False := by
    filter_upwards [hm', hr₁, hr₂, hb, hz R hR, hN.eventually_gt_atTop 0, hT₁.one_le,
      hT₂.one_le, hD₁.pos, hD₂.pos, hA.pos, hK.pos, hpos A _ hA (hD₁.max hD₂)]
      with k hm hr₁ hr₂ hb hz hn ht₁ ht₂ hd₁ hd₂ ha hk hp
    obtain ⟨hu₁,hu₂,hm₁,hm₂,herr⟩ := hb
    have hmean : atomMean (f N R k) 0 0 0 = 1 / A k := by
      simp [atomMean, DenseRoots.f, sum_indicator (hR.subset k), A, DenseRoots.density]
    have hnn : ∀ x, 0 ≤ f N R k x := by intro x; simp [DenseRoots.f,indicator]; positivity
    exact model_contradiction hn (Q k) (f N R k) hnn (abs_indicator_le_one (R k)) ha hk.le
      ht₁ ht₂ hd₁ hd₂ hmean hz hm hr₁ hr₂ hu₁ hu₂ hm₁ hm₂ herr hp
  exact he.exists.elim fun _ h => h

end
end Erdos773.Terminal
