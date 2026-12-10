import FormalConjecturesUtil

/-! The endpoint exponent via matchings. -/

open Filter SimpleGraph Finset
open scoped BigOperators

namespace Erdos571

private abbrev tripod := starGraph (0 : Fin 3)

private def consecutiveMatching (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val / 2 = y.val / 2 ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private instance (n : ℕ) : DecidableRel (consecutiveMatching n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _ ∧ _ ≠ _))

private theorem avoid_tripod (n : ℕ) : tripod.Free (consecutiveMatching n) := by
  rintro ⟨f⟩
  have h01 : tripod.Adj 0 1 := by decide
  have h02 : tripod.Adj 0 2 := by decide
  have e₁ := f.toHom.map_rel' h01
  have e₂ := f.toHom.map_rel' h02
  change (f 0).val / 2 = (f 1).val / 2 ∧ f 0 ≠ f 1 at e₁
  change (f 0).val / 2 = (f 2).val / 2 ∧ f 0 ≠ f 2 at e₂
  have h12 : f 1 ≠ f 2 := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (f.injective h)
  simp only [ne_eq, ← Fin.val_inj] at e₁ e₂ h12
  omega

private theorem matching_large (n : ℕ) : n / 2 ≤ (consecutiveMatching n).edgeFinset.card := by
  classical
  let a : Fin (n/2) → Fin n := fun i ↦ ⟨2*i, by omega⟩
  let b : Fin (n/2) → Fin n := fun i ↦ ⟨2*i+1, by omega⟩
  let f : Fin (n/2) → (consecutiveMatching n).edgeSet := fun i ↦ ⟨s(a i,b i), by
    rw [SimpleGraph.mem_edgeSet]
    change 2*i.val/2 = (2*i.val+1)/2 ∧ a i ≠ b i
    refine ⟨by omega, fun h ↦ ?_⟩
    have hh : 2*i.val = 2*i.val+1 := congrArg Fin.val h
    omega⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' := congrArg Subtype.val h
    change s(a i,b i) = s(a j,b j) at h'
    rw [Sym2.eq_iff] at h'
    simp only [← Fin.val_inj, a, b] at h'
    apply Fin.ext
    omega
  simpa only [Fintype.card_fin, SimpleGraph.card_edgeSet] using Fintype.card_le_of_injective f hf

private theorem matching_upper (n : ℕ) : extremalNumber n tripod ≤ n / 2 := by
  classical
  nth_rewrite 1 [← Fintype.card_fin n]
  rw [extremalNumber_le_iff]
  intro G _ hfree
  have small (v : Fin n) : G.degree v ≤ 1 := by
    by_contra! hv
    rw [← G.card_neighborFinset_eq_degree v] at hv
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hv
    rw [G.mem_neighborFinset] at hx hy
    have hvx := hx.ne
    have hvy := hy.ne
    let f : Fin 3 → Fin n := ![v,x,y]
    have hf : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f]
    exact hfree ⟨⟨⟨f, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, tripod, adj_comm]⟩, hf⟩⟩
  have hs : (∑ v, G.degree v) ≤ ∑ (_v : Fin n), 1 := sum_le_sum fun v _ ↦ small v
  simp only [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hs
  omega

/-- Excluding the star with two edges leaves exactly matchings. -/
theorem endpoint_exact (n : ℕ) : extremalNumber n (starGraph (0 : Fin 3)) = n / 2 := by
  refine le_antisymm (matching_upper n) ((matching_large n).trans ?_)
  simpa using card_edgeFinset_le_extremalNumber (avoid_tripod n)

/-- The endpoint exponent is realized by the two-edge star. -/
theorem endpoint_one : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  refine ⟨3, tripod, (isTree_starGraph _).isBipartite, ?_⟩
  simp only [Rat.cast_one, Real.rpow_one]
  constructor
  · apply Asymptotics.IsBigO.of_bound (1 : ℝ)
    filter_upwards with n
    simp only [tripod, endpoint_exact, Real.norm_natCast, one_mul]
    exact_mod_cast Nat.div_le_self n 2
  · apply Asymptotics.IsBigO.of_bound (3 : ℝ)
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [tripod, endpoint_exact, Real.norm_natCast]
    exact_mod_cast (show n ≤ 3 * (n/2) by omega)

end Erdos571
