import Submission.Construction

/-! # Transfer from boxes to van der Waerden numbers

The gap between consecutive tenth powers costs only a constant factor in the
exponent. A coloring on the larger box restricts to the appropriate guarantee
interval. We use a strictly larger exponential base in that last restriction to
include the right endpoint without a change of indexing.
-/

open Nat Filter

namespace E138

/-- Positive-difference APs described without the set/cardinality wrapper. -/
private def ExplicitAP {M : Set ℕ} {κ : Type} (χ : M → κ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∃ c : κ, ∀ i : Fin k,
    ∃ x : M, x.val = a + (i : ℕ) * d ∧ χ x = c

private lemma to_wrapped {M : Set ℕ} {κ : Type} [Finite κ] {χ : M → κ} {k : ℕ}
    (h : ExplicitAP χ k) : ContainsMonoAPofLength χ k := by
  obtain ⟨a, d, hd, c, hc⟩ := h
  choose f hval hcol using hc
  let g : Fin k → ℕ := fun i => a + (i : ℕ) * d
  have hf : Function.Injective g := fun i j he => Fin.ext <|
    Nat.eq_of_mul_eq_mul_right hd <| Nat.add_left_cancel he
  have hI : (Subtype.val '' Set.range f : Set ℕ) = Set.range g := by
    rw [← Set.range_comp']; simp only [hval, g]
  refine ⟨c, Set.range f, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [hI, ← ENat.card_congr (Equiv.ofInjective g hf), ENat.card_eq_coe_fintype_card]; simp
  · rw [hI]; ext x; constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simp [g]⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, by simp [g]⟩
  · rintro _ ⟨i, rfl⟩; exact hcol i

private lemma from_wrapped {M : Set ℕ} {κ : Type} [Finite κ] {χ : M → κ} {k : ℕ}
    (hk : 1 < k) (h : ContainsMonoAPofLength χ k) : ExplicitAP χ k := by
  obtain ⟨c, A, ⟨a, d, hcard, hset⟩, hmono⟩ := h
  have hd : 0 < d := by
    by_contra! hz
    have hd0 : d = 0 := by omega
    have hsub : (Subtype.val '' A : Set ℕ) ⊆ {a} := by
      rw [hset]; rintro x ⟨n, _, rfl⟩; simp [hd0]
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_singleton, ← ENat.card_coe_set_eq, hcard] at hle
    have hl : k ≤ 1 := by exact_mod_cast hle
    omega
  refine ⟨a, d, hd, c, fun i => ?_⟩
  have hmem : a + (i : ℕ)*d ∈ Subtype.val '' A := by
    rw [hset]; exact ⟨i, by exact_mod_cast i.isLt, by simp⟩
  obtain ⟨x, hx, he⟩ := hmem
  exact ⟨x, he, hmono x hx⟩

/-- Finite van der Waerden, obtained by summing the coordinates of a combinatorial line. -/
theorem guarantees_nonempty (r k : ℕ) :
    ({N : ℕ | ∀ χ : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength χ k} : Set ℕ).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  refine ⟨N, fun χ => ?_⟩
  let evalVec (v : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ i, (v i).val, by
    apply Finset.mem_Icc.mpr
    refine ⟨by omega, Nat.add_le_add_left ?_ 1⟩
    exact Finset.sum_le_card_nsmul Finset.univ (fun i => (v i).val) k (fun i _ => (v i).isLt.le) |>.trans_eq (by simp)⟩
  obtain ⟨l, c, hc⟩ := hι (fun v => χ (evalVec v))
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let b := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨l.proper.choose, by simp [s, l.proper.choose_spec]⟩
  apply to_wrapped
  refine ⟨1 + b, s.card, hpos, c, fun x => ⟨evalVec (l x), ?_, hc x⟩⟩
  have hvar : (∑ i ∈ s, (l x i : ℕ)) = s.card * (x : ℕ) := by
    rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i hi
    rw [l.apply_none x i ((Finset.mem_filter.mp hi).2)]
  have hconst : (∑ i ∈ sᶜ, (l x i : ℕ)) = b := by
    apply Finset.sum_congr rfl
    intro i hi
    have hp : l.idxFun i ≠ none := by simpa [s] using hi
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hp
    simp [← hy]
  change 1 + ∑ i, (l x i : ℕ) = _
  rw [← Finset.sum_add_sum_compl s, hvar, hconst, Nat.mul_comm]
  omega

private lemma box_restrict {k k' N N' : ℕ} (hk : k ≤ k') (hN : N' ≤ N)
    (h : BoxColor k N) : BoxColor k' N' := by
  obtain ⟨χ, hχ⟩ := h
  refine ⟨χ, fun a d hd hfit c => ?_⟩
  obtain ⟨i, hi⟩ := hχ a d hd (fun i => (hfit (Fin.castLE hk i)).trans_le hN) c
  exact ⟨Fin.castLE hk i, hi⟩

/-- Every integer base is achieved eventually at *all* lengths. -/
theorem eventually_boxes (B : ℕ) : ∀ᶠ k : ℕ in atTop, BoxColor k (B^k) := by
  let A := (B+1)*2^10
  obtain ⟨K,hK⟩ := eventually_atTop.1 (superexp_boxes A (by dsimp [A]; positivity))
  filter_upwards [eventually_ge_atTop ((K+1)^10)] with k hk
  let n := Nat.nthRoot 10 k
  have hn : K+1 ≤ n := (Nat.le_nthRoot_iff (by decide)).mpr hk
  have hk₁ : n^10 ≤ k := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
  have hk₂ : k < (n+1)^10 := (Nat.nthRoot_lt_iff (by decide)).mp (Nat.lt_succ_self n)
  have hgap : k ≤ 2^10*n^10 := calc
    _ ≤ (n+1)^10 := hk₂.le
    _ ≤ (2*n)^10 := Nat.pow_le_pow_left (by omega) _
    _ = _ := mul_pow ..
  apply box_restrict hk₁ _ (hK n (by omega))
  calc
    B^k ≤ (2^(B+1))^k := Nat.pow_le_pow_left (le_trans (Nat.le_succ _) (Nat.lt_two_pow_self.le)) _
    _ = 2^((B+1)*k) := (pow_mul ..).symm
    _ ≤ 2^(A*n^10) := Nat.pow_le_pow_right (by decide) (by
      dsimp [A]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hgap)

/-- It suffices for `u` to give any guaranteed interval at every length `k`. -/
theorem root_growth (u : ℕ → ℕ)
    (guarantee : ∀ k, ∀ coloring : Finset.Icc 1 (u k) → Fin 2, ContainsMonoAPofLength coloring k) :
    Tendsto (fun k : ℕ => (u k : ℝ)^(1/(k : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro x
  obtain ⟨B,hB⟩ := exists_nat_ge x
  apply eventually_atTop.1
  filter_upwards [eventually_boxes (B+1), eventually_gt_atTop 1] with k hbox hk
  have hlt : B^k < u k := by
    by_contra! hle
    obtain ⟨χ,hχ⟩ := hbox
    let color (z : Finset.Icc 1 (u k)) := finTwoEquiv.symm (χ z.val)
    obtain ⟨a,d,hd,c,hm⟩ := from_wrapped hk (guarantee k color)
    have hfit (i : Fin k) : a+i.val*d < (B+1)^k := by
      obtain ⟨z,hz,_⟩ := hm i
      rw [← hz]
      exact ((Finset.mem_Icc.mp z.property).2.trans hle).trans_lt
        (Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega))
    obtain ⟨i,hi⟩ := hχ a d hd hfit (!(finTwoEquiv c))
    obtain ⟨z,hz,hc⟩ := hm i
    have hh : χ z.val = finTwoEquiv c := finTwoEquiv.symm_apply_eq.mp hc
    rw [← hz, hh] at hi
    cases h : finTwoEquiv c <;> simp [h] at hi
  apply hB.trans (le_of_lt _)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity), Real.rpow_natCast]
  exact_mod_cast hlt

end E138
