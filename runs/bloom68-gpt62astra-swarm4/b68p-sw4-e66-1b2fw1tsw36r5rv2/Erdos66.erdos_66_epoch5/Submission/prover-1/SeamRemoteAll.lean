import Submission.SeamUniform
import Mathlib.Analysis.PSeries

/-! Uncompressed, all-integer far-stage tails. One may flag a few heavy neighbors per vertex.
In the application, fixing the larger endpoint's bottom gives at most one very small partner. -/
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators unitInterval
noncomputable section
namespace Erdos66.Seam
variable {V E : Type*} [DecidableEq V]

/-- Ordered edge multiplicity bound `W`. At each vertex, up to `H` designated neighbors can
be completely arbitrary; only the remaining *distinct* neighbors incur a `K`-star tail cost. -/
theorem remote_free_upper (p : V → I) (l r : E → V) (q : Finset E) (free : V → Finset V)
    (W H K L : ℕ) (hW : ∀ a b, parallelCount l r q a b ≤ W)
    (hH : ∀ v ∈ q.biUnion (endsOf l r), (free v).card ≤ H) :
    (law p).real {ω | ((2*(2*W*(H+K))+1)*L) ≤ (kept (endsOf l r) q ω).card} ≤
      (mass p (endsOf l r) q)^L + ∑ v ∈ q.biUnion (endsOf l r),
        (∑ w ∈ nbrs l r q v \ free v, (p w : ℝ))^K := by
  classical
  let s := endsOf l r
  let B := q.biUnion s
  let T := fun v ↦ nbrs l r q v \ free v
  let S := fun v ↦ {ω : V→Bool | K ≤ ((T v).filter (fun w ↦ ω w = true)).card}
  let X := {ω : V→Bool | ((2*(2*W*(H+K))+1)*L) ≤ (kept s q ω).card}
  have hsub : X ⊆ witnesses s q L ∪ ⋃ v ∈ B, S v := by
    intro ω hx
    by_cases hstar : ω ∈ ⋃ v ∈ B, S v
    · exact Or.inr hstar
    left
    apply witnesses_of_many s q (kept s q ω) (2*W*(H+K)) L ω (fun _ he ↦ (mem_kept.mp he).1)
      (fun _ he ↦ (mem_kept.mp he).2) (fun e _ ↦ ?_) (fun v ↦ ?_) hx
    · dsimp [s, endsOf]; exact card_insert_le .. |>.trans (by simp)
    · by_cases hv : v ∈ B
      · have hn : ω ∉ S v := fun h ↦ hstar (Set.mem_iUnion₂.mpr ⟨_,hv,h⟩)
        change ¬ K ≤ ((T v).filter (fun w ↦ ω w = true)).card at hn
        have hsub' : (nbrs l r q v).filter (fun w ↦ ω w = true) ⊆
            free v ∪ (T v).filter (fun w ↦ ω w = true) := by
          intro w hw; by_cases h : w ∈ free v
          · exact mem_union_left _ h
          · obtain ⟨ht,hω⟩ := mem_filter.mp hw
            exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,h⟩,hω⟩)
        exact (kept_degree l r q ω v W hW).trans (Nat.mul_le_mul_left _
          ((Finset.card_le_card hsub').trans (Finset.card_union_le .. |>.trans
            (Nat.add_le_add (hH v hv) (Nat.le_of_lt (lt_of_not_ge hn))))))
      · have hz : (kept s q ω).filter (fun e ↦ v ∈ s e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he,hve⟩ := mem_filter.mp he
          exact hv (mem_biUnion.mpr ⟨e,(mem_kept.mp he).1,hve⟩)
        rw [hz]; simp
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top (law p) _)
    _ ≤ _ := measureReal_union_le ..
    _ ≤ (mass p s q)^L + ∑ v ∈ B, (law p).real (S v) :=
      add_le_add (witnesses_upper p s q L) (measureReal_biUnion_finset_le ..)
    _ ≤ _ := add_le_add_right (sum_le_sum fun v _ ↦ neighbor_upper p (T v) K) _

/-- A prescribed `K`th power of an inverse-magnitude gain. -/
lemma gain_pow (n K a : ℕ) (hK : 0 < K) :
    (Real.exp (-(a : ℝ)*Real.log ((n:ℝ)+1)/(K:ℝ)))^K = 1 / ((n:ℝ)+1)^a := by
  rw [← Real.exp_nat_mul]
  have hk : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [show (K:ℝ)*(-(a:ℝ)*Real.log ((n:ℝ)+1)/(K:ℝ)) = -((a:ℝ)*Real.log ((n:ℝ)+1)) by
    field_simp]
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity),one_div]

/-- Full integer entropy is affordable: `K=K(n)` may grow arbitrarily slowly and the
active geometric gain is `exp(-4 log(n+1)/K)`. One assignment works for all sufficiently
large actual targets, with no relation among their graphs required. -/
theorem ae_remote_free (p : V → I) (l r : ℕ → E → V) (q : ℕ → Finset E)
    (free : ℕ → V → Finset V) (W H K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, 0 < K n)
    (hW : ∀ᶠ n in atTop, ∀ a b, parallelCount (l n) (r n) (q n) a b ≤ W n)
    (hH : ∀ᶠ n in atTop, ∀ v ∈ (q n).biUnion (endsOf (l n) (r n)), (free n v).card ≤ H n)
    (hB : ∀ᶠ n in atTop, ((q n).biUnion (endsOf (l n) (r n))).card ≤ 2*(n+1))
    (hM : ∀ᶠ n in atTop, mass p (endsOf (l n) (r n)) (q n) ≤
      Real.exp (-4*Real.log ((n:ℝ)+1)/(K n:ℝ)))
    (hN : ∀ᶠ n in atTop, ∀ v ∈ (q n).biUnion (endsOf (l n) (r n)),
      (∑ w ∈ nbrs (l n) (r n) (q n) v \ free n v, (p w:ℝ)) ≤
        Real.exp (-4*Real.log ((n:ℝ)+1)/(K n:ℝ))) :
    ∀ᵐ ω ∂law p, ∀ᶠ n in atTop, (kept (endsOf (l n) (r n)) (q n) ω).card <
      (2*(2*W n*(H n+K n))+1)*(K n) := by
  classical
  let X := fun n ↦ {ω : V → Bool | (2*(2*W n*(H n+K n))+1)*(K n) ≤
    (kept (endsOf (l n) (r n)) (q n) ω).card}
  have hs0 : Summable (fun n : ℕ ↦ 1 / ((n:ℝ)+1)^3) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)))
  have hs : Summable (fun n : ℕ ↦ (law p).real (X n)) := by
    refine (hs0.mul_left 3).of_norm_bounded_eventually_nat ?_
    filter_upwards [hK,hW,hH,hB,hM,hN] with n hk hw hh hb hm hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    let S := endsOf (l n) (r n)
    let B := (q n).biUnion S
    let z := 1/((n:ℝ)+1)^4
    have hp : (Real.exp (-4*Real.log ((n:ℝ)+1)/(K n:ℝ)))^(K n) = z := gain_pow n (K n) 4 hk
    have hb' : (B.card:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast hb
    calc
      _ ≤ (mass p S (q n))^(K n) + ∑ v ∈ B,
          (∑ w ∈ nbrs (l n) (r n) (q n) v \ free n v, (p w : ℝ))^(K n) :=
        remote_free_upper p (l n) (r n) (q n) (free n) (W n) (H n) (K n) (K n) hw hh
      _ ≤ z + ∑ _v ∈ B, z := by
        refine add_le_add ((pow_le_pow_left₀ (mass_nonneg ..) hm _).trans_eq hp) (sum_le_sum fun v hv ↦ ?_)
        exact (pow_le_pow_left₀ (sum_nonneg (fun w _ ↦ (p w).2.1)) (hn v hv) _).trans_eq hp
      _ ≤ z + (2*((n:ℝ)+1))*z := by
        rw [sum_const, nsmul_eq_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right hb' (by dsimp [z]; positivity)) _
      _ ≤ _ := by
        dsimp [z]; field_simp; nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hx := hs.tsum_ofReal_ne_top
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (law p) _)] at hx
  filter_upwards [ae_eventually_notMem hx] with ω hω
  simpa only [X, mem_ofPred_eq, not_le] using hω
end Erdos66.Seam
