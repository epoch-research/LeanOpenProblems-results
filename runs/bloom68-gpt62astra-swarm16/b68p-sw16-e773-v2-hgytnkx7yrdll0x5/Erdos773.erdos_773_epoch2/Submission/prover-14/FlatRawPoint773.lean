import Submission.FrameWindowPhysical
import Submission.RawOfCRT773
import Submission.FlatBudgetFit773
import Submission.HalfLawF118773

/-! # Four physical words to ordinary peaks on the original ordered row law

The first moment uses physical slots `0,1,2,3`, with their actual box denominators. Only the
three squared tails are tested in half coordinates. Deleting zero and selecting the retained
triples are both restrictions: neither operation divides a surviving atom by the surviving mass.
-/
namespace Erdos773.FlatRawPoint
open Finset MiddleInput TriCRT FrameWindowPhysical HalfLaw MatchBudgetLaw
noncomputable section
set_option exponentiation.threshold 1024

abbrev lagSet (H : ℕ) (_ : Pair) := (FrameWindow.lags H).erase 0
abbrev kernel (H : ℕ) (_ : Pair) := FrameWindow.lagWeight H
abbrev rowProb (J : ℕ) (_ : Pair) : ℝ := 1/(J:ℝ)^2

/-- The scale hypotheses are on the three minors of the actual frame, before retention. -/
abbrev MinorFit (M : ℕ) (U : Finset Pair) (K : ℝ) : Prop :=
  ∀ x ∈ ofPairs U (lagSet (M^998)), ∀ t ∈ ({(originalFrame x).row.a, (originalFrame x).row.b,
    (originalFrame x).row.c} : Finset ℕ), (M:ℝ)^2 ≤ K*t ∧ (t:ℝ) ≤ K*(M:ℝ)^2

theorem inBox_of_mem {M H : ℕ} {U : Finset Pair} (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M))
    {x : Triple} (hx : x ∈ ofPairs U (lagSet H)) : InBox M H x := by
  obtain ⟨b,hb,z,hz,rfl⟩ := mem_ofPairs.mp hx
  obtain ⟨hb₁,hb₂⟩ := mem_product.mp (hU hb)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb₁
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hb₂
  change (M:ℤ) ≤ (b.1:ℤ) ∧ (b.1:ℤ) ≤ 2*M ∧ (M:ℤ) ≤ (b.2:ℤ) ∧ (b.2:ℤ) ≤ 2*M ∧ |z| ≤ H
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃, by exact_mod_cast h₄,
    abs_le.mpr (mem_Icc.mp (mem_erase.mp hz).2)⟩

/-- `M² H = N`: one row cap and one geometric lag cap suffice, without conditioning. -/
theorem atom_cap_pow {M : ℕ} {U : Finset Pair} (p : Pair → ℝ) {K : ℝ} (hm : 0 < M)
    (hK : 1 ≤ K) (hcap : ∀ b ∈ U, p b ≤ K/(M:ℝ)^2) {x : Triple}
    (hx : x ∈ ofPairs U (lagSet (M^998))) : weight p (kernel (M^998)) x ≤ K^2/(M^1000 : ℕ) := by
  obtain ⟨b,hb,z,_,rfl⟩ := mem_ofPairs.mp hx
  change p b * FrameWindow.lagWeight (M^998) z ≤ _
  have hK0 := zero_le_one.trans hK
  have hmul : (M:ℝ)^2*((M^998:ℕ):ℝ) = (M^1000:ℕ) := by simp only [Nat.cast_pow, ← pow_add]
  calc
    _ ≤ (K/(M:ℝ)^2) * (1/((M^998:ℕ):ℝ)) :=
      mul_le_mul (hcap b hb) (FrameWindow.lagWeight_le (pow_pos hm _) z)
        (FrameWindow.lagWeight_nonneg _ _) (by positivity)
    _ = K/(M^1000:ℕ) := by rw [div_mul_div_comm, mul_one, hmul]
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa [sq] using le_mul_of_one_le_left hK0 hK)
      (Nat.cast_nonneg _)

private theorem scale_room {M : ℕ} {K : ℝ} (hm : 2 ≤ M) (hK : 1 ≤ K) (hk : K ≤ M) :
    (K*(M:ℝ)^2)^2 ≤ (M^1000 : ℕ) := by
  have hK0 := zero_le_one.trans hK
  calc
    _ ≤ ((M:ℝ)*(M:ℝ)^2)^2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
    _ = (M:ℝ)^6 := by ring
    _ ≤ (M:ℝ)^1000 := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M by omega)) (by decide)
    _ = _ := (Nat.cast_pow ..).symm

/-- With arbitrary four bounded words and short amplitudes dominated by `p`, return the actual
bin and branch, the original joint mass, and the two ordinary derivative sums. The killed partner
is `e`; the moving words in the flat count are `(g,f,h)`, hence the surviving pair is `(f,h)`.
-/
theorem retained_pow {M : ℕ} (hm : 2 ≤ M) (U : Finset Pair) (p : Pair → ℝ) (c : Pair → ℂ)
    (f g h e : BoundedWord (M^1000)) (K C r d : ℝ) (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M))
    (hgood : PairGood U) (hc : ∀ b ∈ U, ‖c b‖ ≤ p b) (hsub : ∑ b ∈ U, p b ≤ 1)
    (hK : 1 ≤ K) (hk : K ≤ M) (hminor : MinorFit M U K) (hd : 1 ≤ d)
    (hW : 1 ≤ FlatBudgetFit.W (M^1000)) (hH : 25*FlatBudgetFit.invRho (M^1000) d ≤ (M^998:ℕ))
    (hC : (27*K^4)^3 ≤ C) (hr : 10*C ≤ r*(1/FlatBudgetFit.invRho (M^1000) d))
    (hδ : 1/d ≤ ‖∑ b ∈ U, c b * rowMean M (M^1000) b f.val g.val h.val e.val‖)
    (ht : Tails (halfRows U (lagSet (M^998))) (halfWeight p (kernel (M^998))) primitiveFrame
      (M^1000) K g f h (1/r^160) (C*(1/r^160 + 1/r^140))) :
    ∃ R ⊆ ofPairs U (lagSet (M^998)), 1/r^3 ≤ ∑ x ∈ R, joint p (M^998) x ∧
      (∀ x ∈ R, (1/FlatBudgetFit.invRho (M^1000) d)/2 ≤
        ‖(originalFrame x).flatCount (M^1000) ((M:ℝ)^2) (a x) g f h‖) ∧
      ∃ (s : (x : Triple) → ZMod ((originalFrame x).row.B₀ (K*(M^1000:ℕ))))
        (j : (x : Triple) → ZMod (originalFrame x).row.Q),
        Raw R (M^1000) (M^1000) f.val h.val (1/r^160)
          (fun x => (originalFrame x).row.freq (grid (s x)) (j x)) := by
  have hm0 : 0 < M := by omega
  let _ : NeZero (M^1000) := ⟨pow_ne_zero _ hm0.ne'⟩
  have hP : 1 ≤ FlatBudgetFit.invRho (M^1000) d :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) hW)
      (one_le_pow₀ hd)
  obtain ⟨hp',hs'⟩ := joint_subprob (pow_pos hm0 998) (fun b hb => (norm_nonneg _).trans (hc b hb)) hsub
  have hcount := hcount_pow hm0 U hU hgood p c hc hsub f g h e (norm_nonneg _) le_rfl
  exact bounded_of_half_tails U (lagSet (M^998)) p (kernel (M^998)) (M^1000) g f h ((M:ℝ)^2)
    K C r _ hgood (le_mul_of_one_le_left (Nat.cast_nonneg _) hK) hK (sq_nonneg _) (scale_room hm hK hk)
    hminor hC (one_div_pos.mpr (zero_lt_one.trans_le hP)) ((div_le_one (zero_lt_one.trans_le hP)).2 hP)
    hr hp' hs' ((FlatBudgetFit.window_fit hd hW hδ hH).trans hcount) ht

abbrev word {N : ℕ} (w : Fin 4 → Fin N → ℝ) (hw : ∀ j i, |w j i| ≤ 1) (j : Fin 4) :=
  boundedExt (w j) (hw j)

/-- The finite root-word consumer. `J` is the original pool size, not the size of the cut.
`K` can be any real geometry budget between `1` and `M` satisfying the displayed estimates.
No flat-count bound, retained mass, lower density, or derivative peak is a premise. -/
theorem rawAt_pow {M : ℕ} (hm : 2 ≤ M) (U : Finset Pair) (J : ℕ)
    (w : Fin 4 → Fin (M^1000) → ℝ) (hw : ∀ j i, |w j i| ≤ 1) (K C r d : ℝ)
    (hU : U ⊆ Icc M (2*M) ×ˢ Icc M (2*M)) (hgood : PairGood U)
    (hsub : ∑ b ∈ U, rowProb J b ≤ 1) (hcap : ∀ b ∈ U, rowProb J b ≤ K/(M:ℝ)^2)
    (hK : 1 ≤ K) (hk : K ≤ M) (hminor : MinorFit M U K) (hd : 1 ≤ d)
    (hW : 1 ≤ FlatBudgetFit.W (M^1000)) (hH : 25*FlatBudgetFit.invRho (M^1000) d ≤ (M^998:ℕ))
    (hC : (27*K^4)^3 ≤ C) (hr : 10*C ≤ r*(1/FlatBudgetFit.invRho (M^1000) d))
    (hδ : 1/d ≤ ‖∑ b ∈ U, (rowProb J b : ℂ) * rowMean M (M^1000) b
      (word w hw 0).val (word w hw 1).val (word w hw 2).val (word w hw 3).val‖)
    (ht : Tails (halfRows U (lagSet (M^998))) (halfWeight (rowProb J) (kernel (M^998))) primitiveFrame
      (M^1000) K (word w hw 1) (word w hw 0) (word w hw 2) (1/r^160) (C*(1/r^160 + 1/r^140))) :
    MatchBudgetLaw.RawAt M (M^998) (M^1000) K r (w 2) := by
  have hdom (b : Pair) (_ : b ∈ U) : ‖(rowProb J b : ℂ)‖ ≤ rowProb J b := by
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ rowProb J b by unfold rowProb; positivity)]
  obtain ⟨R,hR,hmass,_,s,j,hraw⟩ := retained_pow hm U (rowProb J) (fun b => (rowProb J b : ℂ))
    (word w hw 0) (word w hw 1) (word w hw 2) (word w hw 3) K C r d hU hgood hdom hsub hK hk
    hminor hd hW hH hC hr hδ ht
  exact of_retained K r (other := word w hw 0) (tgt := word w hw 2) rfl R (joint (rowProb J) (M^998)) _
    (fun _ hx => inBox_of_mem hU (hR hx)) (fun _ hx => rows_spec hgood (hR hx)) hmass
    (fun _ hx => atom_cap_pow (rowProb J) (by omega) hK hcap (hR hx)) hraw

end
end Erdos773.FlatRawPoint
