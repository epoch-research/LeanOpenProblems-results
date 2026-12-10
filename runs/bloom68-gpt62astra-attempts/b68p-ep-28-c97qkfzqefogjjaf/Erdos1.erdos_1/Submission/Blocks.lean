import Submission.HaarIndex
import Submission.HaarGap
import Submission.LeafCount

/-!
# Independent blocks with successively larger gaps

A block saves a fixed proportion in group order. By choosing its threshold
larger than the entire preceding index set, a nonzero relation in the new block
cannot be canceled in cardinality by any choices in the preceding blocks.
-/

namespace DSS

private def productEnc {ι κ : Type} (e : Enc ι) (f : Enc κ) : Enc (ι ⊕ κ) where
  G := e.G × f.G
  g := Sum.elim (fun i => (e.g i, 0)) (fun j => (0, f.g j))

private theorem balanced_product {ι κ : Type} [Fintype ι] [Fintype κ] (e : Enc ι) (f : Enc κ)
    (he : Balanced e) (hf : Gap f (Fintype.card ι + 1)) : Balanced (productEnc e f) := by
  intro w hs hw hsum
  change (∑ i : ι ⊕ κ, w i • Sum.elim (fun j => (e.g j, (0 : f.G))) (fun j => ((0 : e.G), f.g j)) i) = (0 : e.G × f.G) at hw
  have h1 : e.eval (w ∘ Sum.inl) = 0 := by
    simpa [Enc.eval, productEnc, Fintype.sum_sum_type, Prod.fst_sum, Function.comp_def] using
      congrArg Prod.fst hw
  have h2 : f.eval (w ∘ Sum.inr) = 0 := by
    simpa [Enc.eval, productEnc, Fintype.sum_sum_type, Prod.snd_sum, Function.comp_def] using
      congrArg Prod.snd hw
  rw [Fintype.sum_sum_type] at hsum
  have hle : |∑ i : ι, w (.inl i)| ≤ (Fintype.card ι : ℤ) := by
    calc
      _ ≤ ∑ i : ι, |w (.inl i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : ι, (1 : ℤ) := Finset.sum_le_sum fun i _ => abs_le.mpr (hs (.inl i))
      _ = _ := by simp
  have hr : w ∘ Sum.inr = (0 : κ → ℤ) := by
    by_contra hn
    have h := hf (w ∘ Sum.inr) (fun j => hs (.inr j)) h2 hn
    have heq : (∑ j : κ, w (.inr j)) = - ∑ i : ι, w (.inl i) := by linarith
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, heq, abs_neg] at h
    omega
  have hr' (j : κ) : w (.inr j) = 0 := congrFun hr j
  simp only [hr', Finset.sum_const_zero, add_zero] at hsum
  have hl := he (w ∘ Sum.inl) (fun i => hs (.inl i)) h1 hsum
  funext s
  cases s with
  | inl i => exact congrFun hl i
  | inr j => exact hr' j

/-- Group order divided by the number of subsets of the index set. -/
noncomputable def ratio {ι : Type} [Fintype ι] (e : Enc ι) : ℝ :=
  (Fintype.card e.G : ℝ) / 2 ^ Fintype.card ι

private theorem ratio_product {ι κ : Type} [Fintype ι] [Fintype κ] (e : Enc ι) (f : Enc κ) :
    ratio (productEnc e f) = ratio e * ratio f := by
  change (Fintype.card (e.G × f.G) : ℝ) / 2 ^ Fintype.card (ι ⊕ κ) = _
  simp only [ratio, Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, pow_add]
  ring

private theorem block_exists (t : ℕ) (ht : 0 < t) :
    ∃ (d : ℕ) (e : Enc (Node d)), Gap e t ∧ ratio e ≤ 23 / 24 := by
  obtain ⟨d, F, hF, hh, hcard⟩ := exists_good_depth t ht
  obtain ⟨e, hsize, hker⟩ := tree_group d F hF
  refine ⟨d, e, haar_gap d F t hh e hker, ?_⟩
  have hreal : (Fintype.card e.G : ℝ) * 2 ^ d = 2 ^ Fintype.card (Node d) * (F.card : ℝ) := by
    exact_mod_cast hsize
  have hrate : ratio e = (F.card : ℝ) / 2 ^ d := by
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr (hreal.trans (mul_comm _ _))
  rw [hrate, div_le_iff₀ (by positivity)]
  have hc : 24 * (F.card : ℝ) ≤ 23 * (2 : ℝ)^d := by exact_mod_cast hcard
  linarith

/-- Iterated products give balanced encoders of arbitrarily small ratio. -/
theorem many_blocks (k : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (e : Enc ι),
    Balanced e ∧ ratio e ≤ (23 / 24 : ℝ) ^ k := by
  induction k with
  | zero =>
    let e : Enc Empty := { G := ZMod 1, g := Empty.elim }
    refine ⟨Empty, inferInstance, e, ?_, ?_⟩
    · intro w _ _ _
      exact funext fun i => i.elim
    · simp [ratio, e]
  | succ k ih =>
    obtain ⟨ι, _, e, he, hrate⟩ := ih
    obtain ⟨d, f, hf, hfrate⟩ := block_exists (Fintype.card ι + 1) (Nat.succ_pos _)
    refine ⟨ι ⊕ Node d, inferInstance, productEnc e f, balanced_product e f he hf, ?_⟩
    rw [ratio_product, pow_succ]
    exact mul_le_mul hrate hfrate (by unfold ratio; positivity) (by positivity)

end DSS
