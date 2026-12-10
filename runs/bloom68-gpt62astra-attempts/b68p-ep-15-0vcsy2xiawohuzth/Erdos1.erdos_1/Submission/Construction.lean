import Submission.GadgetStep
import Submission.Parameters
import Submission.Binary

/-!
# The integer counterexample construction

Start with an empty gadget (a wire returning the reference input). At each
fork, `pairCorrect` replaces the wire system by two stages in series, with
reference coefficients adding up to `q`. We close the resulting gadget by
setting its output equal to its first input. The reset-sum identity for
such an assignment prevents all nontrivial short relations on the final
list of weights. Each radix weight is then expanded into binary places.
-/

namespace RootReset

private theorem gadget (b h : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℤ),
    Fintype.card ι = r h ∧ (∀ i, 0 ≤ w i ∧ q b * w i ≤ d b h) ∧
    Correct (q b) (d b h) (m b h) w := by
  classical
  induction h with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, by simp [r], fun i => i.elim, ?_⟩
    intro t s x e he hx
    simp [d, m, r] at hx
    subst x
    refine ⟨⟨min_le_right _ _, le_max_right _ _⟩, ?_, fun _ i => i.elim⟩
    rintro rfl
    simp
  | succ h ih =>
    obtain ⟨ι, inst, w, hn, hw, hc⟩ := ih
    let Q := q b
    let D := d b h
    let M := m b h
    let l := k₂ b
    let g := Q * D
    have hQ : 0 < Q := q_pos b
    have hD : 0 < D := d_pos b h
    have hM : 0 < M := m_pos b h
    have hMD : M ≤ D := m_le_d b h
    have hl : 0 ≤ l := k₂_nonneg b
    have hlQ : l ≤ Q := by
      dsimp [l, Q]; linarith [k_add b, k₁_nonneg b]
    have hg : 0 ≤ g := (mul_pos hQ hD).le
    have hc₁ : 0 ≤ g - l*M := sub_nonneg.mpr (mul_le_mul hlQ hMD hM.le hQ.le)
    have hc₂ : g - l*M ≤ g := sub_le_self _ (mul_nonneg hl hM.le)
    have hs (i : Unit ⊕ ι) : 0 ≤ stageW Q M w i ∧ stageW Q M w i ≤ D := by
      cases i with
      | inl _ => exact ⟨hM.le, hMD⟩
      | inr i => exact ⟨mul_nonneg hQ.le (hw i).1, (hw i).2⟩
    refine ⟨(Unit ⊕ ι) ⊕ (Unit ⊕ ι), inferInstance, pairW Q D M l w, ?_, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit, hn, r]
    · intro i
      have hi : 0 ≤ pairW Q D M l w i ∧ pairW Q D M l w i ≤ g * D := by
        cases i with
        | inl i => exact ⟨mul_nonneg hc₁ (hs i).1, mul_le_mul hc₂ (hs i).2 (hs i).1 hg⟩
        | inr i => exact ⟨mul_nonneg hg (hs i).1, mul_le_mul_of_nonneg_left (hs i).2 hg⟩
      refine ⟨hi.1, (mul_le_mul_of_nonneg_left hi.2 hQ.le).trans_eq ?_⟩
      rw [d_succ]; change Q*(Q*D*D)=(Q*D)^2; ring
    · rw [d_succ]
      exact pairCorrect hc hQ hD (k₁_nonneg b) hl (k_add b) (m_coprime b h) (stage_coprime b h)

private theorem q_eq (b : ℕ) : (2 : ℤ) ^ (b+2) = q b := by
  rw [pow_add, q]; ring

/-- Turn the reset identity into dissociation. There is one extra weight `M`;
every ordinary weight is `M+w i`. If bounded digits gave a relation, the
closed wire's integer value `t` would satisfy `e_star = -(Q+1)*t`. -/
private theorem no_relation {ι : Type} [Fintype ι] {Q D M : ℤ} {w : ι → ℤ}
    (hc : Correct Q D M w) (hQ : 0 < Q) (e : (Unit ⊕ ι) → ℤ)
    (he : ∀ i, |e i| < Q)
    (h : (∑ i, Sum.elim (fun (_ : Unit) => M) (fun i => M + w i) i * e i) = 0) :
    ∀ i, e i = 0 := by
  let t := -(e (.inl ()) + ∑ i, e (.inr i))
  rw [Fintype.sum_sum_type, Fintype.sum_unique] at h
  simp only [Sum.elim_inl, Sum.elim_inr, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  have heq : D*t = (D-M)*t + M*0 + ∑ i, w i * e (.inr i) := by
    dsimp only [t]
    linear_combination -h
  obtain ⟨_, hreset, hz⟩ := hc t 0 t (fun i => e (.inr i)) (fun i => he (.inr i)) heq
  have hsum := hreset rfl
  have hstar : e (.inl ()) = -((Q+1)*t) := by
    have ht : t = -(e (.inl ()) + ∑ i, e (.inr i)) := rfl
    linarith only [hsum, ht]
  have ht0 : t = 0 := by
    by_contra hne
    have hb := he (.inl ())
    rw [hstar, abs_neg, abs_mul, abs_of_pos (by omega : 0 < Q+1)] at hb
    have hp := abs_pos.mpr hne
    have h1 : (1 : ℤ) ≤ |t| := by omega
    linarith only [hb, mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ Q+1)]
  rintro (u | i)
  · cases u; simp [hstar, ht0]
  · exact hz ht0 i

/-- All bounds and the exact cardinality of the binary expansion at `(b,h)`. -/
theorem construction (b h : ℕ) :
    ∃ A : Finset ℕ, A.card = (1 + r h) * (b+2) ∧
      A ⊆ Finset.Icc 1 (q b * m b h + d b h).toNat ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  classical
  obtain ⟨ι, inst, w, hn, hw, hc⟩ := gadget b h
  let f : (Unit ⊕ ι) → ℤ := Sum.elim (fun _ => m b h) (fun i => m b h + w i)
  have hp (i) : 0 < f i := by
    cases i with
    | inl _ => exact m_pos b h
    | inr j => exact add_pos_of_pos_of_nonneg (m_pos b h) (hw j).1
  have hq := q_pos b
  have hd := d_pos b h
  have hN : 0 < q b * m b h + d b h := add_pos (mul_pos hq (m_pos b h)) hd
  let a (i : Unit ⊕ ι) : ℕ := (f i).toNat
  have hac (i) : (a i : ℤ) = f i := Int.toNat_of_nonneg (hp i).le
  have hap (i) : 0 < a i := by
    have ha : (0 : ℤ) < a i := (hac i).symm ▸ hp i
    exact_mod_cast ha
  have hle (i) : a i * 2 ^ (b+2) ≤ (q b * m b h + d b h).toNat := by
    have hb : f i * q b ≤ q b * m b h + d b h := by
      cases i with
      | inl _ => change m b h * q b ≤ _; linarith only [hd]
      | inr j => change (m b h + w j) * q b ≤ _; linarith only [(hw j).2]
    exact_mod_cast (show ((a i : ℕ) : ℤ) * (2 : ℤ)^(b+2) ≤
      (((q b * m b h + d b h).toNat : ℕ) : ℤ) by
        simpa only [hac, q_eq, Int.toNat_of_nonneg hN.le] using hb)
  obtain ⟨A, hcard, hsub, hinj⟩ := expandDigits a (b+2) _ hap hle (by
    intro e he heq
    simp only [hac] at heq
    exact no_relation hc hq e (fun i => by simpa only [q_eq] using he i) heq)
  exact ⟨A, by simpa only [Fintype.card_sum, Fintype.card_unit, hn] using hcard, hsub, hinj⟩

end RootReset
