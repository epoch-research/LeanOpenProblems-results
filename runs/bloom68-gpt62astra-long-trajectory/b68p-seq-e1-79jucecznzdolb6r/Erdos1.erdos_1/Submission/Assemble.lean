import Submission.Block

/-! Assemble dyadic-height blocks on disjoint sets of coordinates. -/
namespace DSS

/-- The kernel imposing both sets of constraints on a disjoint union. -/
private def sumKer {I J : Type} (K : AddSubgroup (Word I)) (L : AddSubgroup (Word J)) :
    AddSubgroup (Word (I ⊕ J)) :=
  (K.prod L).comap (RingEquiv.sumArrowEquivProdArrow I J ℤ).toAddEquiv.toAddMonoidHom

private theorem index_sumKer {I J : Type} (K : AddSubgroup (Word I)) (L : AddSubgroup (Word J)) :
    (sumKer K L).index = K.index * L.index := by
  rw [sumKer, AddSubgroup.index_comap_of_surjective, AddSubgroup.index_prod]
  exact (RingEquiv.sumArrowEquivProdArrow I J ℤ).surjective

/-- A new signed place cannot be cancelled by a lower word of strictly smaller height. -/
private theorem signed_place {a d p : ℤ} (ha : |a| < d) (hp : |p| ≤ 1) :
    |a + d * p| < d * 2 ∧ (a + d * p = 0 → a = 0 ∧ p = 0) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  interval_cases p <;> simp_all [abs_lt, mul_two] <;> omega

/-- In the first `t` places, all short heights are small, and only zero has height zero. -/
private def Controlled {I : Type} [Fintype I] (t : ℕ) (K : AddSubgroup (Word I)) : Prop :=
  ∀ v : Word I, v ∈ K → Short v → |height v| < (2 : ℤ) ^ t ∧ (height v = 0 → v = 0)

private theorem controlled_append {I J : Type} [Fintype I] [Fintype J] {t : ℕ}
    {K : AddSubgroup (Word I)} (hK : Controlled t K) (B : Block J (2 ^ t)) :
    Controlled (t + 1) (sumKer K B.ker) := by
  intro v hv hs
  let x : Word I := fun i => v (.inl i)
  let y : Word J := fun j => v (.inr j)
  change x ∈ K ∧ y ∈ B.ker at hv
  obtain ⟨hx, hx0⟩ := hK x hv.1 (fun i => hs (.inl i))
  let w : B.ker := ⟨y, hv.2⟩
  obtain ⟨hp, hh, hy0⟩ := B.read_short w (fun j => hs (.inr j))
  have hy : height y = (2 : ℤ) ^ t * B.port w := by simpa [w] using hh
  have hvh : height v = height x + height y := Fintype.sum_sum_type v
  rw [hvh, hy, pow_succ]
  obtain ⟨hb, hz⟩ := signed_place hx hp
  refine ⟨hb, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := hz h
  have hx' := hx0 h₁
  have hy' := hy0 h₂
  funext i
  cases i with
  | inl i => exact congrFun hx' i
  | inr j => exact congrFun hy' j

private theorem dyadic_assembly (hn : ∀ j : ℕ, Near (2 ^ j)) (t : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (K : AddSubgroup (Word I)),
      K.index ≠ 0 ∧ Controlled t K ∧
        (K.index : ℝ) / 2 ^ Fintype.card I ≤ (3 / 4 : ℝ) ^ t := by
  induction t with
  | zero =>
    refine ⟨Empty, inferInstance, ⊤, by simp, ?_, by simp⟩
    intro v _ _
    exact ⟨by simp [height], fun _ => Subsingleton.elim _ _⟩
  | succ t ih =>
    obtain ⟨I, fI, K, hKi, hK, hratio⟩ := ih
    obtain ⟨J, fJ, B, he⟩ := hn t (3 / 2) (by norm_num)
    refine ⟨I ⊕ J, inferInstance, sumKer K B.ker, ?_, controlled_append hK B, ?_⟩
    · rw [index_sumKer]
      exact Nat.mul_ne_zero hKi B.index_ne
    · have hnew : (B.ker.index : ℝ) / 2 ^ Fintype.card J ≤ 3 / 4 := by
        rw [Block.excess, mul_div_assoc] at he
        linarith only [he]
      rw [index_sumKer, Nat.cast_mul, Fintype.card_sum, pow_add, ← div_mul_div_comm, pow_succ]
      exact mul_le_mul hratio hnew (by positivity) (by positivity)

/-- Near-optimal blocks at all dyadic heights give balanced kernels of arbitrarily small ratio. -/
theorem small_balanced (hn : ∀ j : ℕ, Near (2 ^ j)) (c : ℝ) (hc : 0 < c) :
    ∃ (I : Type) (_ : Fintype I) (K : AddSubgroup (Word I)),
      K.index ≠ 0 ∧ Balanced K ∧ (K.index : ℝ) / 2 ^ Fintype.card I < c := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (3 / 4 : ℝ) < 1)
  obtain ⟨I, fI, K, hKi, hK, hratio⟩ := dyadic_assembly hn t
  exact ⟨I, fI, K, hKi, fun v hv hs => (hK v hv hs).2, hratio.trans_lt ht⟩

end DSS
