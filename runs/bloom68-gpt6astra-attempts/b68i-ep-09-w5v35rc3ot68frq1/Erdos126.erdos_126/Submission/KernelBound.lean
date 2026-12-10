import Submission.KernelData

/-!
# A cubic bound for signed tree kernels

The proof uses only finite quadratic forms. A positive kernel with nonpositive
entries off the diagonal is bounded above, as a quadratic form, by twice its
diagonal. Applying this to the signed sum bounds each tree kernel. The tree
inequality then bounds the size of a cluster, and two diameter endpoints give
a cover by at most twice as many clusters as there are kernels.
-/

noncomputable section

namespace Erdos126Aux

open scoped BigOperators

variable {P V : Type*} [Fintype P] [Fintype V]

/-- The elementary quadratic-form bound for a positive Z-matrix. -/
private lemma quadratic_le_two_diagonal (A : V → V → ℝ)
    (hpos : PositiveKernel A) (hoff : ∀ u v, u ≠ v → A u v ≤ 0)
    (x : V → ℝ) : quadratic A x ≤ 2 * ∑ u, A u u * x u ^ 2 := by
  classical
  have hsum : quadratic A x + quadratic A (fun v => |x v|) ≤
      ∑ u, 2 * (A u u * x u ^ 2) := by
    unfold quadratic
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [← Finset.sum_add_distrib]
    calc
      ∑ v, (x u * x v * A u v + |x u| * |x v| * A u v) ≤
          ∑ v, if v = u then 2 * (A u u * x u ^ 2) else 0 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases h : v = u
        · subst v
          simp only [if_pos, ← sq, sq_abs]
          exact le_of_eq (by ring)
        · rw [if_neg h]
          have hprod : 0 ≤ x u * x v + |x u| * |x v| := by
            rw [← abs_mul]
            linarith [neg_abs_le (x u * x v)]
          have hterm := mul_nonpos_of_nonneg_of_nonpos hprod (hoff u v (Ne.symm h))
          nlinarith only [hterm]
      _ = 2 * (A u u * x u ^ 2) := by simp
  rw [← Finset.mul_sum] at hsum
  have h := hpos (fun v => |x v|)
  linarith

namespace GoodKernel

variable (K : GoodKernel P V)

private lemma signed_diagonal (v : V) :
    K.toRawKernel.signed v v = K.toRawKernel.unsigned v v := by
  simp only [RawKernel.signed, RawKernel.unsigned, K.sign_sq, one_mul]

private lemma unsigned_nonneg (u v : V) : 0 ≤ K.toRawKernel.unsigned u v :=
  Finset.sum_nonneg fun p _ => K.nonneg p u v

private lemma signed_bounds (u v : V) :
    -K.toRawKernel.unsigned u v ≤ K.toRawKernel.signed u v ∧
      K.toRawKernel.signed u v ≤ K.toRawKernel.unsigned u v := by
  have hterm (p : P) :
      -K.H p u v ≤ K.sign p u * K.sign p v * K.H p u v ∧
        K.sign p u * K.sign p v * K.H p u v ≤ K.H p u v := by
    rcases mul_self_eq_one_iff.mp (K.sign_sq p u) with hu | hu <;>
      rcases mul_self_eq_one_iff.mp (K.sign_sq p v) with hv | hv <;>
      rw [hu, hv] <;> constructor <;> nlinarith [K.nonneg p u v]
  constructor
  · simpa only [RawKernel.unsigned, RawKernel.signed, Finset.sum_neg_distrib] using
      (Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset P)) => (hterm p).1)
  · exact Finset.sum_le_sum fun p _ => (hterm p).2

private lemma distance_nonneg (u v : V) : 0 ≤ K.toRawKernel.distance u v := by
  unfold RawKernel.distance
  linarith [(K.signed_bounds u v).2]

private lemma distance_le_unsigned (u v : V) :
    K.toRawKernel.distance u v ≤ K.toRawKernel.unsigned u v := by
  unfold RawKernel.distance
  linarith [(K.signed_bounds u v).1]

private lemma distance_pos (u v : V) (h : K.toRawKernel.signed u v < 0) :
    0 < K.toRawKernel.distance u v := by
  unfold RawKernel.distance
  linarith [K.unsigned_nonneg u v]

/-- The signed sum is a sum of sign-conjugates of the positive tree kernels. -/
private lemma quadratic_signed (x : V → ℝ) :
    quadratic K.toRawKernel.signed x =
      ∑ p, quadratic (K.H p) (fun v => K.sign p v * x v) := by
  unfold quadratic RawKernel.signed
  simp only [Finset.mul_sum]
  calc
    (∑ u, ∑ v, ∑ p, x u * x v * (K.sign p u * K.sign p v * K.H p u v)) =
        ∑ u, ∑ p, ∑ v, x u * x v * (K.sign p u * K.sign p v * K.H p u v) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ p, ∑ u, ∑ v, x u * x v * (K.sign p u * K.sign p v * K.H p u v) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

private lemma signed_positive : PositiveKernel K.toRawKernel.signed := by
  intro x
  rw [K.quadratic_signed]
  exact Finset.sum_nonneg fun p _ => K.positive p _

private lemma signed_diagonal_le {D : ℝ}
    (hmax : ∀ u v, K.toRawKernel.distance u v ≤ D) (v : V) :
    K.toRawKernel.signed v v ≤ (Fintype.card P : ℝ) * D := by
  rw [K.signed_diagonal]
  calc
    K.toRawKernel.unsigned v v ≤ ∑ _p : P, D := by
      apply Finset.sum_le_sum
      intro p _
      obtain ⟨u, hu⟩ := K.diagonal p v
      exact hu.trans (hmax v u)
    _ = (Fintype.card P : ℝ) * D := by simp

private lemma quadratic_signed_le {D : ℝ}
    (hG : ∀ u v, u ≠ v → K.toRawKernel.signed u v < 0)
    (hmax : ∀ u v, K.toRawKernel.distance u v ≤ D) (x : V → ℝ) :
    quadratic K.toRawKernel.signed x ≤
      2 * (Fintype.card P : ℝ) * D * ∑ v, x v ^ 2 := by
  calc
    quadratic K.toRawKernel.signed x ≤ 2 * ∑ v, K.toRawKernel.signed v v * x v ^ 2 :=
      quadratic_le_two_diagonal _ K.signed_positive (fun u v h => (hG u v h).le) x
    _ ≤ 2 * ∑ v, ((Fintype.card P : ℝ) * D) * x v ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (K.signed_diagonal_le hmax v) (sq_nonneg (x v))
    _ = 2 * (Fintype.card P : ℝ) * D * ∑ v, x v ^ 2 := by
      rw [← Finset.mul_sum]
      ring

/-- Undoing one sign-conjugation bounds every individual kernel by the same constant. -/
private lemma quadratic_H_le {D : ℝ}
    (hG : ∀ u v, u ≠ v → K.toRawKernel.signed u v < 0)
    (hmax : ∀ u v, K.toRawKernel.distance u v ≤ D) (p : P) (x : V → ℝ) :
    quadratic (K.H p) x ≤ 2 * (Fintype.card P : ℝ) * D * ∑ v, x v ^ 2 := by
  classical
  have hundo : (fun v => K.sign p v * (K.sign p v * x v)) = x := by
    funext v
    rw [← mul_assoc, K.sign_sq, one_mul]
  have hsq (v : V) : (K.sign p v * x v) ^ 2 = x v ^ 2 := by
    rw [mul_pow, show K.sign p v ^ 2 = 1 by simpa only [pow_two] using K.sign_sq p v,
      one_mul]
  calc
    quadratic (K.H p) x = quadratic (K.H p)
        (fun v => K.sign p v * (K.sign p v * x v)) := by rw [hundo]
    _ ≤ ∑ q, quadratic (K.H q) (fun v => K.sign q v * (K.sign p v * x v)) :=
      Finset.single_le_sum
        (fun q _ => K.positive q (fun v => K.sign q v * (K.sign p v * x v)))
        (Finset.mem_univ p)
    _ = quadratic K.toRawKernel.signed (fun v => K.sign p v * x v) :=
      (K.quadratic_signed _).symm
    _ ≤ 2 * (Fintype.card P : ℝ) * D * ∑ v, (K.sign p v * x v) ^ 2 :=
      K.quadratic_signed_le hG hmax _
    _ = 2 * (Fintype.card P : ℝ) * D * ∑ v, x v ^ 2 := by simp only [hsq]

/-- Vertices with a large common overlap with one anchor form a small cluster. -/
private lemma cluster_card_le {D : ℝ} (hD : 0 < D)
    (hG : ∀ u v, u ≠ v → K.toRawKernel.signed u v < 0)
    (hmax : ∀ u v, K.toRawKernel.distance u v ≤ D)
    (p : P) (w : V) (C : Finset V)
    (hC : ∀ u ∈ C, D ≤ 4 * (Fintype.card P : ℝ) * K.H p u w) :
    C.card ≤ 8 * (Fintype.card P) ^ 2 := by
  classical
  have hfactor : 0 ≤ 4 * (Fintype.card P : ℝ) := by positivity
  have hpair (u : V) (hu : u ∈ C) (v : V) (hv : v ∈ C) :
      D ≤ 4 * (Fintype.card P : ℝ) * K.H p u v := by
    calc
      D ≤ min (4 * (Fintype.card P : ℝ) * K.H p u w)
          (4 * (Fintype.card P : ℝ) * K.H p v w) := le_min (hC u hu) (hC v hv)
      _ = 4 * (Fintype.card P : ℝ) * min (K.H p u w) (K.H p v w) :=
        (mul_min_of_nonneg _ _ hfactor).symm
      _ ≤ 4 * (Fintype.card P : ℝ) * K.H p u v :=
        mul_le_mul_of_nonneg_left (K.tree p u v w) hfactor
  have hquadratic : quadratic (K.H p) (fun v => if v ∈ C then 1 else 0) =
      ∑ u ∈ C, ∑ v ∈ C, K.H p u v := by
    simp [quadratic, ite_mul, mul_ite, Finset.sum_ite_irrel]
  have hnorm : (∑ v, (if v ∈ C then (1 : ℝ) else 0) ^ 2) = (C.card : ℝ) := by
    simp
  have hupper : (∑ u ∈ C, ∑ v ∈ C, K.H p u v) ≤
      2 * (Fintype.card P : ℝ) * D * (C.card : ℝ) := by
    have h := K.quadratic_H_le hG hmax p (fun v => if v ∈ C then 1 else 0)
    rwa [hquadratic, hnorm] at h
  have hlower : D * (C.card : ℝ) ^ 2 ≤
      4 * (Fintype.card P : ℝ) * (∑ u ∈ C, ∑ v ∈ C, K.H p u v) := by
    calc
      D * (C.card : ℝ) ^ 2 = ∑ _u ∈ C, ∑ _v ∈ C, D := by simp; ring
      _ ≤ ∑ u ∈ C, ∑ v ∈ C, 4 * (Fintype.card P : ℝ) * K.H p u v := by
        apply Finset.sum_le_sum
        intro u hu
        exact Finset.sum_le_sum fun v hv => hpair u hu v hv
      _ = 4 * (Fintype.card P : ℝ) * (∑ u ∈ C, ∑ v ∈ C, K.H p u v) := by
        simp_rw [← Finset.mul_sum]
  have hmain : D * (C.card : ℝ) ^ 2 ≤
      8 * (Fintype.card P : ℝ) ^ 2 * D * (C.card : ℝ) := by
    calc
      D * (C.card : ℝ) ^ 2 ≤
          4 * (Fintype.card P : ℝ) * (∑ u ∈ C, ∑ v ∈ C, K.H p u v) := hlower
      _ ≤ 4 * (Fintype.card P : ℝ) *
          (2 * (Fintype.card P : ℝ) * D * (C.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hupper hfactor
      _ = 8 * (Fintype.card P : ℝ) ^ 2 * D * (C.card : ℝ) := by ring
  by_cases hzero : C.card = 0
  · simp [hzero]
  have hcardpos : 0 < (C.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hbound : (C.card : ℝ) ≤ 8 * (Fintype.card P : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hD hcardpos)).mp
    nlinarith only [hmain]
  exact_mod_cast hbound

/-- A large distance forces a large overlap in at least one of the kernels. -/
private lemma exists_large_overlap [Nonempty P] {D : ℝ} (u v : V)
    (h : D ≤ 4 * K.toRawKernel.distance u v) :
    ∃ p, D ≤ 4 * (Fintype.card P : ℝ) * K.H p u v := by
  have hd : D ≤ 4 * K.toRawKernel.unsigned u v :=
    h.trans (mul_le_mul_of_nonneg_left (K.distance_le_unsigned u v) (by norm_num))
  have hsum : (∑ _p : P, D) ≤ ∑ p, 4 * (Fintype.card P : ℝ) * K.H p u v := by
    calc
      (∑ _p : P, D) = (Fintype.card P : ℝ) * D := by simp
      _ ≤ (Fintype.card P : ℝ) * (4 * K.toRawKernel.unsigned u v) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = ∑ p, 4 * (Fintype.card P : ℝ) * K.H p u v := by
        unfold RawKernel.unsigned
        rw [← Finset.mul_sum]
        ring
  obtain ⟨p, _, hp⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨p, hp⟩

/-- A good kernel with strictly negative signed off-diagonal and the relaxed
triangle inequality has at most `16 * |P|³` vertices. -/
theorem card_le_cube (hn : 1 < Fintype.card V)
    (hG : ∀ u v, u ≠ v → K.toRawKernel.signed u v < 0)
    (htri : ∀ a b v, K.toRawKernel.distance a b ≤
      2 * (K.toRawKernel.distance a v + K.toRawKernel.distance b v)) :
    Fintype.card V ≤ 16 * (Fintype.card P) ^ 3 := by
  classical
  obtain ⟨u₀, v₀, huv⟩ := Fintype.one_lt_card_iff.mp hn
  have : Nonempty V := ⟨u₀⟩
  have hP : 0 < Fintype.card P := by
    by_contra h
    have hz : Fintype.card P = 0 := by omega
    have : IsEmpty P := Fintype.card_eq_zero_iff.mp hz
    have hg := hG u₀ v₀ huv
    simp [RawKernel.signed] at hg
  have : Nonempty P := Fintype.card_pos_iff.mp hP
  obtain ⟨ab, _, hab⟩ := (Finset.univ : Finset (V × V)).exists_max_image
    (fun uv => K.toRawKernel.distance uv.1 uv.2) Finset.univ_nonempty
  let a := ab.1
  let b := ab.2
  let D := K.toRawKernel.distance a b
  have hmax (u v : V) : K.toRawKernel.distance u v ≤ D :=
    hab (u, v) (Finset.mem_univ _)
  have hD : 0 < D :=
    (K.distance_pos u₀ v₀ (hG u₀ v₀ huv)).trans_le (hmax u₀ v₀)
  let C (w : V) (p : P) : Finset V :=
    Finset.univ.filter fun u => D ≤ 4 * (Fintype.card P : ℝ) * K.H p u w
  have hcard (w : V) (p : P) : (C w p).card ≤ 8 * (Fintype.card P) ^ 2 := by
    apply K.cluster_card_le hD hG hmax p w (C w p)
    intro u hu
    exact (Finset.mem_filter.mp hu).2
  have hcovered (v : V) : (∃ p, v ∈ C a p) ∨ (∃ p, v ∈ C b p) := by
    have ht : D ≤ 2 * (K.toRawKernel.distance a v + K.toRawKernel.distance b v) :=
      htri a b v
    by_cases ha : D ≤ 4 * K.toRawKernel.distance a v
    · obtain ⟨p, hp⟩ := K.exists_large_overlap a v ha
      left
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [K.symm p v a]
      exact hp
    · have hb : D ≤ 4 * K.toRawKernel.distance b v := by linarith
      obtain ⟨p, hp⟩ := K.exists_large_overlap b v hb
      right
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [K.symm p v b]
      exact hp
  have hcover : (Finset.univ : Finset V) ⊆
      (Finset.univ.biUnion (C a)) ∪ (Finset.univ.biUnion (C b)) := by
    intro v _
    rcases hcovered v with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hp⟩))
  have hcount (w : V) : (Finset.univ.biUnion (C w)).card ≤
      Fintype.card P * (8 * (Fintype.card P) ^ 2) := by
    calc
      (Finset.univ.biUnion (C w)).card ≤ ∑ p, (C w p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : P, 8 * (Fintype.card P) ^ 2 :=
        Finset.sum_le_sum fun p _ => hcard w p
      _ = Fintype.card P * (8 * (Fintype.card P) ^ 2) := by simp
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ ((Finset.univ.biUnion (C a)) ∪ (Finset.univ.biUnion (C b))).card :=
      Finset.card_le_card hcover
    _ ≤ (Finset.univ.biUnion (C a)).card + (Finset.univ.biUnion (C b)).card :=
      Finset.card_union_le _ _
    _ ≤ Fintype.card P * (8 * (Fintype.card P) ^ 2) +
        Fintype.card P * (8 * (Fintype.card P) ^ 2) := add_le_add (hcount a) (hcount b)
    _ = 16 * (Fintype.card P) ^ 3 := by ring

end GoodKernel

end Erdos126Aux
