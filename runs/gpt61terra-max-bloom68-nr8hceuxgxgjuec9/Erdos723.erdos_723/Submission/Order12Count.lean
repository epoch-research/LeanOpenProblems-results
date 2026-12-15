import Submission.Order12Rigidity

/-! Ordered-pair uniqueness and converse for small signed kernel words,
conditional on a projective plane of order 12. -/

open Configuration Finset Matrix
open scoped Classical BigOperators
namespace Order12PairUniqueness
set_option maxHeartbeats 0

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]

noncomputable abbrev A : Matrix P L ℤ := SparseCrossCodePlane.A

/-- The signed difference of the point pencils at p and q. -/
noncomputable def pencil (p q : P) : L → ℤ :=
  fun l => (if p ∈ l then 1 else 0) - (if q ∈ l then 1 else 0)

omit [Fintype L] [ProjectivePlane P L] in
lemma pencil_as_matrix (p q : P) :
    pencil (L := L) p q = Aᵀ *ᵥ (Pi.single p 1 - Pi.single q 1) := by
  classical
  ext l
  rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single]
  simp [pencil, A, SparseCrossCodePlane.A, Erdos723IncidenceResearch.incidence]

/-- The Gram identity recovers 12 times the ordered-point difference. -/
theorem recover (horder : ProjectivePlane.order P L = 12) (p q r : P) :
    (A *ᵥ pencil (L := L) p q) r =
      12 * ((if r = p then 1 else 0) - (if r = q then 1 else 0)) := by
  classical
  rw [pencil_as_matrix, Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_single, Matrix.mulVec_single]
  have hp := Erdos723IncidenceResearch.gram_entry (P := P) (L := L) (R := ℤ) r p
  have hq := Erdos723IncidenceResearch.gram_entry (P := P) (L := L) (R := ℤ) r q
  change ((A (P := P) (L := L)) * (A (P := P) (L := L))ᵀ) r p = _ at hp
  change ((A (P := P) (L := L)) * (A (P := P) (L := L))ᵀ) r q = _ at hq
  simp only [Pi.sub_apply, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [hp, hq, horder]
  split_ifs <;> norm_num

/-- Two distinct-point pencil differences are equal only for the same ordered pair. -/
theorem pencil_injective (horder : ProjectivePlane.order P L = 12)
    {p q p' q' : P} (hpq : p ≠ q)
    (h : pencil (L := L) p q = pencil p' q') : p = p' ∧ q = q' := by
  classical
  have hv : ∀ r : P,
      ((if r = p then 1 else 0) - (if r = q then 1 else 0) : ℤ) =
      ((if r = p' then 1 else 0) - (if r = q' then 1 else 0) : ℤ) := by
    intro r
    have hh := congrFun (congrArg (fun c => A *ᵥ c) h) r
    rw [recover horder, recover horder] at hh
    omega
  have hpp : p = p' := by
    by_contra hn
    have hh := hv p
    simp only [if_neg hpq, if_neg hn] at hh
    split_ifs at hh <;> omega
  have hqq : q = q' := by
    by_contra hn
    have hh := hv q
    simp [Ne.symm hpq, ← hpp, hn] at hh
  exact ⟨hpp, hqq⟩

/-- A distinct-point pencil difference is nonzero. -/
theorem pencil_ne_zero (horder : ProjectivePlane.order P L = 12)
    {p q : P} (hpq : p ≠ q) : pencil (L := L) p q ≠ 0 := by
  classical
  intro hz
  have hh := congrFun (congrArg (fun c => A *ᵥ c) hz) p
  rw [recover horder] at hh
  simp [hpq, Matrix.mulVec_zero] at hh

/-- Direct unique-existence refinement of the imported classification. -/
theorem unique_pencil_representation
    (horder : ProjectivePlane.order P L = 12)
    (c : L → ℤ) (hc : ∑ l, c l = 0)
    (hsign : ∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1)
    (hjoint : ∀ p, (6 : ℤ) ∣ (A *ᵥ c) p)
    (hsmall : (Finset.univ.filter fun l => c l ≠ 0).card < 42)
    (hne : c ≠ 0) :
    ∃! pq : P × P, pq.1 ≠ pq.2 ∧ c = pencil (L := L) pq.1 pq.2 := by
  classical
  obtain ⟨p, q, hpq, hpencil⟩ :=
    SparseCrossCodeRigidity.small_joint_kernel_pencil_difference
      horder c hc hsign hjoint hsmall hne
  have hcpen : c = pencil (L := L) p q := by
    funext l
    exact hpencil l
  refine ⟨(p, q), ⟨hpq, hcpen⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨hpq', hrep⟩
  have heq : pencil (L := L) p q = pencil p' q' := hcpen.symm.trans hrep
  obtain ⟨hp, hq⟩ := pencil_injective horder hpq heq
  simp [hp, hq]

/-- Signed pencil differences have zero total and signed coordinates. -/
lemma pencil_balanced (p q : P) : ∑ l, pencil (L := L) p q l = 0 := by
  classical
  simp only [pencil, Finset.sum_sub_distrib]
  change (∑ l : L, A p l) - (∑ l : L, A q l) = 0
  rw [Erdos723IncidenceResearch.incidence_row_sum,
      Erdos723IncidenceResearch.incidence_row_sum]
  ring

omit [Fintype P] [Fintype L] [ProjectivePlane P L] in
lemma pencil_signed (p q : P) :
    ∀ l, pencil (L := L) p q l = -1 ∨ pencil p q l = 0 ∨ pencil p q l = 1 := by
  classical
  intro l
  unfold pencil
  split_ifs <;> norm_num

lemma pencil_joint (horder : ProjectivePlane.order P L = 12) (p q : P) :
    ∀ r, (6 : ℤ) ∣ (A *ᵥ pencil (L := L) p q) r := by
  classical
  intro r
  rw [recover horder]
  refine ⟨2 * ((if r = p then 1 else 0) - (if r = q then 1 else 0)), ?_⟩
  ring

/-- The exact weight of a distinct-point difference is 24. -/
theorem pencil_weight (horder : ProjectivePlane.order P L = 12)
    {p q : P} (hpq : p ≠ q) :
    (Finset.univ.filter fun l => pencil (L := L) p q l ≠ 0).card = 24 := by
  classical
  let v : P → ℤ := Pi.single p 1 - Pi.single q 1
  have hv0 : ∑ r, v r = 0 := by
    simp [v, Finset.sum_sub_distrib]
  have hvsq (r : P) : v r ^ 2 = (Pi.single p 1 : P → ℤ) r + (Pi.single q 1 : P → ℤ) r := by
    by_cases hrp : r = p
    · subst r
      simp [v, hpq]
    · by_cases hrq : r = q
      · subst r
        simp [v, Ne.symm hpq]
      · simp [v, hrp, hrq]
  have hv2 : ∑ r, v r ^ 2 = 2 := by
    simp_rw [hvsq]
    simp [Finset.sum_add_distrib]
  have hg : (A (P := P) (L := L))ᵀᵀ * (A (P := P) (L := L))ᵀ =
      12 • (1 : Matrix P P ℤ) + Matrix.of (fun _ _ => 1) := by
    have h := Erdos723IncidenceResearch.gram_matrix (P := P) (L := L) (R := ℤ)
    simpa [A, SparseCrossCodePlane.A, horder] using h
  have hn := Erdos723CouplingArithmetic.matrix_norm_mulVec (A (P := P) (L := L))ᵀ 12 hg v
  have hvp : (A (P := P) (L := L))ᵀ *ᵥ v = pencil (L := L) p q := by
    exact (pencil_as_matrix p q).symm
  rw [hvp, hv0, hv2, SparseCrossCode.signed_energy_is_weight _ (pencil_signed p q)] at hn
  norm_num at hn
  exact_mod_cast hn

/-- Every ordered pair of distinct points yields a nonzero eligible word. -/
theorem pencil_eligible (horder : ProjectivePlane.order P L = 12)
    {p q : P} (hpq : p ≠ q) :
    (∑ l, pencil (L := L) p q l = 0) ∧
    (∀ l, pencil (L := L) p q l = -1 ∨ pencil p q l = 0 ∨ pencil p q l = 1) ∧
    (∀ r, (6 : ℤ) ∣ (A *ᵥ pencil (L := L) p q) r) ∧
    (Finset.univ.filter fun l => pencil (L := L) p q l ≠ 0).card < 42 ∧
    pencil (L := L) p q ≠ 0 := by
  refine ⟨pencil_balanced p q, pencil_signed p q, pencil_joint horder p q, ?_,
    pencil_ne_zero horder hpq⟩
  rw [pencil_weight horder hpq]
  norm_num

/-- The exact set of words named in the small-kernel classification. -/
def Eligible (c : L → ℤ) : Prop :=
    (∑ l, c l = 0) ∧
    (∀ l, c l = -1 ∨ c l = 0 ∨ c l = 1) ∧
    (∀ r, (6 : ℤ) ∣ (A *ᵥ c) r) ∧
    (Finset.univ.filter fun l => c l ≠ 0).card < 42 ∧ c ≠ 0

def GoodWord : Type := {c : L → ℤ // Eligible (P := P) c}
def OrderedPair (P : Type) : Type := {pq : P × P // pq.1 ≠ pq.2}

noncomputable def pairWord (horder : ProjectivePlane.order P L = 12) :
    OrderedPair P → GoodWord (P := P) (L := L) :=
  fun pq => ⟨pencil pq.1.1 pq.1.2, pencil_eligible horder pq.2⟩

/-- The classification and Gram recovery give an actual bijection. -/
theorem pairWord_bijective (horder : ProjectivePlane.order P L = 12) :
    Function.Bijective (pairWord (P := P) (L := L) horder) := by
  classical
  constructor
  · rintro ⟨⟨p, q⟩, hpq⟩ ⟨⟨p', q'⟩, hpq'⟩ h
    have hh : pencil (L := L) p q = pencil p' q' := congrArg Subtype.val h
    obtain ⟨h1, h2⟩ := pencil_injective horder hpq hh
    apply Subtype.ext
    exact Prod.ext h1 h2
  · rintro ⟨c, hc, hs, hj, hw, hn⟩
    obtain ⟨p, q, hpq, hp⟩ :=
      SparseCrossCodeRigidity.small_joint_kernel_pencil_difference horder c hc hs hj hw hn
    refine ⟨⟨(p, q), hpq⟩, ?_⟩
    apply Subtype.ext
    funext l
    exact (hp l).symm

noncomputable def wordEquiv (horder : ProjectivePlane.order P L = 12) :
    OrderedPair P ≃ GoodWord (P := P) (L := L) :=
  Equiv.ofBijective (pairWord horder) (pairWord_bijective horder)

/-- In particular, the eligible-word type is finite. -/
theorem eligible_word_finite (horder : ProjectivePlane.order P L = 12) :
    Finite (GoodWord (P := P) (L := L)) := by
  letI : Finite (OrderedPair P) := by
    unfold OrderedPair
    infer_instance
  exact Finite.of_equiv (OrderedPair P) (wordEquiv horder)

/-- Conditional on an order-12 plane, exactly 157 * 156 = 24492 nonzero
    balanced signed mod-6 kernel words have weight less than 42. -/
theorem eligible_word_count (horder : ProjectivePlane.order P L = 12) :
    Nat.card (GoodWord (P := P) (L := L)) = 24492 := by
  classical
  rw [← Nat.card_congr (wordEquiv horder)]
  change Nat.card {pq : P × P // pq.1 ≠ pq.2} = 24492
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : (Finset.univ.filter fun pq : P × P => pq.1 ≠ pq.2) =
      (Finset.univ : Finset P).offDiag := by
    ext ⟨p, q⟩
    simp
  rw [he, Finset.offDiag_card, Finset.card_univ, ProjectivePlane.card_points P L, horder]
  norm_num


end Order12PairUniqueness
