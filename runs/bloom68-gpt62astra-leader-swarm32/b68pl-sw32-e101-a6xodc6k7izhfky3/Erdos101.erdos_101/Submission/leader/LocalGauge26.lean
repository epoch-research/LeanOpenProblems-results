import FormalConjecturesUtil

/-! A two-frame residue-hyperplane covering dichotomy.  Works over any valued
field, not just a discretely valued local field. -/
namespace Erdos101.LocalGauge26

open Matrix

variable {K Γ I : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [Fintype I] [Nonempty I]

/-- Maximum coordinate valuation in a given frame. -/
noncomputable def ht (x : I → K) : Γ := Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i))

lemma entry_le (x : I → K) (i : I) : v (x i) ≤ ht v x :=
  Finset.le_sup' (fun j => v (x j)) (Finset.mem_univ i)

lemma ht_le {x : I → K} {s : Γ} (h : ∀ i, v (x i) ≤ s) : ht v x ≤ s :=
  Finset.sup'_le _ _ (fun i _ => h i)

lemma attains (x : I → K) : ∃ i, v (x i) = ht v x := by
  obtain ⟨i, _, hi⟩ := (Finset.le_sup'_iff Finset.univ_nonempty).mp (le_rfl (a := ht v x))
  exact ⟨i, (entry_le v x i).antisymm hi⟩

lemma ht_pos {x : I → K} (h : x ≠ 0) : 0 < ht v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hi)) (entry_le v x i)

@[simp] lemma ht_zero : ht v (0 : I → K) = 0 := le_antisymm (ht_le v (by simp)) zero_le

/-- For nonzero homogeneous `u,x`, this inequality says precisely that the
normalized reduction of `x` lies in the hyperplane with reduced normal `u`. -/
def RedHyper (u x : I → K) : Prop := v (u ⬝ᵥ x) < ht v u * ht v x

noncomputable def pivot (x : I → K) : I := Classical.choose (attains v x)

lemma pivot_val (x : I → K) : v (x (pivot v x)) = ht v x := Classical.choose_spec (attains v x)

noncomputable def primitive (x : I → K) (i : I) : v.integer :=
  ⟨x i / x (pivot v x), by
    rw [v.mem_integer_iff, v.map_div, pivot_val]
    by_cases hx : x = 0
    · simp [hx]
    · exact (div_le_one₀ (ht_pos v hx)).mpr (entry_le v x i)⟩

noncomputable def reduced (x : I → K) : I → IsLocalRing.ResidueField v.integer :=
  fun i => IsLocalRing.residue v.integer (primitive v x i)

lemma reduced_ne {x : I → K} (hx : x ≠ 0) : reduced v x ≠ 0 := by
  have hv : x (pivot v x) ≠ 0 := by
    intro h; have := ht_pos v hx; rw [← pivot_val, h, v.map_zero] at this; exact this.false
  have h1 : primitive v x (pivot v x) = 1 := Subtype.ext (div_self hv)
  intro h
  have := congrFun h (pivot v x)
  simp [reduced, h1] at this

/-- The inequality defining `RedHyper` is exactly the residue-field incidence,
not an extra nonarchimedean hypothesis. -/
lemma redHyper_iff {u x : I → K} (hu : u ≠ 0) (hx : x ≠ 0) :
    RedHyper v u x ↔ reduced v u ⬝ᵥ reduced v x = 0 := by
  have h : (primitive v u ⬝ᵥ primitive v x : v.integer).val =
      (u ⬝ᵥ x) / (u (pivot v u) * x (pivot v x)) := by
    change v.integer.subtype (∑ i, primitive v u i * primitive v x i) = _
    simp only [map_sum, map_mul, Subring.subtype_apply, primitive, dotProduct, Finset.sum_div,
      div_mul_div_comm]
  have hr : IsLocalRing.residue v.integer (primitive v u ⬝ᵥ primitive v x) =
      reduced v u ⬝ᵥ reduced v x := by simp [reduced,dotProduct]
  rw [←hr, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one, h, v.map_div, v.map_mul, pivot_val,
    pivot_val, div_lt_one₀ (mul_pos (ht_pos v hu) (ht_pos v hx))]
  rfl

lemma dot_le (u x : I → K) : v (u ⬝ᵥ x) ≤ ht v u * ht v x := by
  apply v.map_sum_le
  intro i _
  rw [v.map_mul]
  gcongr <;> apply entry_le

noncomputable def op (A : Matrix I I K) : Γ := ht v (fun ij : I × I => A ij.1 ij.2)

lemma row_le (A : Matrix I I K) (i : I) : ht v (A i) ≤ op v A :=
  ht_le v (fun j => entry_le v (fun ij : I×I => A ij.1 ij.2) (i,j))

lemma mulVec_le (A : Matrix I I K) (x : I → K) : ht v (A *ᵥ x) ≤ op v A * ht v x := by
  apply ht_le
  intro i
  exact (dot_le v (A i) x).trans (mul_le_mul_of_nonneg_right (row_le v A i) zero_le)

lemma maxrow (A : Matrix I I K) : ∃ i j, ht v (A i) = op v A ∧ v (A i j) = op v A := by
  obtain ⟨⟨i,j⟩, h⟩ := attains v (fun ij : I×I => A ij.1 ij.2)
  exact ⟨i,j,(row_le v A i).antisymm (by change _ = op v A at h; rw [←h]; exact entry_le v (A i) j), h⟩

/-- Either `A` differs from an isometry by a scalar (its lattice is homothetic
to the standard one), or TWO fixed residue hyperplanes, one in each frame,
cover all rays. The choice of the two normals is independent of the ray. -/
theorem two_frame [DecidableEq I] (A B : Matrix I I K) (hBA : B * A = 1) :
    (∃ a : K, a ≠ 0 ∧ ∀ x : I → K, ht v (A *ᵥ x) = v a * ht v x) ∨
      ∃ u w : I → K, u ≠ 0 ∧ w ≠ 0 ∧
        ∀ x : I → K, x ≠ 0 → RedHyper v u x ∨ RedHyper v w (A *ᵥ x) := by
  classical
  have hInv (x : I → K) : B *ᵥ (A *ᵥ x) = x := by simp [Matrix.mulVec_mulVec, hBA]
  have hlow (x : I → K) : ht v x ≤ op v B * ht v (A *ᵥ x) := by
    simpa only [hInv] using mulVec_le v B (A *ᵥ x)
  let z : I → K := fun _ => 1
  have hz : z ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary I))
  have hprod : 1 ≤ op v B * op v A := by
    have hh := (hlow z).trans (mul_le_mul_of_nonneg_left (mulVec_le v A z) (zero_le : 0 ≤ op v B))
    rw [← mul_assoc] at hh
    exact le_of_mul_le_mul_right (show 1 * ht v z ≤ _ by simpa only [one_mul] using hh) (ht_pos v hz)
  have hnonz : op v B ≠ 0 ∧ op v A ≠ 0 := by
    constructor <;> rintro h <;> simp [h] at hprod
  obtain ⟨i,j,hi,hij⟩ := maxrow v A
  obtain ⟨k,_,hk,_⟩ := maxrow v B
  rcases hprod.eq_or_lt with heq|hlt
  · left
    refine ⟨A i j, ?_, ?_⟩
    · intro h; exact hnonz.2 (by simp [hij.symm,h])
    · intro x; rw [hij]; apply (mulVec_le v A x).antisymm
      apply le_of_mul_le_mul_left (a := op v B)
      · simpa only [← mul_assoc, ← heq, one_mul] using hlow x
      · exact zero_lt_iff.mpr hnonz.1
  · right
    refine ⟨A i,B k, ?_, ?_, ?_⟩
    · intro h; exact hnonz.2 (by rw [← hi, h, ht_zero])
    · intro h; exact hnonz.1 (by rw [← hk, h, ht_zero])
    · intro x hx
      by_contra! h
      rcases h with ⟨h₁,h₂⟩
      change ¬ v (A i ⬝ᵥ x) < _ at h₁
      change ¬ v (B k ⬝ᵥ (A *ᵥ x)) < _ at h₂
      have ha : ht v (A *ᵥ x) = op v A * ht v x :=
        (mulVec_le v A x).antisymm (hi ▸ (not_lt.mp h₁).trans (entry_le v (A *ᵥ x) i))
      have hb : op v B * ht v (A *ᵥ x) ≤ ht v x := by
        rw [← hk]
        exact (not_lt.mp h₂).trans ((entry_le v (B *ᵥ (A *ᵥ x)) k).trans_eq (congrArg (ht v) (hInv x)))
      rw [ha, ← mul_assoc] at hb
      exact (lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hlt (ht_pos v hx)) hb).false

open Classical in
/-- The balance condition for a finite catalogue of sites, formulated on the
residue field. Intermediate APIs use actual `Finset` labels, allowing
multiplicity in the rays. -/
def Balanced {α : Type*} (C : Finset α) (P : α → I → K) : Prop :=
  ∀ u : I → IsLocalRing.ResidueField v.integer, u ≠ 0 →
    2 * ({a ∈ C | u ⬝ᵥ reduced v (P a) = 0}).card < C.card

/-- Balanced catalogues exclude the two-hyperplane covering alternative
simultaneously at the two frames. It is enough to apply this to any one
sufficiently large window in the eventual balanced regime. -/
theorem homothetic_of_balanced [DecidableEq I] {α : Type*} (C : Finset α)
    (P : α → I → K) (hP : ∀ a ∈ C, P a ≠ 0) (A B : Matrix I I K) (hBA : B * A = 1)
    (hC : Balanced v C P) (hC' : Balanced v C (fun a => A *ᵥ P a)) :
    ∃ s : K, s ≠ 0 ∧ ∀ x : I → K, ht v (A *ᵥ x) = v s * ht v x := by
  classical
  rcases two_frame v A B hBA with good | ⟨u,w,hu,hw,cover⟩
  · exact good
  · exfalso
    let F := fun a => reduced v u ⬝ᵥ reduced v (P a) = 0
    let G := fun a => reduced v w ⬝ᵥ reduced v (A *ᵥ P a) = 0
    have hsub : C ⊆ C.filter F ∪ C.filter G := by
      intro a ha
      rcases cover _ (hP a ha) with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,(redHyper_iff v hu (hP a ha)).mp h⟩)
      · have hA : A *ᵥ P a ≠ 0 := by
          intro he; apply hP a ha
          simpa [Matrix.mulVec_mulVec, hBA] using congrArg (B.mulVec) he
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,(redHyper_iff v hw hA).mp h⟩)
    have hN := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hF : 2 * (C.filter F).card < C.card := hC _ (reduced_ne v hu)
    have hG : 2 * (C.filter G).card < C.card := hC' _ (reduced_ne v hw)
    omega

end Erdos101.LocalGauge26
#print axioms Erdos101.LocalGauge26.two_frame
#print axioms Erdos101.LocalGauge26.homothetic_of_balanced
