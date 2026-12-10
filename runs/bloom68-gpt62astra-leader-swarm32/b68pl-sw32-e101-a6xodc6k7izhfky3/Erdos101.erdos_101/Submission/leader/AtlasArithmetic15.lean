import Submission.LocalGauge26
import Submission.AdelicTransfer20
import Submission.WeightedAtlas

/-! # An actual finite-catalogue certificate for an arbitrary lattice mask

An operator inequality for the finite valuations suffices for a two-colour dichotomy. No
Smith normal form, residue-field embeddings or measurable family of lattices are needed. -/

namespace Erdos101.AtlasArithmetic15
open Function Filter Set Submodule Matrix IsDedekindDomain
open LocalGauge26 WeightedAtlas
open scoped BigOperators
noncomputable section
variable {K Γ D X : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Fintype D] [Nonempty D]
variable (v : Valuation K Γ)

lemma hit_eq (x y : D → K) : RedHyper v x y ↔ SeedReduction20.Hit v x y := by
  constructor
  · rintro h; obtain ⟨i,hi⟩ := attains v x; obtain ⟨j,hj⟩ := attains v y
    exact ⟨i,j,by simpa only [hi,hj,RedHyper] using h⟩
  · rintro ⟨i,j,h⟩; exact h.trans_le (by gcongr <;> apply entry_le)

lemma ht_smul (a : K) (x : D → K) : ht v (a • x) = v a * ht v x := by
  obtain ⟨i,hi⟩ := attains v x
  apply le_antisymm (ht_le v fun j ↦ by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]; gcongr; exact entry_le v x j)
  simpa only [Pi.smul_apply,smul_eq_mul,map_mul,hi] using entry_le v (a • x) i

lemma red_smul (a : Kˣ) (h x : D → K) : RedHyper v h (a • x) ↔ RedHyper v h x := by
  change RedHyper v h ((a:K) • x) ↔ _
  simp only [RedHyper,ht_smul,dotProduct_smul,smul_eq_mul,map_mul,mul_left_comm (ht v h),
    mul_lt_mul_iff_right₀ (v.pos_iff.mpr a.ne_zero)]

theorem lift_normal (u : D → IsLocalRing.ResidueField v.integer) (hu : u ≠ 0) :
    ∃ h : D → K, h ≠ 0 ∧ ∀ x : D → K, x ≠ 0 →
      (u ⬝ᵥ reduced v x = 0 ↔ RedHyper v h x) := by
  classical
  choose r hr using fun i ↦ IsLocalRing.residue_surjective (u i)
  let h : D → K := fun i ↦ (r i : K)
  have hv (i) : v (h i) ≤ 1 := (v.mem_integer_iff _).mp (r i).2
  have ht : ht v h = 1 := by
    apply (ht_le v hv).antisymm
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    change u i ≠ 0 at hi
    have hunit : IsUnit (r i) := by
      by_contra hn; apply hi; rw [← hr,IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal]
      exact mem_nonunits_iff.mpr hn
    have hone : v (h i) = 1 := (Valuation.Integers.isUnit_iff_valuation_eq_one <| Valuation.integer.integers v).mp hunit
    exact hone ▸ entry_le v h i
  refine ⟨h,fun he ↦ (one_ne_zero : (1:Γ) ≠ 0) (by simpa [he] using ht.symm),fun x hx ↦ ?_⟩
  have he : (r ⬝ᵥ primitive v x : v.integer).val = h ⬝ᵥ x / x (pivot v x) := by
    change v.integer.subtype (∑ i, r i * primitive v x i) = _
    simp only [map_sum,map_mul,h,Subring.subtype_apply,primitive,dotProduct,Finset.sum_div,mul_div_assoc]
  have hr' : IsLocalRing.residue v.integer (r ⬝ᵥ primitive v x) = u ⬝ᵥ reduced v x := by
    simp only [dotProduct,map_sum,map_mul,hr,reduced]
  rw [← hr',IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one,he,v.map_div,pivot_val,
    div_lt_one₀ (ht_pos v hx),RedHyper,ht,one_mul]

theorem switched_side (A : Matrix D D K) (ha : A ≠ 0) (h : D → K) (hh : h ≠ 0) :
    ∃ w : D → K, w ≠ 0 ∧ ((∀ x, x ≠ 0 → RedHyper v h (A *ᵥ x) → RedHyper v w x) ∨
      (∀ x, x ≠ 0 → ¬ RedHyper v h (A *ᵥ x) → RedHyper v w x)) := by
  classical
  have hp : 0 < op v A := ht_pos v (by intro he; apply ha; ext i j; exact congrFun he (i,j))
  have hs : ht v (h ᵥ* A) ≤ ht v h * op v A := ht_le v fun i ↦
    (dot_le v h (fun j ↦ A j i)).trans <| mul_le_mul_of_nonneg_left
      (ht_le v fun j ↦ entry_le v (fun ij : D × D ↦ A ij.1 ij.2) (j,i)) zero_le
  rcases hs.eq_or_lt with he|hl
  · refine ⟨h ᵥ* A,fun h0 ↦ (mul_pos (ht_pos v hh) hp).ne' (by rw [← he,h0,ht_zero]),Or.inl ?_⟩
    intro x _ hx; change v ((h ᵥ* A) ⬝ᵥ x) < _
    rw [← dotProduct_mulVec,he,mul_assoc]
    exact hx.trans_le <| mul_le_mul_of_nonneg_left (mulVec_le v A x) zero_le
  · obtain ⟨i,j,hr,hij⟩ := maxrow v A
    refine ⟨A i,fun hz ↦ hp.ne' (by rw [← hr,hz,ht_zero]),Or.inr ?_⟩
    intro x hx hout
    have hle : ht v h * ht v (A *ᵥ x) ≤ v ((h ᵥ* A) ⬝ᵥ x) := by
      rw [← dotProduct_mulVec]; exact not_lt.mp hout
    have hlt : ht v (A *ᵥ x) < op v A * ht v x := by
      apply lt_of_mul_lt_mul_left (a := ht v h) _ zero_le
      rw [← mul_assoc]
      exact (hle.trans (dot_le v _ _)).trans_lt (mul_lt_mul_of_pos_right hl (ht_pos v hx))
    change v ((A i) ⬝ᵥ x) < ht v (A i) * ht v x
    rw [hr]; exact (entry_le v (A *ᵥ x) i).trans_lt hlt

theorem local_dichotomy (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (E : Finset X) (q : X → D → K) : ∀ᶠ p : HeightOneSpectrum R in cofinite,
      ∀ (A : Matrix D D K), A ≠ 0 → ∀ (h : D → K), h ≠ 0 → ∃ S : Submodule K (D → K), S ≠ ⊤ ∧
        ((∀ i ∈ E, q i ≠ 0 → RedHyper (p.valuation K) h (A *ᵥ q i) → q i ∈ S) ∨
         (∀ i ∈ E, q i ≠ 0 → ¬ RedHyper (p.valuation K) h (A *ᵥ q i) → q i ∈ S)) := by
  filter_upwards [SeedReduction20.adic_seed R E q] with p hp
  intro A ha h hh
  obtain ⟨w,hw,hi⟩ := switched_side (p.valuation K) A ha h hh
  exact ⟨_,hp w hw,hi.imp (fun H i hie hq he ↦ subset_span ⟨i,⟨hie,(hit_eq _ _ _).1 (H _ hq he)⟩,rfl⟩)
    (fun H i hie hq he ↦ subset_span ⟨i,⟨hie,(hit_eq _ _ _).1 (H _ hq he)⟩,rfl⟩)⟩

theorem binary_cert {V : Type*} [AddCommGroup V] [Module K V]
    (P : Finset X) (q : X → V) (mask : X → Prop) (S : Submodule K V) (hs : S ≠ ⊤)
    (h : (∀ x ∈ P, mask x → q x ∈ S) ∨ (∀ x ∈ P, ¬ mask x → q x ∈ S)) :
    ∃ ct : WeightedAtlas.Certificate K K V K K X mask, ct.actual = q ∧ ct.host = P := by
  classical
  have span' (f : X → K) (hf : ∀ x ∈ P, f x = 0 → q x ∈ S) (h1 : ∀ x, f x ≠ 0 → f x = 1)
      (t : Finset X) (ht : t ⊆ P) (hsp : span K (q '' (t : Set X)) = ⊤) :
      span K (f '' (t : Set X)) = ⊤ := by
    have hn : ∃ x ∈ t, q x ∉ S := by
      by_contra! hz; apply hs; apply top_unique
      rw [← hsp,span_le]; exact fun _ ⟨x,hx,he⟩ ↦ he ▸ hz x hx
    obtain ⟨x,hx,hn⟩ := hn; have hfx := h1 x (fun he ↦ hn (hf x (ht hx) he))
    apply top_unique; intro a _; have hA := (span K (f '' (t : Set X))).smul_mem a (subset_span ⟨x,hx,rfl⟩)
    simpa [hfx] using hA
  rcases h with hi|ho
  · refine ⟨⟨P,q,(fun x ↦ if mask x then 0 else 1),.id,.id,(fun he ↦ one_ne_zero (LinearMap.congr_fun he 1)),?_,?_⟩,rfl,rfl⟩
    · intro x hx he; by_cases hm : mask x <;> simp_all
    · exact span' _ (fun x hx H ↦ hi x hx (by simpa using H)) (fun x ↦ by by_cases hh : mask x <;> simp [hh])
  · refine ⟨⟨P,q,(fun x ↦ if mask x then 1 else 0),.id,0,(fun he ↦ one_ne_zero (LinearMap.congr_fun he 1)),?_,?_⟩,rfl,rfl⟩
    · intro x hx he; by_cases hm : mask x <;> simp_all
    · exact span' _ (fun x hx H ↦ ho x hx (by simpa using H)) (fun x ↦ by by_cases hh : mask x <;> simp [hh])
end
end Erdos101.AtlasArithmetic15
