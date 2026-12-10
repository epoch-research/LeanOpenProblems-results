import Submission.Proof.Work.QuadricCore

/-! # Rank certificates for canonical quadric sections -/

noncomputable section
namespace Erdos1083.QuadricCore
open LinearMap Submodule Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]


/-- A factored quadratic form, in the two-hyperplane branch, has polar rank at most two. -/
theorem Pair.finrank_range_le_of_factor {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm)
    (h : ∀ x, B x x = 2 * B H.e x * B H.f x) : finrank K B.range ≤ 2 := by
  classical
  let cols : Finset (Module.Dual K V) := {B H.e, B H.f}
  let T := Submodule.span K (cols : Set (Module.Dual K V))
  have hT (x : V) : B x = B H.e x • B H.f + B H.f x • B H.e := by
    ext y
    have hxy := h (x+y)
    simp only [map_add,LinearMap.add_apply,hs.eq y x] at hxy
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linear_combination (hxy - h x - h y)/2
  have hsub : B.range ≤ T := by
    rintro _ ⟨x,rfl⟩
    rw [hT x]
    exact T.add_mem (T.smul_mem _ (Submodule.subset_span (by simp [cols])))
      (T.smul_mem _ (Submodule.subset_span (by simp [cols])))
  exact (Submodule.finrank_mono hsub).trans ((finrank_span_finset_le_card cols).trans
    (Finset.card_le_two ..))

/-- On any form admitting a hyperbolic pair, polar rank at least three suffices for
canonical good type. -/
theorem Pair.good_of_finrank_range {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm)
    (h : 3 ≤ finrank K B.range) : Nonempty (Good B) := by
  apply (H.factor_or_good hs).resolve_left
  exact fun hf => (by omega : ¬ 3 ≤ 2) (h.trans (H.finrank_range_le_of_factor hs hf))

private theorem has_anisotropic (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (h : 1 ≤ finrank K B.range) : ∃ v, B v v ≠ 0 := by
  by_contra! hn
  have hh := totallyNull_of_nulls hs (S := ⊤) (fun v _ => hn v)
  have h0 : B = 0 := by ext x y; exact hh x trivial y trivial
  rw [h0,LinearMap.range_zero,finrank_bot] at h
  omega

private theorem has_anisotropic_normal (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (h : 2 ≤ finrank K B.range) (a : V) (ha : B a a ≠ 0) :
    ∃ v, B a v = 0 ∧ B v v ≠ 0 := by
  by_contra! hn
  let p (x : V) := x - (B a x / B a a) • a
  have hk (x : V) : p x ∈ (B a).ker := by
    change B a (x - (B a x/B a a) • a) = 0
    simp [ha]
  have hh := totallyNull_of_nulls hs (S := (B a).ker) (fun x hx => hn x hx)
  have hs' : B.range ≤ (K ∙ B a) := by
    rintro _ ⟨x,rfl⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨B a x / B a a, ?_⟩
    ext y
    have h0 := hh _ (hk x) _ (hk y)
    simp only [p,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hs.eq x a] at h0 ⊢
    field_simp at h0 ⊢
    linear_combination -h0
  have hhL : finrank K (K ∙ B a) ≤ 1 := by
    rw [finrank_span_singleton (show B a ≠ 0 from fun ht => ha (DFunLike.congr_fun ht a))]
  have hl := (Submodule.finrank_mono hs').trans hhL
  omega

/-- Over an algebraically closed field a symmetric form of polar rank at least two
already admits a hyperbolic pair. -/
theorem pair_of_finrank_two [IsAlgClosed K] (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (h : 2 ≤ finrank K B.range) : Nonempty (Pair B) := by
  have h1 := has_anisotropic B hs (by omega)
  obtain ⟨a,ha⟩ := h1
  obtain ⟨v,hav,hv⟩ := has_anisotropic_normal B hs h a ha
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(B a a) / B v v) (n := 2) (by decide)
  have hm := (eq_div_iff hv).mp hc
  let p := a + c • v
  have hpp : B p p = 0 := by
    simp only [p,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
      hs.eq v a,hav]
    linear_combination hm
  apply (nulls_eq_radical_or_pair B hs).resolve_left
  intro eqK
  have hk : p ∈ (B.ker : Set V) := by rw [← eqK]; exact hpp
  have he := DFunLike.congr_fun (LinearMap.mem_ker.mp hk) a
  exact ha (by simpa [p,hs.eq v a,hav] using he)

/-- Rank-only criterion for an irreducible, spanning quadric type over an algebraic
closure. In particular it applies after generic ordinary linear sections. -/
theorem good_of_finrank_three [IsAlgClosed K] (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (h : 3 ≤ finrank K B.range) : Nonempty (Good B) := by
  obtain ⟨H⟩ := pair_of_finrank_two B hs (by omega)
  exact H.good_of_finrank_range hs h

end Erdos1083.QuadricCore
