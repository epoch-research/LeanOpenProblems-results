import Submission.Proof.Work.QuadricRank

/-! # Canonical pieces in a proper linear cut of a quadric -/

noncomputable section
namespace Erdos1083.QuadricCore
open Module LinearMap Submodule

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- Decomposition along a covector: if the kernel is totally null, the form has
polar rank at most two (without positive- or negative-definiteness assumptions). -/
theorem rank_le_two_of_null_kernel (B : LinearMap.BilinForm K V)
    (l : V →ₗ[K] K) (hl : l ≠ 0) (hz : TotallyNull B l.ker) :
    finrank K B.range ≤ 2 := by
  classical
  obtain ⟨u,hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hl 1
  let p (v : V) := v - l v • u
  have hp (v : V) : p v ∈ l.ker := by change l (v - l v • u) = 0; simp [hu]
  let A : Finset (Module.Dual K V) := {B u,l}
  let T := Submodule.span K (A : Set (Module.Dual K V))
  have hT : B.range ≤ T := by
    rintro _ ⟨x,rfl⟩
    have decomp : B x = l x • B u + (B x u - l x * B u u) • l := by
      ext y
      have h := hz _ (hp x) _ (hp y)
      simp only [p,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      linear_combination h
    rw [decomp]
    exact T.add_mem (T.smul_mem _ (Submodule.subset_span (by simp [A])))
      (T.smul_mem _ (Submodule.subset_span (by simp [A])))
  exact (Submodule.finrank_mono hT).trans ((finrank_span_finset_le_card A).trans (Finset.card_le_two ..))

variable [FiniteDimensional K V]

omit [CharZero K] in
/-- All covector kernels have the expected codimension when properly cut. -/
theorem ker_finrank_of_ne_zero {l : V →ₗ[K] K} (h : l ≠ 0) :
    finrank K l.ker + 1 = finrank K V := by
  have he := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr h)] at he
  simpa [add_comm] using he

/-- Proper hyperplane cut of a canonical irreducible quadric: either the restricted
form is another good quadric, or the whole rational null trace in the kernel is exactly
one or two totally null subspaces of dimension at most `dim V - 2`. The cut ambient
space itself has dimension `dim V - 1` by `ker_finrank_of_ne_zero`. -/
theorem Good.hyperplane_cut {B : LinearMap.BilinForm K V} (H : Good B) (hs : B.IsSymm)
    {l : V →ₗ[K] K} (hl : l ≠ 0) :
    Nonempty (Good (B.restrict l.ker)) ∨
      ∃ T : Finset (Submodule K l.ker), T.card ≤ 2 ∧
        (∀ L ∈ T, TotallyNull (B.restrict l.ker) L ∧ finrank K L + 2 ≤ finrank K V) ∧
        (∀ x : l.ker, B x x = 0 ↔ ∃ L ∈ T, x ∈ L) := by
  classical
  let C := B.restrict l.ker
  have hsym : LinearMap.BilinForm.IsSymm C := ⟨fun x y => hs.eq x.val y.val⟩
  have diml := ker_finrank_of_ne_zero hl
  rcases classification C hsym with h0 | h1 | h2
  · right
    have hne : C ≠ 0 := by
      intro hc
      have hnull : TotallyNull B l.ker := fun x hx y hy => by
        change C ⟨x,hx⟩ ⟨y,hy⟩ = 0
        rw [hc]
        rfl
      exact (by omega : ¬ 3 ≤ 2) ((H.finrank_range_ge hs).trans (rank_le_two_of_null_kernel B l hl hnull))
    have hr := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (fun ht => hne (LinearMap.ker_eq_top.mp ht)))
    have hr' : finrank K C.ker < finrank K l.ker := by simpa using hr
    refine ⟨{C.ker},by simp,?_,?_⟩
    · intro L hL
      obtain rfl := Finset.mem_singleton.mp hL
      exact ⟨fun x hx y _ => DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y,by omega⟩
    · intro x
      change x ∈ cone C ↔ _
      rw [h0]
      simp
  · right
    obtain ⟨L,M,_,hL,hM,dl,dm,he⟩ := h1
    refine ⟨{L,M},Finset.card_le_two ..,?_,?_⟩
    · intro S hS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact ⟨hL,by omega⟩
      · exact ⟨hM,by omega⟩
    · intro x
      change x ∈ cone C ↔ _
      rw [he]
      simp
  · exact Or.inl h2

end Erdos1083.QuadricCore
