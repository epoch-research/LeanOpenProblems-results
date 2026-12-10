import Submission.Proof.Work.RealCoordRank
import Submission.Proof.Work.RQERankLocus
import Submission.Proof.Work.RQEUniversal

/-! # Uniform real format of the secant bad locus

`bad B Y j` tests a point in the original ambient coordinates. Its witness is an
arbitrary real subspace of dimension at most `finrank (span Y) - 2`, with the
**untruncated** codimension condition `finrank H + 2 ≤ finrank (span Y)`.
Neither membership of the test point in `Y` nor normalization of that point is imposed.
-/

noncomputable section
namespace Erdos1083.SecantBad

open Module RealRank RQE MvPolynomial

variable {N : Type*} [Fintype N]



def badWithBudget (B : LinearMap.BilinForm ℝ (N → ℝ)) (Y : Set (N → ℝ)) (j m : ℕ) :
    Set (N → ℝ) :=
  {p | B p p = 0 ∧ ∃ H : Submodule ℝ (N → ℝ), finrank ℝ H + 2 ≤ m ∧
    j - 1 ≤ dim {x | x ∈ Y ∧ x ∈ H ∧ B x p = 0}}


def bad (B : LinearMap.BilinForm ℝ (N → ℝ)) (Y : Set (N → ℝ)) (j : ℕ) : Set (N → ℝ) :=
  badWithBudget B Y j (finrank ℝ (Submodule.span ℝ Y))

theorem mem_bad {B : LinearMap.BilinForm ℝ (N → ℝ)} {Y : Set (N → ℝ)} {j : ℕ} {p : N → ℝ} :
    p ∈ bad B Y j ↔ B p p = 0 ∧ ∃ H : Submodule ℝ (N → ℝ),
      finrank ℝ H + 2 ≤ finrank ℝ (Submodule.span ℝ Y) ∧
      j - 1 ≤ dim {x | x ∈ Y ∧ x ∈ H ∧ B x p = 0} := Iff.rfl


theorem smul_mem_badWithBudget {B : LinearMap.BilinForm ℝ (N → ℝ)} {Y : Set (N → ℝ)}
    {j m : ℕ} {p : N → ℝ} (c : ℝ) (hp : p ∈ badWithBudget B Y j m) :
    c • p ∈ badWithBudget B Y j m := by
  obtain ⟨hpp, H, hH, hr⟩ := hp
  refine ⟨by simp [hpp], H, hH, hr.trans (Finset.sup_mono (active_mono ?_))⟩
  rintro x ⟨hx, hxH, hxp⟩
  exact ⟨hx, hxH, by simp [hxp]⟩

theorem smul_mem_bad {B : LinearMap.BilinForm ℝ (N → ℝ)} {Y : Set (N → ℝ)}
    {j : ℕ} {p : N → ℝ} (c : ℝ) (hp : p ∈ bad B Y j) : c • p ∈ bad B Y j :=
  smul_mem_badWithBudget c hp








private def rowSpan {r : ℕ} (A : Fin r × N → ℝ) : Submodule ℝ (N → ℝ) :=
  Submodule.span ℝ (Set.range (Function.curry A))

omit [Fintype N] in
private theorem finrank_rowSpan_le {r : ℕ} (A : Fin r × N → ℝ) : finrank ℝ (rowSpan A) ≤ r :=
  (finrank_range_le_card (R := ℝ) (Function.curry A)).trans_eq (Fintype.card_fin r)

private theorem exists_rowSpan (H : Submodule ℝ (N → ℝ)) :
    ∃ A : Fin (finrank ℝ H) × N → ℝ, rowSpan A = H := by
  let e := Module.finBasis ℝ H
  refine ⟨Function.uncurry (H.subtype ∘ e), ?_⟩
  change Submodule.span ℝ (Set.range (H.subtype ∘ e)) = H
  rw [Set.range_comp, Submodule.span_image, e.span_eq, Submodule.map_subtype_top]

omit [Fintype N] in
private theorem mem_rowSpan_iff {r : ℕ} (A : Fin r × N → ℝ) (x : N → ℝ) :
    x ∈ rowSpan A ↔ ∃ c : Fin r → ℝ, ∀ i, ∑ t, c t * A (t, i) = x i := by
  rw [rowSpan, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.curry_apply]

private theorem mem_badWithBudget_iff_rows (B : LinearMap.BilinForm ℝ (N → ℝ))
    (Y : Set (N → ℝ)) (j m : ℕ) (p : N → ℝ) :
    p ∈ badWithBudget B Y j m ↔ B p p = 0 ∧ ∃ r : Fin (Fintype.card N + 1),
      r.val + 2 ≤ m ∧ ∃ A : Fin r.val × N → ℝ,
        j - 1 ≤ dim {x | x ∈ Y ∧ x ∈ rowSpan A ∧ B x p = 0} := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨H, hH, hr⟩
    have hle : finrank ℝ H ≤ Fintype.card N := by simpa only [finrank_pi] using H.finrank_le
    obtain ⟨A, hA⟩ := exists_rowSpan H
    exact ⟨⟨_, Nat.lt_succ_of_le hle⟩, hH, A, hA.symm ▸ hr⟩
  · rintro ⟨r, hr, A, hA⟩
    exact ⟨rowSpan A, (Nat.add_le_add_right (finrank_rowSpan_le A) 2).trans hr, hA⟩





omit [Fintype N] in
private theorem projection_reindex {I J : Type*} (e : I ≃ J) (f : J → N) (S : Set (N → ℝ)) :
    (interior (project (f ∘ e) S)).Nonempty ↔ (interior (project f S)).Nonempty := by
  let h := (Homeomorph.piCongrLeft (Y := fun _ : J => ℝ) e).symm
  have he : project (f ∘ e) S = h '' project f S := by
    unfold project
    rw [Set.image_image]
    rfl
  rw [he, ← h.image_interior, Set.image_nonempty]

private theorem rankGE_iff_active {I : Type*} (P : (I ⊕ N → ℝ) → Prop) (a : I → ℝ) (k : ℕ) :
    RankGE P k a ↔ ∃ J ∈ active (fiberSet P a), J.card = k := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let J := Finset.univ.map f
    let e : Fin k ≃ J := (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := Fin k))).symm.trans
      (Finset.equivMap f Finset.univ)
    refine ⟨J, mem_active.mpr ?_, by simp [J]⟩
    exact (projection_reindex e Subtype.val _).mp hf
  · rintro ⟨J, hJ, rfl⟩
    let e := J.equivFin.symm
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    exact (projection_reindex e Subtype.val _).mpr (mem_active.mp hJ)

private abbrev ZR := Int.castRingHom ℝ



private theorem semialgebraic_dim_test {I : Type*} {P : (I ⊕ N → ℝ) → Prop}
    (hP : Semialgebraic ZR P) (t : I) :
    Semialgebraic ZR (fun a => a t ≤ (dim (fiberSet P a) : ℝ)) := by
  classical
  have leConst (n : ℕ) : Semialgebraic ZR (fun a : I → ℝ => a t ≤ (n : ℝ)) := by
    simpa only [eval₂_X, eval₂_natCast] using
      Semialgebraic.poly_le ZR (X t) (n : MvPolynomial I ℤ)
  have h := (leConst 0).or ZR (Semialgebraic.finite_ex ZR fun k : Fin (Fintype.card N + 1) =>
    (leConst k.val).and ZR (hP.rankGE ZR k.val))
  apply h.congr ZR
  intro a
  constructor
  · rintro (hz | ⟨k, hk, hr⟩)
    · exact hz.trans (by exact_mod_cast Nat.zero_le _)
    · obtain ⟨J,hJ,hc⟩ := (rankGE_iff_active P a k).mp hr
      exact hk.trans (by exact_mod_cast (hc ▸ Finset.le_sup (f := Finset.card) hJ : k.val ≤ _))
  · intro hd
    by_cases ha : (active (fiberSet P a)).Nonempty
    · obtain ⟨J,hJ,hmax⟩ := (active (fiberSet P a)).exists_mem_eq_sup ha Finset.card
      refine Or.inr ⟨⟨J.card, Nat.lt_succ_of_le J.card_le_univ⟩, ?_,
        (rankGE_iff_active P a _).mpr ⟨J, hJ, rfl⟩⟩
      exact hd.trans_eq (congrArg Nat.cast hmax)
    · exact Or.inl (by simpa only [dim, Finset.not_nonempty_iff_eq_empty.mp ha, Finset.sup_empty,
        Nat.bot_eq_zero] using hd)




private def pairValue (M : N → N → ℝ) (x p : N → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * p j

private theorem pairValue_toMatrix' [DecidableEq N] (B : LinearMap.BilinForm ℝ (N → ℝ))
    (x p : N → ℝ) : pairValue (LinearMap.BilinForm.toMatrix' B) x p = B x p := by
  calc
    _ = Matrix.toBilin' (LinearMap.BilinForm.toMatrix' B) x p := (Matrix.toBilin'_apply _ x p).symm
    _ = _ := by rw [Matrix.toBilin'_toMatrix']

private def linearValue (L x : N → ℝ) : ℝ := ∑ i, x i * L i

private theorem linearValue_coeff (ℓ : (N → ℝ) →ₗ[ℝ] ℝ) (x : N → ℝ) :
    linearValue (fun i => ℓ (Pi.basisFun ℝ N i)) x = ℓ x := by
  simpa only [linearValue, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using
    congrArg ℓ ((Pi.basisFun ℝ N).sum_repr x)

private theorem sa_support {E : Type*} {b : ℕ} (code : Slots N b → E) (x : N → E) :
    Semialgebraic ZR (fun v => v ∘ x ∈ fiberSet (universal N b) (v ∘ code)) := by
  apply ((semialgebraic_universal N b).reindex ZR (Sum.elim code x)).congr ZR
  intro v
  apply iff_of_eq (congrArg (universal N b) ?_)
  funext i
  cases i <;> rfl

private theorem sa_pair {E : Type*} (M : N → N → E) (x p : N → E) :
    Semialgebraic ZR (fun v => pairValue (fun i j => v (M i j)) (v ∘ x) (v ∘ p) = 0) := by
  apply (Semialgebraic.poly_eq ZR (∑ i, ∑ j,
    (X (x i) * X (M i j) * X (p j) : MvPolynomial E ℤ)) 0).congr ZR
  intro v
  change (eval₂Hom ZR v (∑ i, ∑ j, _) = eval₂Hom ZR v 0) ↔ _
  simp only [map_sum, map_zero, map_mul, eval₂Hom_X', pairValue, Function.comp_apply]

private theorem sa_level {E : Type*} (L x : N → E) (s : E) :
    Semialgebraic ZR (fun v => linearValue (v ∘ L) (v ∘ x) = v s) := by
  apply (Semialgebraic.poly_eq ZR (∑ i, (X (x i) * X (L i) : MvPolynomial E ℤ)) (X s)).congr ZR
  intro v
  change (eval₂Hom ZR v (∑ i, _) = eval₂Hom ZR v (X s)) ↔ _
  simp only [map_sum, map_mul, eval₂Hom_X', linearValue, Function.comp_apply]

private theorem sa_rowSpan {E : Type*} {r : ℕ} (rows : Fin r × N → E) (x : N → E) :
    Semialgebraic ZR (fun v => v ∘ x ∈ rowSpan (v ∘ rows)) := by
  have hc : Semialgebraic ZR (fun w : Fin r ⊕ E → ℝ => ∀ i : N,
      ∑ t, w (.inl t) * w (.inr (rows (t,i))) = w (.inr (x i))) := by
    apply Semialgebraic.finite_all
    intro i
    apply (Semialgebraic.poly_eq ZR (∑ t,
      (X (.inl t) * X (.inr (rows (t,i))) : MvPolynomial (Fin r ⊕ E) ℤ)) (X (.inr (x i)))).congr ZR
    intro w
    change (eval₂Hom ZR w (∑ t, _) = eval₂Hom ZR w (X _)) ↔ _
    simp only [map_sum, map_mul, eval₂Hom_X']
  exact (hc.exBlock ZR).congr ZR fun v => (mem_rowSpan_iff (v ∘ rows) (v ∘ x)).symm

private def sectionSet (S : Set (N → ℝ)) (M : N → N → ℝ) (p : N → ℝ) {r : ℕ}
    (A : Fin r × N → ℝ) : Set (N → ℝ) :=
  {x | x ∈ S ∧ x ∈ rowSpan A ∧ pairValue M x p = 0}


private theorem sa_exists_rows {E : Type*} {b : ℕ} (y : Slots N b → E) (M : N → N → E)
    (p : N → E) (t : E) (r : ℕ) :
    Semialgebraic ZR (fun v => ∃ A : Fin r × N → ℝ, v t ≤
      (dim (sectionSet (fiberSet (universal N b) (v ∘ y)) (fun i j => v (M i j)) (v ∘ p) A) : ℝ)) := by
  let I := (Fin r × N) ⊕ E
  let ext (s : E) : I ⊕ N := .inl (.inr s)
  let rows (s : Fin r × N) : I ⊕ N := .inl (.inl s)
  let P (v : I ⊕ N → ℝ) := v ∘ Sum.inr ∈ sectionSet
    (fiberSet (universal N b) (v ∘ ext ∘ y)) (fun i j => v (ext (M i j)))
    (v ∘ ext ∘ p) (v ∘ rows)
  have hP : Semialgebraic ZR P := (sa_support (ext ∘ y) Sum.inr).and ZR
    ((sa_rowSpan rows Sum.inr).and ZR (sa_pair (fun i j => ext (M i j)) Sum.inr (ext ∘ p)))
  exact (semialgebraic_dim_test hP (.inr t)).exBlock ZR



private inductive Param (N : Type*) [Fintype N] (b : ℕ) where
  | code (i : Slots N b)
  | entry (i j : N)
  | normal (i : N)
  | level | budget | threshold
  deriving Fintype

private def family (N : Type*) [Fintype N] (b : ℕ) (v : Param N b ⊕ N → ℝ) : Prop :=
  let a := v ∘ Sum.inl
  let p := v ∘ Sum.inr
  let M := fun i j => a (.entry i j)
  (pairValue M p p = 0 ∧ ∃ r : Fin (Fintype.card N + 1), ((r.val + 2 : ℕ) : ℝ) ≤ a .budget ∧
    ∃ A : Fin r.val × N → ℝ, a .threshold ≤
      (dim (sectionSet (fiberSet (universal N b) (a ∘ Param.code)) M p A) : ℝ)) ∧
  linearValue (a ∘ Param.normal) p = a .level

private theorem semialgebraic_family (N : Type*) [Fintype N] (b : ℕ) :
    Semialgebraic ZR (family N b) := by
  let M (i j : N) : Param N b ⊕ N := .inl (.entry i j)
  apply Semialgebraic.and
  · apply Semialgebraic.and
    · exact sa_pair M Sum.inr Sum.inr
    · apply Semialgebraic.finite_ex
      intro r
      apply Semialgebraic.and
      · apply (Semialgebraic.poly_le ZR ((r.val + 2 : ℕ) : MvPolynomial (Param N b ⊕ N) ℤ)
            (X (.inl .budget))).congr ZR
        intro v
        simp only [eval₂_natCast, eval₂_X, Function.comp_apply]
      · exact sa_exists_rows (Sum.inl ∘ Param.code) M Sum.inr (.inl .threshold) r.val
  · exact sa_level (Sum.inl ∘ Param.normal) Sum.inr (.inl .level)

private def params [DecidableEq N] {b : ℕ} (c : Slots N b → ℝ)
    (B : LinearMap.BilinForm ℝ (N → ℝ)) (j m : ℕ) (ℓ : (N → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) :
    Param N b → ℝ
  | .code i => c i
  | .entry i k => LinearMap.BilinForm.toMatrix' B i k
  | .normal i => ℓ (Pi.basisFun ℝ N i)
  | .level => s
  | .budget => m
  | .threshold => (j - 1 : ℕ)

private theorem fiber_family [DecidableEq N] {b : ℕ} (c : Slots N b → ℝ)
    (B : LinearMap.BilinForm ℝ (N → ℝ)) (j m : ℕ) (ℓ : (N → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) :
    fiberSet (family N b) (params c B j m ℓ s) =
      {p | p ∈ badWithBudget B (fiberSet (universal N b) c) j m ∧ ℓ p = s} := by
  ext p
  change family N b (Sum.elim (params c B j m ℓ s) p) ↔ _
  simp only [family, Function.comp_def, Sum.elim_inl, Sum.elim_inr, params, sectionSet,
    pairValue_toMatrix', linearValue_coeff, Nat.cast_le, Set.mem_ofPred_eq, mem_badWithBudget_iff_rows]





theorem uniform_badWithBudget_format (N : Type*) [Fintype N] (b : ℕ) :
    ∃ D : ℕ, ∀ (B : LinearMap.BilinForm ℝ (N → ℝ)) (Y : Set (N → ℝ)) (j m : ℕ),
      HasFormat (RingHom.id ℝ) Y b → HasFormat (RingHom.id ℝ) (badWithBudget B Y j m) D ∧
      ∀ ℓ : (N → ℝ) →ₗ[ℝ] ℝ,
        HasFormat (RingHom.id ℝ) {p | p ∈ badWithBudget B Y j m ∧ ℓ p = 1} D := by
  classical
  obtain ⟨D,hD⟩ := (semialgebraic_family N b).uniform_real_fiberDictionary ZR
  refine ⟨D, fun B Y j m hY => ?_⟩
  obtain ⟨c,hc⟩ := (hasFormat_iff_exists_code (RingHom.id ℝ) Y b).mp hY
  change fiberSet (universal N b) c = Y at hc
  have slice (ℓ : (N → ℝ) →ₗ[ℝ] ℝ) (s : ℝ) :
      HasFormat (RingHom.id ℝ) {p | p ∈ badWithBudget B Y j m ∧ ℓ p = s} D := by
    have h := hD (params c B j m ℓ s)
    rwa [fiber_family, hc] at h
  exact ⟨by simpa using slice 0 0, fun ℓ => slice ℓ 1⟩



theorem uniform_bad_format (N : Type*) [Fintype N] (b : ℕ) :
    ∃ D : ℕ, ∀ (B : LinearMap.BilinForm ℝ (N → ℝ)) (Y : Set (N → ℝ)) (j : ℕ),
      HasFormat (RingHom.id ℝ) Y b → HasFormat (RingHom.id ℝ) (bad B Y j) D ∧
      ∀ ℓ : (N → ℝ) →ₗ[ℝ] ℝ, HasFormat (RingHom.id ℝ) {p | p ∈ bad B Y j ∧ ℓ p = 1} D := by
  obtain ⟨D,hD⟩ := uniform_badWithBudget_format N b
  exact ⟨D, fun B Y j hY => hD B Y j (finrank ℝ (Submodule.span ℝ Y)) hY⟩

end Erdos1083.SecantBad
