import Submission.Proof.Work.RQETactic
import Submission.Proof.Work.RQERealRank

/-! # Uniform format for linear images and pulled-back walls

All matrices are allowed. Pulling back a native polynomial wall needs at most one extra test
in the input dictionary. For images we instead keep the input code and all matrix entries
free during real quantifier elimination. `traceImage` retains the label while projecting
its witness fiber; `firstOrder_projectedRank_qf` compiles its rank test with the threshold
itself free.
-/

noncomputable section

namespace Erdos1083.LinearGate6

open RQE MvPolynomial

variable {σ τ ρ ι : Type*}

section Wall

variable [Fintype σ]

private def rowForm (A : Matrix τ σ ℝ) (i : τ) : MvPolynomial σ ℝ :=
  ∑ j, C (A i j) * X j

/-- Substitute the row forms of `A` for the native variables of `p`. -/
def linearPullback (A : Matrix τ σ ℝ) (p : MvPolynomial τ ℝ) : MvPolynomial σ ℝ :=
  eval₂ C (rowForm A) p

@[simp] theorem eval_linearPullback (A : Matrix τ σ ℝ) (p : MvPolynomial τ ℝ) (x : σ → ℝ) :
    eval x (linearPullback A p) = eval (A.mulVec x) p := by
  rw [linearPullback, ← eval_assoc]
  apply congrArg (fun z : τ → ℝ => eval z p)
  funext i
  simp [rowForm, Matrix.mulVec_apply_eq_sum]

theorem totalDegree_linearPullback_le (A : Matrix τ σ ℝ) (p : MvPolynomial τ ℝ) :
    (linearPullback A p).totalDegree ≤ p.totalDegree := by
  classical
  have hrow (i : τ) : (rowForm A i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans (by simp)
  have hpow (i : τ) (e : ℕ) : (rowForm A i ^ e).totalDegree ≤ e :=
    (totalDegree_pow _ _).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left e (hrow i))
  rw [linearPullback, eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun i _ => hpow i (d i)).trans (le_totalDegree hd)

/-- One extra dictionary entry, including for singular `A` or an identically zero pullback. -/
theorem hasFormat_pullbackWall {S : Set (σ → ℝ)} {n d : ℕ}
    (hS : HasFormat (RingHom.id ℝ) S n) (A : Matrix τ σ ℝ)
    (p : MvPolynomial τ ℝ) (hp : p.totalDegree ≤ d) :
    HasFormat (RingHom.id ℝ) {x ∈ S | eval (A.mulVec x) p = 0} (max (n + 1) d) := by
  classical
  obtain ⟨T, hT⟩ := hS
  let q := linearPullback A p
  refine ⟨insert q T, ⟨(Finset.card_insert_le ..).trans
    ((Nat.succ_le_succ hT.card_le).trans (le_max_left ..)), ?_, ?_⟩⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact (totalDegree_linearPullback_le A p).trans (hp.trans (le_max_right ..))
    · exact (hT.degree_le r hr).trans ((Nat.le_succ n).trans (le_max_left ..))
  · intro x y hxy
    apply and_congr (hT.controls x y fun r hr => hxy r (Finset.mem_insert_of_mem hr))
    have he := hxy q (Finset.mem_insert_self ..)
    simp only [eval₂_id, q, eval_linearPullback] at he
    rw [← sign_eq_zero_iff, he, sign_eq_zero_iff]

/-- The budget precedes the support, the matrix, and every coefficient of the wall. -/
theorem uniform_pullbackWall_format (σ τ : Type*) [Fintype σ] (n d : ℕ) :
    ∃ B : ℕ, ∀ S : Set (σ → ℝ), HasFormat (RingHom.id ℝ) S n →
      ∀ (A : Matrix τ σ ℝ) (p : MvPolynomial τ ℝ), p.totalDegree ≤ d →
        HasFormat (RingHom.id ℝ) {x ∈ S | eval (A.mulVec x) p = 0} B :=
  ⟨max (n + 1) d, fun _ hS => hasFormat_pullbackWall hS⟩

end Wall

section Images

variable [Fintype σ] [Finite τ]

/-- A family of linear images with both the support parameters and the matrix entries free. -/
def imageFamily (P : Set (ρ ⊕ σ → ℝ)) : Set ((ρ ⊕ (τ × σ)) ⊕ τ → ℝ) :=
  {w | w ∘ Sum.inr ∈ (Matrix.of fun i j => w (.inl (.inr (i, j)))).mulVec ''
    fiberSet P (fun r => w (.inl (.inl r)))}

/-- Eliminate only the preimage witness, not the matrix or the code of the support. -/
theorem semialgebraic_imageFamily {K : Type*} [CommRing K] (h : K →+* ℝ)
    {P : Set (ρ ⊕ σ → ℝ)} (hP : Semialgebraic h P) :
    Semialgebraic h (imageFamily (τ := τ) P) := by
  change Semialgebraic h (fun w : (ρ ⊕ (τ × σ)) ⊕ τ → ℝ => ∃ x : σ → ℝ,
    P (Sum.elim (fun r => w (.inl (.inl r))) x) ∧
      (Matrix.of fun i j => w (.inl (.inr (i, j)))).mulVec x = fun i : τ => w (.inr i))
  real_semialgebraic [hP.preimage h]

/-- Uniform in the real matrix and the entire bounded-format input, not just in the point. -/
theorem uniform_linearImage_format (σ τ : Type*) [Fintype σ] [Finite τ] (n : ℕ) :
    ∃ B : ℕ, ∀ S : Set (σ → ℝ), HasFormat (RingHom.id ℝ) S n →
      ∀ A : Matrix τ σ ℝ, HasFormat (RingHom.id ℝ) (A.mulVec '' S) B := by
  obtain ⟨B, hB⟩ := (semialgebraic_imageFamily (τ := τ) _
    (semialgebraic_universal σ n)).uniform_real_fiberDictionary _
  refine ⟨B, fun S hS A => ?_⟩
  obtain ⟨a, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  exact hB (Sum.elim a (Function.uncurry A))

end Images

section Traces

variable {κ : Type*} [Fintype σ]

/-- Keep the label, intersect its witness fiber with `S`, then take its actual matrix image. -/
def traceImage (S : Set (σ → ℝ)) (T : Set (ι ⊕ σ → ℝ)) (A : Matrix τ σ ℝ) : Set (ι ⊕ τ → ℝ) :=
  {w | w ∘ Sum.inr ∈ A.mulVec '' (S ∩ fiberSet T (w ∘ Sum.inl))}

@[simp] theorem fiberSet_traceImage (S : Set (σ → ℝ)) (T : Set (ι ⊕ σ → ℝ))
    (A : Matrix τ σ ℝ) (a : ι → ℝ) :
    fiberSet (traceImage S T A) a = A.mulVec '' (S ∩ fiberSet T a) := rfl

/-- `c` is a shared code for the support and the trace query, `b` is an additional parameter
of the query. Neither these nor the matrix coefficients are quantified away. -/
def traceImageFamily (P : Set (κ ⊕ σ → ℝ)) (Q : Set (κ ⊕ (ρ ⊕ (ι ⊕ σ)) → ℝ))
    (w : ((κ ⊕ ρ) ⊕ (τ × σ)) ⊕ (ι ⊕ τ) → ℝ) : Prop :=
  let c := fun i => w (.inl (.inl (.inl i)))
  let b := fun i => w (.inl (.inl (.inr i)))
  w ∘ Sum.inr ∈ traceImage (fiberSet P c) (fiberSet (fiberSet Q c) b)
    (Matrix.of fun i j => w (.inl (.inr (i, j))))

variable [Finite τ]

/-- A family on which `Semialgebraic.rankMaskFamily` can act *before* specialization. -/
theorem semialgebraic_traceImageFamily {K : Type*} [CommRing K] (h : K →+* ℝ)
    {P : Set (κ ⊕ σ → ℝ)} {Q : Set (κ ⊕ (ρ ⊕ (ι ⊕ σ)) → ℝ)}
    (hP : Semialgebraic h P) (hQ : Semialgebraic h Q) :
    Semialgebraic h (traceImageFamily (τ := τ) P Q) := by
  unfold traceImageFamily
  simp only [traceImage, fiberSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
  simp only [Set.ofPred]
  real_semialgebraic [hP.preimage h, hQ.preimage h]

end Traces

/-- Specializing label coordinates of a bounded joint dictionary costs no extra tests or degree. -/
theorem hasFormat_fiber {T : Set (ι ⊕ τ → ℝ)} {B : ℕ} (hT : HasFormat (RingHom.id ℝ) T B)
    (a : ι → ℝ) : HasFormat (RingHom.id ℝ) (fiberSet T a) B := by
  classical
  obtain ⟨D, hD⟩ := hT
  let f := specializeParameters (σ := τ) (RingHom.id ℝ) a
  refine ⟨D.image f, ⟨Finset.card_image_le.trans hD.card_le, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_specializeParameters_le _ a p).trans (hD.degree_le p hp)
  · intro x y hxy
    apply hD.controls
    intro p hp
    simpa only [f, eval₂_specializeParameters, RingHom.id_comp, RingHom.coe_id,
      Function.id_comp] using hxy _ (Finset.mem_image_of_mem f hp)

private theorem format_of_projections [Finite τ] {T : Set (τ → ℝ)} {B : ℕ}
    (h : RealRank.BoundedProjectionDicts ℝ T B) : HasFormat (RingHom.id ℝ) T B := by
  apply (hasFormat_iff_boundedDict (K := ℝ)).mpr
  simpa [RealRank.project, Function.comp_def] using h.embedding (Function.Embedding.refl τ)

/-- A common budget on the joint label/image relation, its individual fibers, and its
high labels (including dictionaries for their coordinate projections). -/
structure TraceFormat (T : Set (ι ⊕ τ → ℝ)) (B : ℕ) : Prop where
  joint : HasFormat (RingHom.id ℝ) T B
  fiber : ∀ a, HasFormat (RingHom.id ℝ) (fiberSet T a) B
  high : ∀ k : ℕ, HasFormat (RingHom.id ℝ) (rankMask T k) B
  jointProjections : RealRank.BoundedProjectionDicts ℝ T B
  highProjections : ∀ k : ℕ, RealRank.BoundedProjectionDicts ℝ (rankMask T k) B

section Operators

variable [Fintype σ] [Finite τ] [Finite ι]

private theorem universal_over {K : Type*} [CommRing K] (h : K →+* ℝ) (n : ℕ) :
    Semialgebraic h (universal σ n) := by
  classical
  obtain ⟨D, hD⟩ := semialgebraic_universal σ n
  let f := MvPolynomial.map (σ := Slots σ n ⊕ σ) (Int.castRingHom K)
  refine ⟨D.image f, fun x y hxy => hD x y fun p hp => ?_⟩
  simpa only [f, eval₂_map, RingHom.ext_int (h.comp (Int.castRingHom K)) (Int.castRingHom ℝ)] using
    hxy _ (Finset.mem_image_of_mem f hp)

/-- A fixed query `F` can test membership in `S` and have arbitrary real parameters `b`.
Its definability hypothesis is on the *joint* family on universal codes, not on individual
inputs. The resulting bound also precedes the rank threshold (even `0` or above the arity). -/
theorem uniform_traceImage_format {K : Type*} [CommRing K] {h : K →+* ℝ} (n : ℕ)
    (F : Set (σ → ℝ) → Set (ρ ⊕ (ι ⊕ σ) → ℝ))
    (hF : Semialgebraic h (operatorFamily (universal σ n) F)) :
    ∃ B : ℕ, ∀ S : Set (σ → ℝ), HasFormat (RingHom.id ℝ) S n →
      ∀ (b : ρ → ℝ) (A : Matrix τ σ ℝ), TraceFormat (traceImage S (fiberSet (F S) b) A) B := by
  obtain ⟨D, hD⟩ := (semialgebraic_traceImageFamily (τ := τ) h
    (universal_over h n) hF).uniform_real_fiberDictionary h
  obtain ⟨B, hB⟩ := uniform_format_rankMasks ι τ D
  refine ⟨B, fun S hS b A => ?_⟩
  obtain ⟨c, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  have hT := hD (Sum.elim (Sum.elim c b) (Function.uncurry A))
  obtain ⟨hj, hh⟩ := hB ℝ _ hT
  have h := format_of_projections hj
  exact ⟨h, hasFormat_fiber h, fun k => format_of_projections (hh k), hj, hh⟩

/-- In particular the trace relation itself can vary arbitrarily in bounded format,
independently of the support, without supplying any syntax for either input. -/
theorem uniform_boundedTraceImage_format (σ ι τ : Type*) [Fintype σ] [Finite ι] [Finite τ]
    (n m : ℕ) : ∃ B : ℕ, ∀ S : Set (σ → ℝ), HasFormat (RingHom.id ℝ) S n →
      ∀ T : Set (ι ⊕ σ → ℝ), HasFormat (RingHom.id ℝ) T m →
        ∀ A : Matrix τ σ ℝ, TraceFormat (traceImage S T A) B := by
  let F (_ : Set (σ → ℝ)) : Set (Slots (ι ⊕ σ) m ⊕ (ι ⊕ σ) → ℝ) := universal (ι ⊕ σ) m
  have hF : Semialgebraic (Int.castRingHom ℝ) (operatorFamily (universal σ n) F) :=
    (semialgebraic_universal (ι ⊕ σ) m).reindex _ Sum.inr
  obtain ⟨B, hB⟩ := uniform_traceImage_format (τ := τ) n F hF
  refine ⟨B, fun S hS T hT A => ?_⟩
  obtain ⟨b, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hT
  exact hB S hS b A

/-- First-order two-block trace query on labels and witnesses. The input-set atoms of `φ`
mean membership in `S`; a further block `ρ` allows varying real query parameters. -/
theorem uniform_firstOrder_traceImage_format {K : Type*} [CommRing K] (h : K →+* ℝ)
    (n : ℕ) (φ : SetFormula K σ (ρ ⊕ (ι ⊕ σ))) :
    ∃ B : ℕ, ∀ S : Set (σ → ℝ), HasFormat (RingHom.id ℝ) S n → ∀ (b : ρ → ℝ) (A : Matrix τ σ ℝ),
      TraceFormat (traceImage S (fiberSet (φ.applySet h S) b) A) B :=
  uniform_traceImage_format n _ (φ.semialgebraic_operatorFamily h (universal_over h n))

omit [Finite ι] in
/-- A *single* quantifier-free test on the original code, query parameters, matrix, label and
natural threshold (in slot `none`). For integer input syntax it is an integer formula.
The rank measured is that of the *projected* witness fiber. -/
theorem firstOrder_projectedRank_qf {K : Type*} [CommRing K] (h : K →+* ℝ)
    (n : ℕ) (φ : SetFormula K σ (ρ ⊕ (ι ⊕ σ))) :
    ∃ ψ : Formula K (Option (((Slots σ n ⊕ ρ) ⊕ (τ × σ)) ⊕ ι)), ψ.IsQF ∧
      ∀ S : Set (σ → ℝ), HasFormat (RingHom.id ℝ) S n →
        ∃ c : Slots σ n → ℝ, fiberSet (universal σ n) c = S ∧
          ∀ (b : ρ → ℝ) (A : Matrix τ σ ℝ) (k : ℕ) (a : ι → ℝ),
            a ∈ rankMask (traceImage S (fiberSet (φ.applySet h S) b) A) k ↔
              ψ.Realize h (fun s => s.elim (k : ℝ) (Sum.elim (Sum.elim (Sum.elim c b)
                (Function.uncurry A)) a)) := by
  classical
  let _ := Fintype.ofFinite τ
  let W := traceImageFamily (τ := τ) (universal σ n) (operatorFamily (universal σ n) (φ.applySet h))
  have hu := universal_over (σ := σ) h n
  have hW : Semialgebraic h W :=
    semialgebraic_traceImageFamily h hu (φ.semialgebraic_operatorFamily h hu)
  have hTest : Semialgebraic h (fun u => ∃ i : Fin (Fintype.card τ + 1),
      u none = (i.val : ℝ) ∧ operatorFamily W (fun T => rankMask T i.val) (u ∘ some)) :=
    Semialgebraic.finite_ex h fun i =>
      ((Semiscalar.coord h none).eq h (Semiscalar.natCast h i.val)).and h
        ((hW.rankMaskFamily h i.val).reindex h some)
  obtain ⟨ψ, hψ, he⟩ := (semialgebraic_iff_qfFormula h).mp hTest
  refine ⟨ψ, hψ, fun S hS => ?_⟩
  obtain ⟨c, rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  refine ⟨c, rfl, fun b A k a => ?_⟩
  rw [← he]
  constructor
  · rintro ⟨j, hj⟩
    have hk : k ≤ Fintype.card τ := by simpa using Fintype.card_le_of_embedding j
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl, ⟨j, hj⟩⟩
  · rintro ⟨i, hi, hr⟩
    have hk : k = i.val := Nat.cast_injective (R := ℝ) hi
    subst k
    exact hr

end Operators

end Erdos1083.LinearGate6
