import Submission.AngularSelectors

/-! # Interpolating a prescribed row of retained segments

This variant consumes dense rows already constructed by a separate physical pruning step.
Its conclusion retains the entire supplied row. -/

namespace Erdos1083.AngularRow
open AngularSelectors Finset Module MvPolynomial Classical
open scoped Finset RealInnerProductSpace
variable {X E σ : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype σ]

/-- Exact dense-row adapter: a low rank mass bound and a shell representative assignment
on every *occupied* high rank flat suffice for interpolation of all normalized directions. -/
theorem of_representatives {P G : Finset X} {v : X → E} (D : ShellChart.Data P v)
    (hGP : G ⊆ P) {s : ℕ} (hs : distinctDistances P ≤ s) {B : ℝ}
    (hsmall : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 2 → (#{x ∈ G | v x ∈ U}:ℝ) ≤ B)
    (hlarge : ∀ U : Submodule ℝ E, 3 ≤ finrank ℝ U → (∃ x ∈ G, v x ∈ U) →
      ∃ Y ⊆ D.Y, 2*(s+1) ≤ #Y ∧ ∀ y ∈ Y, ∀ z ∈ Y, y≠z → v y-v z ∉ Uᗮ)
    (u : X → E) (hu : ∀ x ∈ G, ∃ t : ℝ, t≠0 ∧ u x = t • v x) (b : OrthonormalBasis σ ℝ E) :
    HyperplaneInterp.AllValues (fun w => (b.repr w).ofLp) (G.image u)
      (⌊B⌋₊+(finrank ℝ E+1)*HyperplaneInterp.budget (2*(s+1)) #P) := by
  classical
  obtain ⟨Q,hQ,hi,himg⟩ := exists_subset_injOn_image_eq_of_surjOn (G : Set X) (G.image u) (f := u)
    (by rw [coe_image]; exact Set.surjOn_image ..)
  let U (S : Finset X) := Submodule.span ℝ (u '' (S : Set X))
  let z (i : X) := (b.repr (u i)).ofLp
  have hmono {S T : Finset X} (h : S ⊆ T) : U S ≤ U T := Submodule.span_mono (Set.image_mono h)
  have hinj : Set.InjOn z Q := by
    intro x hx y hy he
    exact hi hx hy (b.repr.injective (WithLp.ofLp_injective _ he))
  have hsec (S : Finset X) (hS : S ⊆ Q) (hn : ⌊B⌋₊ < #S) :
      ∃ ℓ : MvPolynomial σ ℝ, ℓ.totalDegree ≤ 1 ∧ #S ≤ 2*(s+1)*#{i ∈ S | eval (z i) ℓ = 0} ∧
        finrank ℝ (U (S.filter fun i => eval (z i) ℓ = 0)) < finrank ℝ (U S) := by
    have sites {x : X} (hx : x∈S) : v x ∈ U S := by
      obtain ⟨t,ht,he⟩ := hu x (hQ (hS hx))
      have hz : u x ∈ U S := Submodule.subset_span (Set.mem_image_of_mem u hx)
      rwa [he,Submodule.smul_mem_iff _ ht] at hz
    have h₃ : 3 ≤ finrank ℝ (U S) := by
      by_contra! hh
      apply hn.not_ge
      exact (card_le_card (fun x (hx : x∈S) => mem_filter.mpr ⟨hQ (hS hx),sites hx⟩)).trans
        (Nat.le_floor (hsmall (U S) (by omega)))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<#S by omega)
    obtain ⟨R,hRY,hsize,htests⟩ := hlarge (U S) h₃ ⟨i,hQ (hS hi),sites hi⟩
    obtain ⟨y,hy,z',hz,hne,hm⟩ := exists_heavy_bisector D (fun x hx => hGP (hQ (hS hx))) hRY hs hsize
    let w := v y-v z'
    let f := equation b w
    let T := S.filter (fun i => eval (z i) f = 0)
    have hmass : #{x ∈ S | ⟪v x, w⟫=0} ≤ #T := by
      apply card_le_card
      intro i hi
      obtain ⟨his,hzv⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨his,?_⟩
      obtain ⟨c,_,hc⟩ := hu i (hQ (hS his))
      change eval (b.repr (u i)).ofLp (equation b w) = 0
      rw [eval_equation,hc,real_inner_smul_left,hzv,mul_zero]
    have hL : U T ≤ (ℝ ∙ w)ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      change u x ∈ (ℝ ∙ w)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (eval_equation b w (u x)).symm.trans (mem_filter.mp hx).2
    have hnot : ¬ U S ≤ (ℝ ∙ w)ᗮ := by
      intro hc
      apply htests y hy z' hz hne
      exact (Submodule.mem_orthogonal ..).mpr (fun i hi => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hc hi))
    refine ⟨f,totalDegree_equation ..,hm.trans (Nat.mul_le_mul_left _ hmass),?_⟩
    exact Submodule.finrank_lt_finrank_of_lt <| (hmono (filter_subset ..)).lt_of_ne
      (fun he => hnot (he ▸ hL))
  have hfull := HyperplaneInterp.of_dense_sections Q z hinj (fun S => finrank ℝ (U S))
    (fun _ _ h => Submodule.finrank_mono (hmono h)) (2*(s+1)) ⌊B⌋₊ hsec
  intro a
  obtain ⟨f,hdeg,hf⟩ := hfull (fun i => a (u i))
  refine ⟨f,hdeg.trans (Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.add_le_add_right (U Q).finrank_le 1)
    ((HyperplaneInterp.budget_mono _) (card_le_card (fun x (hx : x∈Q) => hGP (hQ hx))))) _),?_⟩
  intro w hw
  rw [← himg] at hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact hf x hx

end Erdos1083.AngularRow
