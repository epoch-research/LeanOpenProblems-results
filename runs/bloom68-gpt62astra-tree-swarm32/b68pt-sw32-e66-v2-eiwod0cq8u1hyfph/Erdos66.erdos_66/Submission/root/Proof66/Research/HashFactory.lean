import Submission.Proof66.Research.HashLattice
import Submission.Proof66.Research.HashCollision
import Submission.Proof66.Research.Twins
/-! # A scalar twin-splitting color from an integral frame

A short canonical lift makes all coarse color collisions share an integral midpoint;
the short-kernel range makes their digit discrepancies satisfy proportionality in the
integral coefficient space. Auxiliary scalar evaluations and odd-degree line hashes
then bound the number of distinct slopes capable of an antipodal color collision. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Hash
open Finset Erdos66.HashLattice Erdos66.Digits
open scoped BigOperators
noncomputable section
variable {I S K F : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
  [Field F] [Fintype F]

/-- Canonical integral lifts whose sum is coordinatewise even have the exact midpoint
lift, not just the right residue. -/
theorem exact_midpoint_sum (ρ : (I → ℤ) →+ F) (hρ : Function.Surjective ρ) (two : (2:F)≠0)
    {μ x : F} {z : I → ℤ} (Hz : lift hρ (μ+x) + lift hρ (μ-x)= z+z) :
    lift hρ (μ+x) + lift hρ (μ-x) = lift hρ μ + lift hρ μ := by
  have e := congrArg ρ Hz
  simp only [map_add,map_lift] at e
  have h : ρ z = μ := by apply mul_left_cancel₀ two; linear_combination -e
  have hz := lift_of_midpoint hρ Hz
  rw [h] at hz
  rw [hz]; exact Hz

/-- Uniform color. `ev` are auxiliary residue evaluations. They only need to separate
nonzero digit discrepancies; resulting finite-field slopes may depend on the evaluation. -/
theorem exists_frame_color (J : Type*) [DecidableEq J] [Fintype S] [DecidableEq S]
    (D : ℕ) (s : ℕ) (hDs : D ≤ s^2) [Finite K] [NeZero (2:K)]
    (ρ : (I → ℤ) →+ F) (hρ : Function.Surjective ρ) (two : (2:F)≠0)
    (ev : S → (I → ℤ) →+ K) (M L G a : ℤ) (hM : 0<M) (oddM : Odd M)
    (hL : 0<L) (ha : 0≤a) (hsmall : ∀ t i, 2*|lift hρ t i| < M^D)
    (hker : ∀ z : I → ℤ, ρ z = 0 → (∀ i, |z i|<G) → z=0)
    (boundM : Fintype.card I * a * (L-1)<M)
    (boundG : (Fintype.card I * a * (L-1))*(∑ j ∈ range D, M^j)<G)
    (hsep : ∀ z : I → ℤ, z≠0 → (∀ i, 2*|z i|<L) → ∃ b, ev b z ≠ 0) :
    ∃ H : F → Palette M L D I × (S → K),
    ∀ (B : Finset J) (A : J → Matrix I I ℤ) (r : J → F) (r' : S → J → K),
      (∀ j ∈ B, ∀ z, ρ ((A j).mulVec z) = r j * ρ z) →
      (∀ j ∈ B, ∀ i i', |A j i i'|≤a) → (∀ j ∈ B, r j≠0) →
      (∀ b j, j ∈ B → ∀ z, ev b ((A j).mulVec z) = r' b j * ev b z) →
      (∀ b j, j ∈ B → r' b j≠0) → (∀ b, Set.InjOn (r' b) B) →
      ∀ μ V : F, V ≠ 0 → (B.filter fun j => H (μ + r j*V) = H (μ - r j*V)).card ≤ 2*s-1 := by
  classical
  choose Ld hLd smLd using fun t i => exists_balanced_pack hM oddM D (lift hρ t i) (hsmall t i)
  let d (t : F) : ℕ → I → ℤ := fun n i => Ld t i n
  have hpack (t : F) : vpack M D (d t) = lift hρ t := funext (hLd t)
  have sm (t : F) : ∀ h < D, ∀ i, 2*|d t h i|<M := fun h hh i => smLd t i h hh
  let coar (t : F) := coarseDigits hM hL (d t) (sm t)
  obtain ⟨Φ, hΦ⟩ := exists_hash_for_evals (K := K) D s hDs
  let H (t : F) := (coar t, keyEval ev D Φ (fun i : Fin D => d t i))
  refine ⟨H, ?_⟩
  intro B A r r' hev hcoef hr hev' hr' hinj μ V hV
  let Bc := B.filter fun j => H (μ+r j*V) = H (μ-r j*V)
  change Bc.card ≤ _
  rcases Bc.eq_empty_or_nonempty with he | ⟨j0,h0⟩
  · simp [he]
  let Jc := ↥Bc
  let j₀ : Jc := ⟨j0,h0⟩
  let x (i : Jc) := μ + r i.val*V
  let y (i : Jc) := μ - r i.val*V
  have hB (i : Jc) : i.val ∈ B := (mem_filter.mp i.property).1
  have hH (i : Jc) : H (x i) = H (y i) := (mem_filter.mp i.property).2
  have hc (i : Jc) (g:ℕ) (hg:g<D) (j:I) :
      d (x i) g j / L = d (y i) g j / L ∧ d (x i) g j % 2 = d (y i) g j % 2 :=
    (coarseDigits_eq_iff hM hL _ _ (sm _) (sm _)).mp (congrArg Prod.fst (hH i)) g hg j
  have hmid (i : Jc) : vpack M D (d (x i)) + vpack M D (d (y i)) = lift hρ μ + lift hρ μ := by
    rw [hpack,hpack]; apply exact_midpoint_sum ρ hρ two (z := fun j => pack M D (mid (fun h => d (x i) h j) (fun h => d (y i) h j)))
    rw [←hpack,←hpack]; ext j
    have hp := two_mul_pack_mid (M := M) (D := D) (fun h hh => (hc i h hh j).2)
    exact (by simp only [Pi.add_apply,vpack]; linarith only [hp])
  obtain ⟨U,T,HT,hTbd,hrel,hnon⟩ := colliding_twins_reduce two j₀ μ V hV (fun i : Jc => r i.val) ρ
    (fun i : Jc => A i.val) (fun i => hev i.val (hB i)) M L G a D hM hL ha (fun i => hcoef i.val (hB i)) boundM boundG hker
    (fun i => d (x i)) (fun i => d (y i)) (fun i => sm _) (fun i => sm _) hc
    (fun i => (hmid i).trans (hmid j₀).symm) (fun i => by rw [hpack,map_lift]) (fun i => by rw [hpack,map_lift])
  let u : Fin D → I → ℤ := fun h => U h
  let t (i : Jc) : Fin D → I → ℤ := fun h => T i h
  have hC := collision_bound_of_evals D (2*s-1) Φ hΦ ev (fun i : Jc => A i.val) (fun b i => r' b i.val)
    (univ : Finset Jc) (fun b i _ => hev' b i.val (hB i)) (fun b i _ => hr' b i.val (hB i))
    (fun b i _ j _ h => Subtype.ext (hinj b (hB i) (hB j) h)) u t
    (fun i _ => by
      obtain ⟨g,hgD,hg⟩ := hnon i (hr i.val (hB i))
      obtain ⟨b,hb⟩ := hsep _ hg (hTbd _ _ hgD)
      exact ⟨b, ⟨g,hgD⟩, hb⟩)
    (fun i _ j _ g => hrel j i g.val g.isLt) (fun i _ => by
      have h1 : (fun g : Fin D => d (x i) g) = u + t i := funext fun g => (HT i g g.isLt).1
      have h2 : (fun g : Fin D => d (y i) g) = u - t i := funext fun g => (HT i g g.isLt).2
      rw [←h1,←h2]; exact congrArg Prod.snd (hH i))
  simpa [Jc] using hC

end
end Erdos66Hash
