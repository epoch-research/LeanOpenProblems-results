import Submission.CarrierBridge
import Submission.ClosedTensor

/-! # Tensor snapshots and descent for a moving midpoint
The two legs into `Frac(L ⊗[k] L)` vary every coordinate outside `k`, without
requiring two analytic, proper or real evaluations of any trajectories.
-/
noncomputable section
open MvPolynomial Finset
open scoped TensorProduct
namespace Erdos104.MovingStatic
open StaticCarriers CarrierBridge
universe u v w
variable {k : Type u} {L : Type v} {M : Type w} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]

private theorem transported (f : L →ₐ[k] M) (p : Plane k) (x : Fin 2 → L) :
    eval (f ∘ x) (MvPolynomial.map (algebraMap k M) p) = f (eval x (MvPolynomial.map (algebraMap k L) p)) := by
  rw [MvPolynomial.eval_map,MvPolynomial.eval_map]
  change _ = f.toRingHom ((eval₂Hom _ _) p)
  rw [map_eval₂Hom]
  have h : f.toRingHom.comp (algebraMap k L) = algebraMap k M := by ext a; exact f.commutes _
  rw [h]; rfl

/-- The two field embeddings furnished by tensor legs have equalizer exactly `k`. -/
theorem two_legs [IsAlgClosed k] :
    ∃ (F : Type v) (_ : Field F) (_ : Algebra k F),
      ∃ f g : L →ₐ[k] F, ∀ z, f z = g z ↔ z ∈ Set.range (algebraMap k L) := by
  let T := L ⊗[k] L
  let _ : IsDomain T := ClosedTensor.domain
  let F := FractionRing T
  let i := (IsScalarTower.toAlgHom k T F)
  let f : L →ₐ[k] T := Algebra.TensorProduct.includeLeft
  let g : L →ₐ[k] T := Algebra.TensorProduct.includeRight
  refine ⟨F,inferInstance,inferInstance,i.comp f,i.comp g,fun z => ?_⟩
  change i (f z) = i (g z) ↔ _
  have hi : Function.Injective i := IsFractionRing.injective T F
  rw [hi.eq_iff]
  have hh := (Algebra.IsEffective.of_faithfullyFlat k L).eqLocus_includeLeft_includeRight
  exact Set.ext_iff.mp hh z

/-- A pair of distinct abscissas fixes the equation of a line over the base even
if that equation was first derived after extending scalars. -/
theorem descend_graph (f : L →ₐ[k] M) (p : Plane k) (u v : Fin 2 → k) (hu : eval u p=0) (hv : eval v p=0)
    (huv : u 0 ≠ v 0) {l j : M} (hl : l ≠ 0)
    (hline : ∀ z, eval z (MvPolynomial.map (algebraMap k M) p)=0 → z 1 = l*z 0+j) :
    ∃ l₀ : k, l₀ ≠ 0 ∧ ∃ j₀ : k, ∀ z, eval z (MvPolynomial.map (algebraMap k L) p) = 0 →
      z 1 = algebraMap k L l₀ * z 0 + algebraMap k L j₀ := by
  let ι := algebraMap k M
  have real_pt (x : Fin 2 → k) (hx : eval x p=0) : ι (x 1) = l*ι (x 0)+j := by
    apply hline (ι ∘ x)
    rw [← MvPolynomial.map_eval,hx,map_zero]
  have h := real_pt u hu
  have h' := real_pt v hv
  let l₀ := (u 1 - v 1)/(u 0-v 0)
  let j₀ := u 1-l₀*u 0
  have he : ι l₀=l := by
    dsimp only [l₀]
    rw [map_div₀,map_sub,map_sub,h,h',div_eq_iff (sub_ne_zero.mpr <| ι.injective.ne huv)]; ring
  have hej : ι j₀=j := by dsimp only [j₀]; rw [map_sub,map_mul,he,h]; ring
  refine ⟨l₀,fun h0 => hl (by simpa [h0] using he.symm),j₀,fun z hz => ?_⟩
  have yh := hline (f ∘ z) (by rw [transported, hz, map_zero])
  apply f.injective
  simpa [f.commutes,← he,← hej,ι] using yh

/-- One actual mutable-site roster and ONE common midpoint with both coordinates
outside the static field force a ground-field affine equation. Each row is only
required to hit its own carrier and its own reflected partner. -/
theorem line_of_motion [CharZero L] [IsAlgClosed k] {D : ℕ} {B : Type*}
    (p : Entry k D) (A₀ : Finset (Fin 2 → k)) (hA : D^2 < A₀.card) (ha : ∀ z ∈ A₀, eval z p.val = 0)
    (hsep : ∃ u∈A₀, ∃ v∈A₀, u 0 ≠ v 0) (B₀ : Finset B) (hB : D^2 < B₀.card)
    (P : B → Plane k) (hP : ∀ b∈B₀, Associated (P b) p.val) (s : Fin 2 → L)
    (hs : ∀ i, s i ∉ Set.range (algebraMap k L)) (x : B → Fin 2 → L) (hx : Set.InjOn x ↑B₀)
    (h1 : ∀ b∈B₀, eval (x b) (MvPolynomial.map (algebraMap k L) (P b)) = 0 ∧
          eval (s-x b) (MvPolynomial.map (algebraMap k L) (P b)) = 0) :
    ∃ l : k, l ≠ 0 ∧ ∃ j : k, ∀ z, eval z (MvPolynomial.map (algebraMap k L) p.val) = 0 →
      z 1 = algebraMap k L l * z 0 + algebraMap k L j := by
  obtain ⟨F,_,_,f,g,hfg⟩ := two_legs (k := k) (L := L)
  let _ : CharZero F := (RingHom.charZero_iff (ϕ := f.toRingHom) f.injective).mp inferInstance
  have hne (i) : f (s i) ≠ g (s i) := fun he => hs i ((hfg _).mp he)
  have inj (t : L →ₐ[k] F) : Set.InjOn (fun b => t ∘ x b) ↑B₀ := fun a ha b hb h => hx ha hb
    (_root_.funext (fun i => t.injective (congrFun h i)))
  have hits (t : L →ₐ[k] F) (b : B) (hb : b ∈ B₀) :
      eval (t ∘ x b) (MvPolynomial.map (algebraMap k F) (P b)) = 0 ∧
      eval ((t ∘ s) - (t ∘ x b)) (MvPolynomial.map (algebraMap k F) (P b)) = 0 := by
    have he : (t ∘ s) - (t ∘ x b) = t ∘ (s-x b) := by ext i; simp
    rw [he,transported,transported,(h1 b hb).1,(h1 b hb).2,map_zero]; exact ⟨rfl,rfl⟩
  obtain ⟨l,hl,j,hgraph⟩ := graph_from_pairs p A₀ hA ha B₀ hB P hP (f ∘ s) (g ∘ s) (hne 0) (hne 1)
    (fun b => f ∘ x b) (fun b => g ∘ x b) (inj f) (inj g) (hits f) (hits g)
  obtain ⟨o,ho,t,ht,hnt⟩ := hsep
  exact descend_graph f p.val o t (ha o ho) (ha t ht) hnt hl hgraph

end Erdos104.MovingStatic
