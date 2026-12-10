import Submission.MirrorModel
import Submission.OrderRadius
import Submission.RootRadii
import Submission.MomentSize

/-! # Mirror colors for reductions of a fixed integral order

The coordinate norm bound and the multiplication matrices are chosen in the order, before
choosing a prime. A bounded integer lift thus has both the short-kernel property needed for
digit rigidity and a realization in the number field where the moment color separates mirrors.
-/

namespace Erdos66.RootHue
open Finset Module

/-- Decoding the coordinate action of an order element gives multiplication in the order. -/
private lemma decode_mulVec {O : Type*} [CommRing O] {e : ℕ} (b : Basis (Fin e) ℤ O)
    (a : O) (v : Fin e → ℤ) :
    b.equivFun.symm ((Algebra.leftMulMatrix b a).mulVec v) = a * b.equivFun.symm v := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  simpa only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
    Algebra.leftMulMatrix_mulVec_repr b a (b.equivFun.symm v)

/-- The finite list of multipliers admits one bound independent of the prime and reduction. -/
private lemma matrix_bound {ι : Type*} [Fintype ι] {e : ℕ}
    (M : ι → Matrix (Fin e) (Fin e) ℤ) :
    ∃ C : ℕ, ∀ i j k, |M i j k| ≤ (C : ℤ) := by
  classical
  let f (t : ι × Fin e × Fin e) := (M t.1 t.2.1 t.2.2).natAbs
  refine ⟨univ.sup f, fun i j k ↦ ?_⟩
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact le_sup (f := f) (mem_univ (i,j,k))

/-- A uniform small palette for symmetric pairs with a fixed list of order multipliers. -/
theorem order_color {κ ι : Type*} [Fintype ι] {c : κ → ℤ} (d : RootOrder.Data c)
    (A : ι → d.O) (m : ℕ) (hm : 0 < m) :
    ∃ C p0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], p0 < p → (2 : ZMod p) ≠ 0 →
      ∀ ρ : d.O →+* ZMod p, ∃ N : ℕ, ∃ hue : ZMod p → Fin N,
        N ^ Moment.blockCount m ≤ C * p ^ (2*m) ∧
        ∀ (I : Finset ι) (z R : ZMod p), R ≠ 0 →
          Set.InjOn (fun i ↦ ρ (A i)) (I : Set ι) → (∀ i ∈ I, ρ (A i) ≠ 0) →
          (∀ i ∈ I, hue (z + ρ (A i)*R) = hue (z - ρ (A i)*R)) → I.card ≤ 2*m := by
  classical
  let φ : DigitMirror.Vec d.e →+ d.K :=
    d.O.val.toRingHom.toAddMonoidHom.comp d.basis.equivFun.symm.toAddMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp d.basis.equivFun.symm.injective
  let M (a : d.O) := Algebra.leftMulMatrix d.basis a
  obtain ⟨Cmat,hM⟩ := matrix_bound (fun i ↦ M (A i))
  obtain ⟨L,hL,lifts⟩ := BalancedLift.exists_order_lifts d.positive d.basis
  obtain ⟨col⟩ := Moment.nonempty_color d.K m
  obtain ⟨G,box⟩ := col.box_bound d.ratBasis (fun j ↦ φ (Pi.single j 1))
  have hbox (B : ℕ) (hB : 1 ≤ B) : ∃ U : Finset d.K, U.card ≤ G * B ^ (2*m*d.e) ∧
      ∀ x : Fin (Moment.blockCount m) → DigitMirror.Vec d.e,
        (∀ j k, |x j k| ≤ (B : ℤ)) → col.col (fun i ↦ φ (x i)) ∈ U := by
    obtain ⟨U,hU,hmem⟩ := box B hB
    refine ⟨U,hU,fun x hx ↦ ?_⟩
    rw [show (fun i ↦ φ (x i)) = (fun i ↦ ∑ j, (x i j : d.K) * φ (Pi.single j 1)) from
      funext (fun i ↦ DigitMirror.map_as_sum φ (x i))]
    exact hmem x fun j k ↦ by simpa only [← Int.natCast_natAbs, Int.ofNat_le] using hx j k
  have hr := ((pow_pos hm 3).trans_le (Moment.cube_le_blockCount m)).ne'
  have he := d.positive
  obtain ⟨C,q₀,small⟩ := DigitMirror.exists_small_color hr (2*d.e*L) Cmat G (by positivity)
    φ hφ col.col hbox col.mirror_bound
  refine ⟨C,max L q₀,fun p _ hp h2 ρ ↦ ?_⟩
  obtain ⟨B,_,hBp,hker,l,hl,hshort,hmid⟩ :=
    lifts p ((le_max_left ..).trans_lt hp) Fact.out ρ
  let red := BalancedLift.reduce d.basis ρ
  have hq : q₀ < Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact (le_max_right ..).trans_lt hp
  obtain ⟨N,hue,hN,hcoll⟩ := small (ZMod p) hq h2 red l B
    (by simpa only [ZMod.card] using hBp.le) hl hmid (by simpa only [Nat.cast_mul] using hshort) hker
  refine ⟨N,hue,by simpa only [ZMod.card] using hN,?_⟩
  have red_mul (a : d.O) (v : DigitMirror.Vec d.e) : red ((M a).mulVec v) = ρ a * red v := by
    simp only [red, M, BalancedLift.reduce_apply, decode_mulVec, map_mul]
  intro I z R hR hinj hn hcolor
  have hA : Set.InjOn A (I : Set ι) := fun _ hi _ hj h ↦ hinj hi hj (congrArg ρ h)
  have hρ (a : d.O) (ha : a ∈ I.image A) : ρ a ≠ 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hn i hi
  rw [← card_image_of_injOn hA]
  apply hcoll (I.image A) (fun a ↦ z + ρ a * R) (fun a ↦ z - ρ a * R) (fun a ↦ (a : d.K)) M
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hM i
  · intro a _ v
    exact congrArg (fun t : d.O ↦ (t : d.K)) (decode_mulVec d.basis a v)
  · exact Subtype.val_injective.injOn
  · intro a ha h
    have ha0 : a = 0 := Subtype.ext h
    exact hρ a ha (ha0 ▸ map_zero ρ)
  · intro a ha h
    apply mul_ne_zero h2 (mul_ne_zero (hρ a ha) hR)
    linear_combination h
  · intros; ring
  · intro a _ b _
    simp only [red_mul, map_sub, show ∀ t, red (l t) = t from hl]
    ring
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hcolor i hi

end Erdos66.RootHue
