import Submission.DominantMotion104
import Submission.PacketGeneric104
import Submission.MixedLens104

/-!
# No rich clean packet of separated dominant split points

The slots may be dependent on either side. Their two factors are only
separated by working over the tensor-product fraction field. The lens
witnesses and the common center live in an arbitrary further field.
-/

namespace Erdos104.PacketNoGo

noncomputable section
open TensorProduct Function PacketClass SplitMotion
open scoped TensorProduct

private theorem map_motion {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
    (φ : E →ₐ[k] L) (s : E × E) (m : Motion k) :
    Twin.pmap φ.toRingHom (m.act s) = m.act (Twin.pmap φ.toRingHom s) := by
  cases h : m.rev <;> simp [Twin.pmap,Motion.act,Diag.act,orient,h]

universe u
variable {k F G K L : Type u} [Field k] [Field F] [Field G] [Field K] [Field L]
  [Algebra k F] [Algebra k G] [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
  [Algebra K L]
local notation "R" => F ⊗[k] G
local notation "P" => pL k F G K L
local notation "B" => rL k F G K L

/-- Generic isometric slots over an independent product. Only the first row
coordinate needs to be transcendental, but the basic column must be
plane-generic. No characteristic-zero or reality hypotheses are required once
the motions have been identified. -/
theorem repeated_delta_of_motions {J : Type*} [Fintype J] (hs : 9 ≤ Fintype.card J)
    (x : J → F × F) (y : J → G × G) (q : J → L × L) (c : L × L) (j : J)
    (hx : Transcendental k (x j).1) (hy : AlgebraicIndependent k ![(y j).1,(y j).2])
    (hab : P (x j) ≠ B (y j)) (M : J → Motion k)
    (hX : ∀ i, x i=(M i).act (x j)) (hY : ∀ i, y i=(M i).act (y j))
    (hP : ∀ i, sqLen (P (x i)) (q i)=1) (hB : ∀ i, sqLen (B (y i)) (q i)=1)
    (hc : ∀ i, sqLen (q i) c=1) :
    ¬ Injective (fun i => delta (P (x i)) (B (y i))) := by
  let ρ := (algebraMap K L).comp (algebraMap R K)
  let _ : Algebra F L := (leftL k F G K L).toAlgebra
  let _ : Algebra k L := ((leftL k F G K L).comp (algebraMap k F)).toAlgebra
  let _ : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun a => rfl
  let φ : F →ₐ[k] L := IsScalarTower.toAlgHom k F L
  let ψ : G →ₐ[k] L :=
    { rightL k F G K L with
      commutes' := fun a => congrArg (algebraMap K L)
        ((rightK_algebraMap k F G K a).trans (leftK_algebraMap k F G K a).symm) }
  let τ : R →ₐ[F] L := { ρ with commutes' := fun _ => rfl }
  have hτ : Injective τ := (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hind : AlgebraicIndependent F ![(B (y j)).1,(B (y j)).2] := by
    convert! (PacketGeneric.independent_right_tensor (F:=F) hy).map' (f:=τ) hτ using 1
    ext i; fin_cases i <;> rfl
  have gen (s : L×L) (h₁ : sqLen (P (x j)) s = 1) (h₂ : sqLen (B (y j)) s = 1) :
      AlgebraicIndependent k ![s.1,s.2] :=
    MixedLens.mixed_generic_lens (x j).1 (x j).2 s.1 s.2 _ _ hx hind
      ((sqLen_comm ..).trans h₁) h₂
  have hxp (i : J) : P (x i) = (M i).act (P (x j)) := by
    rw [hX i]; exact map_motion φ _ _
  have hyp (i : J) : B (y i) = (M i).act (B (y j)) := by
    rw [hY i]; exact map_motion ψ _ _
  obtain ⟨a,b,hab',hm,hsame⟩ := nine_common_linear hs M _ _ (q j) c hab (hP j) (hB j)
    (gen _ (hP _) (hB _)) (gen _ (by simpa using hB j) (by simpa using hP j))
    q (fun i => hxp i ▸ hP i) (fun i => hyp i ▸ hB i) hc
  intro hinj
  apply hab' (hinj ?_)
  change delta (P (x a)) (B (y a)) = delta (P (x b)) (B (y b))
  rw [hxp a,hyp a,hxp b,hyp b]
  exact delta_eq_of_same_lin _ _ hsame hm _ _

variable [CharZero k] [IsAlgClosed k] [FinTrdeg k F]

/-- A clean nine-slot star cannot have plane-generic endpoints in every
row and column slot over their independent factors. No hypothesis on square
classes, scalar matches, generic witnesses or involution in the witness field. -/
theorem no_dominant_packet (x : Fin 9 → F × F) (y : Fin 9 → G × G) (q : Fin 9 → L × L) (c : L × L)
    (σ : k →+* k) (σF : F →+* F) (σG : G →+* G)
    (cF : ∀ a, σF (algebraMap k F a) = algebraMap k F (σ a))
    (cG : ∀ a, σG (algebraMap k G a) = algebraMap k G (σ a))
    (px : ∀ i, RealMotion.Paired σF (x i)) (py : ∀ i, RealMotion.Paired σG (y i))
    (ix : ∀ i, AlgebraicIndependent k ![(x i).1, (x i).2])
    (iy : ∀ i, AlgebraicIndependent k ![(y i).1, (y i).2])
    (hq : Injective q) (hpc : ∀ i, P (x i) ≠ c) (hrc : ∀ i, B (y i) ≠ c)
    (hp : ∀ i, sqLen (P (x i)) (q i)=1) (hr : ∀ i, sqLen (B (y i)) (q i)=1)
    (hc : ∀ i, sqLen (q i) c=1) (hd : Injective fun i => delta (P (x i)) (B (y i))) : False := by
  have hn i := PacketGeneric.not_square (K:=K) (x i) (y i) ((ix i).transcendental 0) (iy i)
  have hne i := pL_ne_rL_of_not_isSquare (L:=L) (x i) (y i) (hn i)
  have sq := same_squareclass_fin9 x y q c hq hne hpc hrc hp hr hc hn
  choose M hX hY using fun i => DominantMotion.motion_of_square σ σF σG cF cG
    (px 0) (px i) (py 0) (py i) (ix 0) (ix i) (iy 0) (iy i) (sq i)
  exact repeated_delta_of_motions (by decide) x y q c 0 ((ix 0).transcendental 0) (iy 0)
    (hne 0) M hX hY hp hr hc hd

end
end Erdos104.PacketNoGo
