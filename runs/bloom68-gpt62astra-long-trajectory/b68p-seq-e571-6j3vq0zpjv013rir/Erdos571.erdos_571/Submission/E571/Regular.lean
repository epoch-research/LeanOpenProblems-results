import Submission.E571.Interfaces
import Submission.E571.RegularCore

/-! # From regular forcing to forcing in all finite hosts

The regularity factor depends only on the exponent, and is chosen before
`RegularForces` supplies its density constant. The layout in the induced core
is then mapped into the host by its vertex inclusion. -/

namespace E571
open Finset SimpleGraph Function

namespace Regular
variable {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}

private def mapPath (g : H.Copy G) (p : PathN H k) : PathN G k where
  v := g ∘ p.v
  inj := g.injective.comp p.inj
  adj j := g.toHom.map_adj (p.adj j)

/-- A layout maps along any injective graph homomorphism. In particular,
no reflection of adjacency is needed to map it out of the regularized host. -/
def mapLayout {P : Pattern} (g : H.Copy G) (L : Layout P k H) : Layout P k G where
  old := g ∘ L.old
  pin := g ∘ L.pin
  path e := mapPath g (L.path e)
  src e := congrArg g (L.src e)
  dst e := congrArg g (L.dst e)
  spoke u := g.toHom.map_adj (L.spoke u)
  inj := by
    have he (a : P.PatchV k) :
        layMap P k (g ∘ L.old) (g ∘ L.pin) (fun e => mapPath g (L.path e)) a =
          g (layMap P k L.old L.pin L.path a) := by rcases a with u | (b | t) <;> rfl
    intro a b hab
    exact L.inj (g.injective ((he a).symm.trans (hab.trans (he b))))

end Regular

/-- Almost-regular forcing at degree scale `n^s` implies forcing at edge
scale `n^(1+s)` in arbitrary finite simple graphs. -/
theorem layoutForces_of_regularForces {P : Pattern} {k : ℕ} {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) (h : RegularForces P k s) : LayoutForces P k s := by
  classical
  let ξ := (1/16 : ℝ) ^ s⁻¹
  have hξ : 0 < ξ := Real.rpow_pos_of_pos (by norm_num) _
  have hξs : ξ^s = 1/16 := Real.rpow_inv_rpow (by norm_num) hs.ne'
  let K := ⌈8/ξ⌉₊
  have hK : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by positivity)
  obtain ⟨C,hC,force⟩ := h K hK
  have h8 : 0 < 8*C := by positivity
  refine ⟨8*C,h8,?_⟩
  intro V _ G _ he
  obtain ⟨A,ρ,hA,hρ,heq,hmax⟩ := Regular.density_max G h8 he
  obtain ⟨B,hBA,hB,hbounds⟩ := Regular.almost_regular_core G hs hs' hξ hξs (h8.trans hρ) hA heq hmax
  let H := G.induce (B : Set V)
  let _ : Nonempty ↥B := hB.to_subtype
  obtain ⟨w,hw,hmaxdeg⟩ := B.exists_max_image (Regular.degIn G B) hB
  let D := Regular.degIn G B w
  let d := ρ * (A.card : ℝ)^s
  have hdeg (u : B) : H.degree u = Regular.degIn G B u := Regular.degree_induce G B u
  have hcomp (u : B) : H.degree u ≤ D ∧ D ≤ K * H.degree u := by
    rw [hdeg]
    refine ⟨hmaxdeg u u.property,?_⟩
    have upper : (D : ℝ) ≤ (K : ℝ) * Regular.degIn G B u := calc
      (D : ℝ) ≤ d/ξ := (hbounds w hw).2
      _ = (8/ξ)*(d/8) := by ring
      _ ≤ (8/ξ)*Regular.degIn G B u := mul_le_mul_of_nonneg_left (hbounds u u.property).1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    exact_mod_cast upper
  have hscale : C * (Fintype.card ↥B : ℝ)^s ≤ D := by
    rw [Fintype.card_coe]
    calc C * (B.card : ℝ)^s ≤ C * (A.card : ℝ)^s :=
           mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card hBA) hs.le) hC.le
         _ ≤ ρ * (A.card : ℝ)^s / 8 := by
           linarith only [mul_le_mul_of_nonneg_right hρ.le (Real.rpow_nonneg (Nat.cast_nonneg A.card) s)]
         _ ≤ (D : ℝ) := (hbounds w hw).1
  obtain ⟨L⟩ := force ↥B H D hcomp hscale
  exact ⟨Regular.mapLayout (.induce G (B : Set V)) L⟩

end E571
