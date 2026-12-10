import Submission.EGOuterBase
import Submission.EGOuterBandsIter

/-! # From the near and far layers to a whole shore

After collecting the marks, pay the residual exterior as singles. Two
bipartite packings, one on the residual cut and one on the unused spokes,
then leave precisely the base edges induced by the marks.
-/
namespace EG.Outer
open Thin Finset
variable {V : Type*} [DecidableEq V]

namespace Bands

private theorem residual_pack {S T : Finset V} {R : Edges V} {c : ℕ}
    (hR : On R S) (ht : T ⊆ S) (rem : (inside R (S\T)).card ≤ c) :
    Pack (R \ inside R T) (c + 2*S.card) := by
  let U := S\T
  let W := inside R U
  let X := cross R T U
  have rest : R \ inside R T = W ∪ X := by
    apply edge_ext; intro x y; have ends := hR x y
    simp only [W,X,U,mem_sdiff,mem_inside,mem_cross,mem_union]; grind only
  have dis : Disjoint T U := disjoint_sdiff
  have wx : Disjoint W X := by
    rw [show X = cross R U T from cross_comm R T U]; exact inner_cut_disj R dis.symm
  have pc := bip_pack X T U dis (across_cross R T U)
  have cardU : U.card + T.card = S.card := card_sdiff_add_card_eq_card ht
  rw [Nat.add_comm T.card,cardU] at pc
  rw [rest]; exact ((Pack.singles W).mono rem).join pc wx

private theorem settle {H J R L C : Edges V} {a b c : ℕ}
    (d : Disjoint H J) (hr : R ⊆ H) (hl : L ⊆ J) (hc : C ⊆ R)
    (pk : Pack ((H\R)∪(J\L)) a) (pr : Pack (R\C) b) (pl : Pack L c) :
    Pack ((H∪J)\C) (a + (b+c)) := by
  have eqn : ((H\R)∪(J\L)) ∪ ((R\C)∪L) = (H∪J)\C := calc
    _ = ((H\R)∪(R\C)) ∪ ((J\L)∪L) := by ac_rfl
    _ = (H\C)∪J := by rw [sdiff_union_sdiff_cancel hr hc,sdiff_union_of_subset hl]
    _ = _ := by rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (d.symm.mono_right (hc.trans hr))]
  rw [← eqn]
  apply pk.join (pr.join pl (d.mono (sdiff_subset.trans hr) hl))
  apply Finset.disjoint_union_left.mpr; simp only [Finset.disjoint_union_right]
  exact ⟨⟨sdiff_disjoint.mono_right sdiff_subset,d.mono sdiff_subset hl⟩,
    ⟨d.symm.mono sdiff_subset (sdiff_subset.trans hr),sdiff_disjoint⟩⟩

end Bands

/-- With a factor-two original spoke reserve, the two layer hypotheses
suffice to pay for everything except a base subgraph on the marked set. -/
theorem shore_of_layers (near : NearStatement V) (far : FarStatement V) : ShoreStatement V := by
  intro S B H J hd hH hJ spare
  obtain ⟨R,hr,L,hl,T,ht,weight,rem,pk,_⟩ := Bands.clean_all near far S B H J hd hH hJ spare
  change 256*T.card ≤ 10*B.card at weight
  have marks : 128*T.card ≤ 5*B.card := by omega
  let C := inside R T
  have hc : C ⊆ R := cross_sub ..
  have onR := on_sub hH hr
  refine ⟨T,ht,by omega,C,hc.trans hr,on_inside onR T,?_⟩
  have pr := Bands.residual_pack onR ht rem
  have pl := bip_pack L S B hd (fun x y he ↦ hJ x y (hl he))
  exact (Bands.settle (Bands.base_spokes_disj hd hH hJ) hr hl hc pk pr pl).mono (by omega)

end EG.Outer
