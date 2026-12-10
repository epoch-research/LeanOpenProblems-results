import Submission.ShellRouter
import Submission.ScaleBudget
import Submission.HostGap

/-! # A scaled local route supply from a dense host certificate

The reservoir can be sampled before the family of routing jobs is known. Its
size is small enough to pay the full logarithmic cycle decomposition of the
graph that remains inside it. -/

open Finset SimpleGraph
open scoped Classical
universe u

namespace EGShell
variable {V : Type u} [Fintype V]

/-- Supply of paths in the good (nonbusy) part of the block. Both the
forbidden-set bound and the degree bound may depend on the routing job. -/
abbrev LocalOracle (G : SimpleGraph V) (B Z U : Finset V) (hits len : ℕ) : Prop :=
  ∀ (used : SimpleGraph V) (F : Finset V) (r : ℕ),
    (∀ v ∈ B, used.degree v ≤ r) → F.card + Z.card + 3*r < hits →
    ∀ x ∈ B\Z, ∀ y ∈ B\Z, x ∉ F → y ∉ F →
    HasConnector (reserveGraph G (B\Z) U) used U F x y len

open EGScale EGScale.Scale

/-- Select the reservoir and lift the cut-density and shell bounds to a ready
local oracle. -/
lemma Backed.scaled_router {G : SimpleGraph V} {H B : Finset V} {j cap s L κ : ℕ}
    (b : Backed G H B j cap) (Z : Finset V) (hs : Scale s L)
    (hb : B.card ≤ s) (hseed : s ≤ 2*L*H.card) (hk : 0 < κ) (hκ : κ ≤ 2*L)
    (hd : EGRes.Dense G H κ) (hlog : (s.log2+1)^8 ≤ L) (hj : j ≤ L)
    (hcap : tier s L 4 ≤ cap) :
    ∃ U ⊆ B\Z, 2*U.card*(s.log2+1) ≤ B.card ∧
      LocalOracle G B Z U (hits s L) (L^2) := by
  classical
  let τ := tier s L 4
  have hc := card_le_card b.core_sub
  have hH : 2 ≤ H.card := by
    have hd := hs.smallD hseed
    have hp := hs.posTier (show 32≤256 by decide)
    change 0 < D s L at hp
    omega
  have hB : s ≤ 2*L*B.card := hseed.trans (Nat.mul_le_mul_left _ hc)
  obtain ⟨hf,hC,hamb,hlog',hsize,hsmall⟩ := hs.select hB hlog hb
  have hcnt : (8*κ+1)*H.card^2+B.card < 2^(4*(s.log2+1)) := by
    apply lt_of_le_of_lt _ hlog'
    apply le_trans _ (hs.family_card (hc.trans hb) hκ)
    gcongr <;> omega
  have hτ : 16*κ*κ*τ ≤ H.card := by
    have hle := (Nat.le_div_iff_mul_le (by positivity : 0 < 16*(κ+1)^2)).mp (hs.pred_size hseed hκ)
    apply le_trans _ hle
    calc 16*κ*κ*τ = τ*(16*κ^2) := by ring
         _ ≤ τ*(16*(κ+1)^2) := by gcongr; omega
  obtain ⟨U,hU,hUc,supply⟩ := b.choose_router Z κ τ (hits s L) (tier s L 5)
    (2*L^5) (4*(s.log2+1)) hd hk hH hτ hf hC hamb hcnt hsize (hsize.trans hcap)
  refine ⟨U,hU,(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hUc)).trans hsmall,?_⟩
  intro used F r hu hfr x hx y hy hxf hyf
  exact (supply used F r hu hfr x hx y hy hxf hyf).mono le_rfl Subset.rfl (hs.route_len hj hκ)

end EGShell

namespace EGHost.Data
open EGScale EGScale.Scale EGShell
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {S : Finset V} {A : ℕ}

/-- Obtain the local oracle using only the premises of `EGHost.exists_data`. -/
theorem router (t : EGHost.Data G S A) :
    ∃ U ⊆ t.B\t.Z, 2*U.card*(S.card.log2+1) ≤ t.B.card ∧
      LocalOracle G t.B t.Z U (hits S.card t.L) (t.L^2) := by
  classical
  let hs : Scale S.card t.L := ⟨t.large,t.room⟩
  let k := (S.card.log2+1)^8
  have hk : 0<k := by dsimp [k]; positivity
  have hj : t.depth ≤ t.L := t.depth_bound.trans (le_trans (by omega : S.card.log2 ≤ S.card.log2+1)
    ((Nat.le_self_pow (by decide : (8:ℕ)≠0) _).trans t.low))
  exact t.backed.scaled_router t.Z hs (card_le_card t.block_sub)
    (t.seed_size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 t.low)))
    (show 0 < 2*k by omega) (Nat.mul_le_mul_left 2 t.low) t.seed_dense t.low hj
    (Nat.div_le_div_left (Nat.le_self_pow (by decide : (4:ℕ)≠0) _) hs.pos)

end EGHost.Data
