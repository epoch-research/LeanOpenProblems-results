import Submission.Core
import Submission.SamplingAnchors

/-! Each candidate cut gets one maximal bounded-degree crossing subgraph.
Saturated vertices replace star centers, and the degree cap bounds all leaf
multiplicities, including at centers. -/

open Finset SimpleGraph
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy (degreeTo Robust Shores)
variable {V : Type*}

/-- Crossing physical edges, with both ends in the block. -/
def boundary (G : SimpleGraph V) (B S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ B ∧ y ∈ B ∧ ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S))
  symm := ⟨fun _ _ ⟨h,hx,hy,hc⟩ => ⟨h.symm,hy,hx,hc.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

structure Cap (H J : SimpleGraph V) (B : Finset V) (D : ℕ) : Prop where
  sub : J ≤ H
  bound : ∀ v, (nbhd J B v).card ≤ D
  full : ∀ ⦃x y⦄, H.Adj x y → (nbhd J B x).card < D → (nbhd J B y).card < D → J.Adj x y

private lemma add_edge_bound (J : SimpleGraph V) (B : Finset V) (x y : V) (D : ℕ)
    (hneq : x ≠ y) (hb : ∀ v, (nbhd J B v).card ≤ D)
    (hx : (nbhd J B x).card < D) (hy : (nbhd J B y).card < D) :
    ∀ v, (nbhd (J ⊔ edge x y) B v).card ≤ D := by
  classical
  intro v
  have hn (v w) (hw : w ∈ nbhd (J ⊔ edge x y) B v) :
      w ∈ nbhd J B v ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
    obtain ⟨hwB,h | h⟩ := mem_nbhd.mp hw
    · exact Or.inl (mem_nbhd.mpr ⟨hwB,h⟩)
    · exact Or.inr ((edge_adj ..).mp h).1
  by_cases hvx : v = x
  · subst v
    have hs : nbhd (J ⊔ edge x y) B x ⊆ insert y (nbhd J B x) := by
      intro w hw; specialize hn x w hw; simp only [mem_insert]; tauto
    exact (card_le_card hs).trans ((card_insert_le ..).trans hx)
  by_cases hvy : v = y
  · subst v
    have hs : nbhd (J ⊔ edge x y) B y ⊆ insert x (nbhd J B y) := by
      intro w hw; specialize hn y w hw; simp only [mem_insert]; tauto
    exact (card_le_card hs).trans ((card_insert_le ..).trans hy)
  · exact (card_le_card (show nbhd (J ⊔ edge x y) B v ⊆ nbhd J B v from fun w hw => by
      specialize hn v w hw; tauto)).trans (hb v)

theorem exists_cap [Fintype V] (H : SimpleGraph V) (B : Finset V) (D : ℕ) :
    ∃ J, Cap H J B D := by
  classical
  let P := fun J : SimpleGraph V => J ≤ H ∧ ∀ v, (nbhd J B v).card ≤ D
  have hbot : P ⊥ := ⟨bot_le,by simp [nbhd]⟩
  obtain ⟨J,_,hm⟩ := Finite.exists_le_maximal hbot
  have hJ := hm.prop
  refine ⟨J,hJ.1,hJ.2,?_⟩
  intro x y h hx hy
  by_contra hn
  have hlt := J.lt_sup_edge x y h.ne hn
  exact hlt.not_ge (hm.le_of_ge ⟨sup_le hJ.1 ((edge_le_iff H).mpr (Or.inr h)),
    add_edge_bound J B x y D h.ne hJ.2 hx hy⟩ hlt.le)

noncomputable def sat (J : SimpleGraph V) (B : Finset V) (D : ℕ) : Finset V :=
  B.filter fun v => (nbhd J B v).card = D

/-- A deep cut has more than `K` saturated centers: otherwise remove them,
and on the remaining cut every edge would have been admitted by maximality. -/
theorem many_sat {G J : SimpleGraph V} {B S : Finset V} {D K : ℕ} (hS : S ⊆ B)
    (hcap : Cap (boundary G B S) J B D) (hrob : Robust G B K D)
    (hleft : K < S.card) (hright : K < (B \ S).card) : K < (sat J B D).card := by
  classical
  by_contra! hsmall
  let T := sat J B D
  let A := S \ T
  let C := (B \ S) \ T
  have hx : Shores B A C K := by
    refine ⟨sdiff_nonempty_of_card_lt_card (hsmall.trans_lt hleft),
      sdiff_nonempty_of_card_lt_card (hsmall.trans_lt hright),?_,?_,?_⟩
    · apply Finset.disjoint_left.mpr; intro x ha hc
      exact (mem_sdiff.mp (mem_sdiff.mp hc).1).2 (mem_sdiff.mp ha).1
    · exact union_subset (sdiff_subset.trans hS) (sdiff_subset.trans sdiff_subset)
    · refine (card_le_card (show B \ (A ∪ C) ⊆ T from ?_)).trans hsmall
      intro x hx; simp only [A,C,mem_sdiff,mem_union] at hx; tauto
  have hJ {x y : V} (hx : x ∈ A) (hy : y ∈ C) (he : G.Adj x y) : J.Adj x y := by
    obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
    obtain ⟨hy',hyt⟩ := mem_sdiff.mp hy
    obtain ⟨hyb,hys⟩ := mem_sdiff.mp hy'
    have hx' : (nbhd J B x).card ≠ D := fun hh => hxt (mem_filter.mpr ⟨hS hxs,hh⟩)
    have hy' : (nbhd J B y).card ≠ D := fun hh => hyt (mem_filter.mpr ⟨hyb,hh⟩)
    exact hcap.full ⟨he,hS hxs,hyb,Or.inl ⟨hxs,hys⟩⟩ ((hcap.bound x).lt_of_ne hx')
      ((hcap.bound y).lt_of_ne hy')
  rcases hrob A C hx with ⟨x,ha,hd⟩ | ⟨y,hc,hd⟩
  · apply hd.not_ge
    refine le_trans (card_le_card (show nbhd G C x ⊆ nbhd J B x from ?_)) (hcap.bound x)
    intro y hy; obtain ⟨hc,he⟩ := mem_nbhd.mp hy
    exact mem_nbhd.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hc).1).1,hJ ha hc he⟩
  · apply hd.not_ge
    refine le_trans (card_le_card (show nbhd G A y ⊆ nbhd J B y from ?_)) (hcap.bound y)
    intro x hx; obtain ⟨ha,he⟩ := mem_nbhd.mp hx
    exact mem_nbhd.mpr ⟨hS (mem_sdiff.mp ha).1,(hJ ha hc he.symm).symm⟩

private lemma incidence_swap (J : SimpleGraph V) (A Z : Finset V) :
    (∑ a ∈ A, (nbhd J Z a).card) = ∑ z ∈ Z, (nbhd J A z).card := by
  classical
  simp only [nbhd,card_filter]; rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun a _ => by rw [adj_comm]

/-- One sampled saturated center still has many opposite neighbors after
vertex deletions. The double count charges at most `D` losses per deletion. -/
theorem surviving_center {H J : SimpleGraph V} {B R Z : Finset V} {D K : ℕ}
    (hcap : Cap H J B D) (hR : R ⊆ B) (hD : 0 < D)
    (hz : Z.card ≤ K/1000) (hcent : K < 3*((sat J B D) ∩ R).card)
    (hleaf : ∀ v ∈ sat J B D, D ≤ 3*((nbhd J B v) ∩ R).card) :
    ∃ v ∈ R \ Z, D/100 < degreeTo J (R \ Z) v := by
  classical
  let W := (sat J B D ∩ R) \ Z
  have hwR : W ⊆ R := sdiff_subset.trans inter_subset_right
  have hw : K < 3*(W.card+Z.card) := hcent.trans_le (Nat.mul_le_mul_left _ card_le_card_sdiff_add_card)
  have hloss : (∑ v ∈ W, (nbhd J Z v).card) ≤ Z.card*D := by
    rw [incidence_swap]
    exact sum_le_card_nsmul _ _ _ fun z _ => (Hierarchy.degreeTo_mono (hwR.trans hR) z).trans (hcap.bound z)
  by_contra! h
  have hl (v) (hv : v ∈ W) : D ≤ 3*(nbhd J Z v).card + 3*(D/100) := by
    obtain ⟨hsi,hvz⟩ := mem_sdiff.mp hv
    obtain ⟨hvs,hvr⟩ := mem_inter.mp hsi
    have hs : nbhd J B v ∩ R ⊆ nbhd J Z v ∪ nbhd J (R \ Z) v := by
      intro w hw
      obtain ⟨hwN,hwr⟩ := mem_inter.mp hw
      have he := (mem_nbhd.mp hwN).2
      by_cases hz : w ∈ Z
      · exact mem_union_left _ (mem_nbhd.mpr ⟨hz,he⟩)
      · exact mem_union_right _ (mem_nbhd.mpr ⟨mem_sdiff.mpr ⟨hwr,hz⟩,he⟩)
    have hcard := (card_le_card hs).trans (card_union_le ..)
    have hn : (nbhd J (R \ Z) v).card ≤ D/100 := h v (mem_sdiff.mpr ⟨hvr,hvz⟩)
    have := hleaf v hvs
    omega
  have hsum := sum_le_sum hl
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  have hz' := (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mp hz
  have hdiv := Nat.div_mul_le_self D 100
  have hs' : W.card*D ≤ 3*(Z.card*D) + W.card*(3*(D/100)) :=
    hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hloss) _)
  nlinarith [Nat.mul_lt_mul_of_pos_right hw hD, Nat.mul_le_mul_right W.card hdiv,
    Nat.mul_le_mul_right D hz']

end EGSolve.Sampling
