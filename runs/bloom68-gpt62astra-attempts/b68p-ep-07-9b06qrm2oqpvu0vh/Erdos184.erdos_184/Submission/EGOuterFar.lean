import Submission.EGOuterBase
import Submission.EGOuterFarLift

/-! # Cleaning a far bipartite layer

Keep a reserve of `d = D^4` spokes plus the current base degree at each
terminal in `Y`. While the disjoint two-path family is large, lift a port
cycle and debit the *actual* removed spoke degrees. Otherwise mark the
family's vertices; the interior remaining outside the marks has at most
one edge per vertex of `X`.
-/
namespace EG.Outer
open Thin Finset
variable {V : Type*} [DecidableEq V]

namespace Far

private theorem nbr_split {E A : Edges V} (hA : A ⊆ E) (S : Finset V) (v : V) :
    (nbr (E\A) S v).card + (nbr A S v).card = (nbr E S v).card := by
  rw [nbr_sub,card_sdiff_add_card_eq_card (nbr_mono hA Subset.rfl v)]

/-- Reattach one extracted cycle to the cleanup on its residual layers. -/
private theorem restore {S B : Finset V} {F J G H : Edges V} {K t m c : ℕ}
    (hG : G ⊆ F) (hH : H ⊆ J) (dis : Disjoint F J) (cycle : Pack (G∪H) 1)
    (paid : ∀ v ∈ S, (nbr H B v).card ≤ (nbr G S v).card)
    (rest : Clean S B (F\G) (J\H) K t m c) : Clean S B F J K t (1+m) c := by
  obtain ⟨R,hR,L,hL,T,hT,small,remain,pk,pay⟩ := rest
  refine ⟨R,hR.trans sdiff_subset,L,hL.trans sdiff_subset,T,hT,small,remain,?_,?_⟩
  · have rejoin {E A Z : Edges V} (hA : A ⊆ E) (hZ : Z ⊆ E\A) : A ∪ ((E\A)\Z) = E\Z := calc
      _ = (E\(E\A)) ∪ ((E\A)\Z) := by rw [Finset.sdiff_sdiff_eq_self hA]
      _ = _ := sdiff_union_sdiff_cancel sdiff_subset hZ
    have layers : (G∪H) ∪ (((F\G)\R) ∪ ((J\H)\L)) = (F\R) ∪ (J\L) := calc
      _ = (G ∪ ((F\G)\R)) ∪ (H ∪ ((J\H)\L)) := by ac_rfl
      _ = _ := by rw [rejoin hG hR,rejoin hH hL]
    rw [← layers]
    apply cycle.join pk
    apply Finset.disjoint_union_left.mpr
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨disjoint_sdiff.mono_right sdiff_subset,dis.mono hG (sdiff_subset.trans sdiff_subset)⟩,
           ⟨dis.symm.mono hH (sdiff_subset.trans sdiff_subset),disjoint_sdiff.mono_right sdiff_subset⟩⟩
  · intro v hv
    have sum {E A Z : Edges V} (hA : A ⊆ E) (hZ : Z ⊆ E\A) (C : Finset V) :
        (nbr A C v).card + (nbr ((E\A)\Z) C v).card = (nbr (E\Z) C v).card := by
      have := nbr_split hA C v
      have := nbr_split hZ C v
      have := nbr_split (hZ.trans sdiff_subset) C v
      omega
    rw [← sum hH hL B,← sum hG hR S]
    exact Nat.add_le_add (paid v hv) (pay v hv)

private theorem peel (S B X Y : Finset V) (F J : Edges V) (d K : ℕ)
    (hd : Disjoint S B) (hX : X ⊆ S) (hY : Y ⊆ S) (hXY : Disjoint X Y)
    (across : Across F X Y) (dis : Disjoint F J)
    (hpos : 0 < d) (hK : 1 ≤ K) (hscale : 4096*K^2 ≤ d)
    (reserve : ∀ v ∈ Y, d + (nbr F S v).card ≤ (nbr J B v).card) :
    ∃ m : ℕ, m*d ≤ 32*K*F.card ∧ Clean S B F J K 3 m X.card := by
  classical
  obtain ⟨P,fam,alone⟩ := maximal_family F X Y
  by_cases large : B.card < K*P.card
  · obtain ⟨G,hG,H,hH,cycle,paid,step⟩ := take_cycle fam hX hY hXY hd hpos hK hscale large
      (fun v hv ↦ (Nat.le_add_right ..).trans (reserve v hv))
    have shrink : (F\G).card < F.card := by
      have := card_sdiff_add_card_eq_card hG
      by_contra! h
      have hz : G.card = 0 := by omega
      simp [hz] at step; omega
    have spare (v : V) (hv : v ∈ Y) : d + (nbr (F\G) S v).card ≤ (nbr (J\H) B v).card := by
      have := reserve v hv
      have := paid v (hY hv)
      have := nbr_split hG S v
      have := nbr_split hH B v
      omega
    obtain ⟨m,hm,rest⟩ := peel S B X Y (F\G) (J\H) d K hd hX hY hXY
      (fun x y he ↦ across x y (sdiff_subset he)) (dis.mono sdiff_subset sdiff_subset) hpos hK hscale spare
    refine ⟨1+m,?_,restore hG hH dis cycle paid rest⟩
    calc (1+m)*d = d + m*d := by simp [Nat.add_mul]
         _ ≤ 32*K*G.card + 32*K*(F\G).card := Nat.add_le_add step hm
         _ = 32*K*F.card := by rw [← Nat.mul_add,Nat.add_comm G.card,card_sdiff_add_card_eq_card hG]
  · refine ⟨0,by simp,F,Subset.rfl,J,Subset.rfl,pathMarks P,pathMarks_sub fam hX hY,?_,
      stop_count F S X Y _ across alone,?_,?_⟩
    · calc K*(pathMarks P).card ≤ K*(3*P.card) := Nat.mul_le_mul_left _ (pathMarks_card P)
           _ = 3*(K*P.card) := by ring
           _ ≤ 3*B.card := Nat.mul_le_mul_left _ (le_of_not_gt large)
    · simpa using (Pack.empty (V := V))
    · simp [nbr]
termination_by F.card
decreasing_by exact shrink

end Far

/-- The far layer costs at most `32*|X|` pieces and leaves at most `|X|`
interior edges after marking at most `3*|B|/K` vertices. -/
theorem far : FarStatement V := by
  intro S B X Y F J D K hd hX hY hXY hF across hJ hD hK hscale hsqrt size reserve
  have dis : Disjoint F J := by
    apply disjoint_left.mpr
    intro e; induction e using Sym2.inductionOn with | _ x y =>
      intro he hj
      obtain ⟨hx,hy,_⟩ := hF x y he
      rcases hJ x y hj with hh|hh
      · exact disjoint_left.mp hd hy hh.2
      · exact disjoint_left.mp hd hx hh.1
  have pos : 0 < D := lt_of_lt_of_le (by decide : 0 < 2^50) hD
  have pos4 : 0 < D^4 := pow_pos pos _
  obtain ⟨m,hm,rest⟩ := Far.peel S B X Y F J (D^4) K hd hX hY hXY across dis pos4 hK
    (hscale.trans (Nat.le_self_pow (by decide) _)) reserve
  have hKsq : K ≤ D^2 := (hsqrt.trans (Nat.sqrt_le_self _)).trans (Nat.le_self_pow (by decide) _)
  have budget : m ≤ 32*X.card := by
    apply Nat.le_of_mul_le_mul_right _ pos4
    calc m*D^4 ≤ 32*K*F.card := hm
         _ ≤ 32*K*(X.card*D^2) := Nat.mul_le_mul_left _ size
         _ = (32*X.card)*(K*D^2) := by ring
         _ ≤ (32*X.card)*(D^2*D^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hKsq)
         _ = _ := by ring
  obtain ⟨R,hR,L,hL,T,hT,small,remain,pk,paid⟩ := rest
  exact ⟨R,hR,L,hL,T,hT,small,remain,pk.mono budget,paid⟩

end EG.Outer
