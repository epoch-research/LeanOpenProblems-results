import Submission.EGOuterBandsScale
import Submission.EGOuterBandsGlue

/-! # Iterating the two conditional layer cleanups

At scale `i`, reserve `h` is still the original degree function. The next
tail has mark budget `10*b/K(i+1) = 5*b/K(i)`; the two exposed batches
contribute another `5*b/K(i)`. All inequalities are kept in `ℕ`.
-/
namespace EG.Outer.Bands
open Thin Finset
variable {V : Type*} [DecidableEq V]

private theorem run_near (near : NearStatement V) (S B : Finset V) (H J : Edges V) (i : ℕ)
    (hd : Disjoint S B) (hH : On H S) (hJ : Across J S B) :
    let h := fun v ↦ (nbr H S v).card
    let C := nearSupport S h i
    let N := nearEdges S h H i
    Reserve S B h N J → Clean S B N J (K i) 2 (100016*C.card) 0 := by
  intro h C N r
  have hc : C ⊆ S := (support_sub S h i).trans (high_sub S h i)
  have hn : N ⊆ H := cross_sub ..
  have onN : On N C := by
    intro x y he; have hxy := (hH x y (hn he)).2.2
    rcases (mem_cross.mp he).2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact ⟨mem_union_left _ hx,hy,hxy⟩
    · exact ⟨hx,mem_union_left _ hy,hxy⟩
  exact near S B C N J (D i) (K i) hd hc onN hJ (D_min i) (K_pos i) (scale i) (K_le_sqrt i)
    (fun v hv ↦ (card_le_card (nbr_mono hn hc v)).trans (support_upper (S := S) (h := h) (i := i) hv))
    (reserve_restrict r Subset.rfl hc fun _ hv ↦ (mem_filter.mp (support_sub S h i hv)).2)

private theorem run_far (far : FarStatement V) (S B : Finset V) (H J : Edges V) (i : ℕ)
    (hd : Disjoint S B) (hH : On H S) (hJ : Across J S B) :
    let h := fun v ↦ (nbr H S v).card
    let X := band S h i
    let F := farEdges S h H i
    Reserve S B h F J → Clean S B F J (K i) 3 (32*X.card) X.card := by
  intro h X F r
  let Y := high S h (i+2)
  have hx : X ⊆ S := sdiff_subset.trans (high_sub S h i)
  have hy : Y ⊆ S := high_sub S h (i+2)
  have dxy : Disjoint X Y := sdiff_disjoint.mono_right (nested S h (i+1))
  exact far S B X Y F J (D i) (K i) hd hx hy dxy (on_sub hH (cross_sub ..))
    (across_cross H X Y) hJ (D_min i) (K_pos i) (scale i) (K_le_sqrt i) (far_card S H i)
    (reserve_restrict r Subset.rfl hy fun v hv ↦ by rw [← D_two]; exact (mem_filter.mp hv).2)

/-- The potential for all remaining piece costs. Near supports are counted
once at each of their two possible indices; far costs count only centers. -/
def tailCost (S : Finset V) (h : V → ℕ) (i : ℕ) :=
  100048*(high S h i).card + 100016*(high S h (i+1)).card

private theorem cost_step (S : Finset V) (h : V → ℕ) (i : ℕ) :
    100016*(nearSupport S h i).card + (32*(band S h i).card + tailCost S h (i+1)) ≤ tailCost S h i := by
  have a := band_card S h i; have b := band_card S h (i+1)
  have u : (nearSupport S h i).card ≤ (band S h i).card + (band S h (i+1)).card := card_union_le ..
  unfold tailCost; omega

/-- Clean all of the high graph at `i`, with `n` scales left until the
original-degree tail is certainly empty. Both layers share the supply. -/
theorem clean_tail (near : NearStatement V) (far : FarStatement V)
    (S B : Finset V) (H : Edges V) (hd : Disjoint S B) (hH : On H S) (n : ℕ) :
    let h := fun v ↦ (nbr H S v).card
    ∀ (i : ℕ) (J : Edges V), S.card < D (i+n) → Across J S B →
      Reserve S B h (tailEdges S h H i) J →
      Clean S B (tailEdges S h H i) J (K i) 10 (tailCost S h i) (high S h i).card := by
  intro h
  induction n with
  | zero =>
    intro i J stop _ _
    have ha : high S h i = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have bd : h v ≤ S.card := card_le_card (filter_subset ..)
      exact (not_le_of_gt stop) ((mem_filter.mp hv).2.trans bd)
    have he : tailEdges S h H i = ∅ := by simp [tailEdges,ha,inside,cross]
    apply adjust (singles S B _ J (K i))
    · intro t ht; omega
    · simp [he]
    · simp
  | succ n ih =>
    intro i J stop hJ r
    let N := nearEdges S h H i
    let F := farEdges S h H i
    let G := tailEdges S h H (i+1)
    have split : tailEdges S h H i = N ∪ (F∪G) := tail_split ..
    obtain ⟨dN,dF⟩ : Disjoint N (F∪G) ∧ Disjoint F G := tail_disj ..
    have dj : Disjoint (N∪(F∪G)) J := by
      rw [← split]; exact (base_spokes_disj hd hH hJ).mono_left (cross_sub ..)
    rw [split] at r ⊢
    have first := run_near near S B H J i hd hH hJ (reserve_sub r subset_union_left)
    have later (L : Edges V) (hl : L ⊆ J) (rL : Reserve S B h (F∪G) L) :
        Clean S B (F∪G) L (K i) (3+5) (32*(band S h i).card + tailCost S h (i+1))
          ((band S h i).card + (high S h (i+1)).card) := by
      have hL : Across L S B := fun x y he ↦ hJ x y (hl he)
      have pF := run_far far S B H L i hd hH hL (reserve_sub rL subset_union_left)
      apply sequential dF (dj.mono subset_union_right hl) rL pF
      intro L' hl' r'
      have next := ih (i+1) L' (by rwa [show i+1+n = i+(n+1) by omega]) (fun x y he ↦ hL x y (hl' he)) r'
      apply adjust next _ le_rfl le_rfl
      intro t ht; rw [K_succ,Nat.mul_assoc] at ht; omega
    apply adjust (sequential dN dj r first later) (fun _ hh ↦ hh) (cost_step S h i)
    have := band_card S h i; omega

/-- Include the low singles. The factor `10` at `K 0 = 256` is exactly the
bound `128*|T| ≤ 5*|B|`, before weakening it for the shore interface. -/
theorem clean_all (near : NearStatement V) (far : FarStatement V) (S B : Finset V) (H J : Edges V)
    (hd : Disjoint S B) (hH : On H S) (hJ : Across J S B)
    (spare : ∀ v ∈ S, 2*(nbr H S v).card ≤ (nbr J B v).card) :
    Clean S B H J (K 0) 10 ((2^50+200064)*S.card) S.card := by
  let h := fun v ↦ (nbr H S v).card
  let I := tailEdges S h H 0
  have eqn : H\I ∪ I = H := sdiff_union_of_subset (cross_sub ..)
  have dis : Disjoint (H\I ∪ I) J := eqn.symm ▸ base_spokes_disj hd hH hJ
  have r : Reserve S B h (H\I ∪ I) J := by
    rw [eqn]; intro v hv; change (nbr H S v).card + _ ≤ _; simpa [two_mul] using spare v hv
  have later (L : Edges V) (hl : L ⊆ J) (rL : Reserve S B h I L) :=
    clean_tail near far S B H hd hH S.card 0 L (by simpa using index_lt_D S.card)
      (fun x y he ↦ hJ x y (hl he)) rL
  have both := sequential sdiff_disjoint dis r (singles S B (H\I) J (K 0)) later
  rw [eqn] at both
  apply adjust both (fun _ hh ↦ hh)
  · have low : (H\I).card ≤ 2^50*S.card := low_card S H hH
    have a := card_le_card (high_sub S h 0); have b := card_le_card (high_sub S h 1)
    change (H\I).card + (100048*(high S h 0).card + 100016*(high S h 1).card) ≤ _
    omega
  · simpa using card_le_card (high_sub S h 0)

end EG.Outer.Bands
