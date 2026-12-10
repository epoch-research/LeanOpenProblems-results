import Submission.HeavyPinned
import Submission.HeavyModel
import Submission.RegularAnchored
import Submission.Realization
import Submission.LowerKernel
import Submission.LowerBridge
import Submission.AnchorSeed
import Submission.AnchorCard
import Submission.AnchorConnected
import Submission.AnchorColor
import Submission.AnchorRoot
import Submission.Euclid
import Submission.PackedUpper

/-! # Completing the anchored-subdivision construction -/
namespace Erdos571
open Finset SimpleGraph Filter Asymptotics

open scoped Classical in
/-- An excess of exceptional paths pins a second vertex seeing many rich endpoint pairs. -/
private theorem pin_from_exceptional {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (j r B C d K : ℕ) (hj : 2 ≤ j) (S : Finset (Fin (j+1) → V))
    (hw : ∀ p ∈ S, PathCount.IsWalk G p ∧ Function.Injective p)
    (hb : CleanAbund.bounded S (j-1) B)
    (hm : Fintype.card V * d^j < r*(CleanAbund.exceptional S C).card) :
    ∃ w : V, (K*d)^j ≤ (K^j*r*(B*B)) *
      E571.pairCount (fun x y : V => C < (endFiber S x y).card)
        (G.neighborFinset w) (PathCount.reach G w (j-1)) := by
  classical
  let i : Fin (j+1) := ⟨1, by omega⟩
  let T := CleanAbund.exceptional S C
  let P (w : V) := T.filter fun p => p i = w
  have hT : T.card = ∑ w : V, (P w).card :=
    card_eq_sum_card_fiberwise (s := T) (f := fun p => p i) (fun _ _ => mem_univ _)
  have havg : (∑ _w : V, d^j) < ∑ w : V, r*(P w).card := calc
    (∑ _w : V, d^j) = Fintype.card V * d^j := by simp
    _ < r*T.card := hm
    _ = _ := by rw [hT, mul_sum]
  obtain ⟨w, -, hpin⟩ := exists_lt_of_sum_lt havg
  let R (x y : V) := C < (endFiber S x y).card
  let X := G.neighborFinset w
  let Y := PathCount.reach G w (j-1)
  let good := (X ×ˢ Y).filter fun xy => R xy.1 xy.2
  let ends (p : Fin (j+1) → V) := (p 0, p (Fin.last j))
  have hgood : good.card = E571.pairCount R X Y := by
    simp only [good, E571.pairCount, card_filter, sum_product_right]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    by_cases h : R x y <;> simp [h]
  have hmap (p) (hp : p ∈ P w) : ends p ∈ good := by
    obtain ⟨hpT, hi⟩ := mem_filter.mp hp
    obtain ⟨hpS, hr⟩ := mem_filter.mp hpT
    have hwalk := (hw p hpS).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hr⟩
    · apply (G.mem_neighborFinset _ _).mpr
      rw [← hi]
      exact (hwalk ⟨0, by omega⟩).symm
    · apply PathCount.mem_reach.mpr
      refine ⟨_, hwalk.slice 1 (j-1) (by omega), hi, ?_⟩
      exact congrArg p (Fin.ext (by change 1 + (j-1) = j; omega))
  have hsplit (x y : V) : ((endFiber S x y).filter fun p => p i = w).card ≤ B*B :=
    (card_split_le S i x w y).trans <| Nat.mul_le_mul
      (hb 0 1 (by omega) (by omega) x w) (hb 1 (j-1) (by omega) le_rfl w y)
  have hcount : (P w).card ≤ (B*B)*good.card := by
    apply card_le_mul_card_image_of_maps_to hmap
    rintro ⟨x, y⟩ _
    refine (card_le_card ?_).trans (hsplit x y)
    intro p hp
    obtain ⟨hpP, he⟩ := mem_filter.mp hp
    obtain ⟨hpT, hi⟩ := mem_filter.mp hpP
    exact mem_filter.mpr ⟨mem_endFiber.mpr ⟨(mem_filter.mp hpT).1,
      congrArg Prod.fst he, congrArg Prod.snd he⟩, hi⟩
  refine ⟨w, ?_⟩
  calc
    (K*d)^j = K^j*d^j := mul_pow ..
    _ ≤ K^j*(r*(P w).card) := Nat.mul_le_mul_left _ hpin.le
    _ ≤ K^j*(r*((B*B)*good.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
    _ = _ := by rw [hgood]; ring

private theorem few_exceptional_of_anchored {R U I : Type} [Fintype R] [Fintype U] [Fintype I]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)
    (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y) (hI : Nonempty I)
    (K : ℕ) (hK : 1 ≤ K) :
    CleanAbund.FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  intro j hj hjk B r
  let t := Fintype.card (PowV R U I) + 1
  let Dens := K^j*r*(B*B)
  let budget := Fintype.card (PowV R U I) + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  let thr := pinnedBudget Dens t (m+1) budget
  let C := (j+1)*thr*(B*B)
  refine ⟨C, 4*Dens*t+1, ?_⟩
  intro V _ _ G _ _ hfree d hd hdeg S hw hb
  by_contra! hm
  obtain ⟨w, hp⟩ := pin_from_exceptional G j r B C d K hj S hw hb hm
  have hpseg : ProperSegBound S B := by
    intro a l hal _ hlj x y
    exact hb a l hal (by omega) x y
  have hbigD : d ≤ K*d := Nat.le_mul_of_pos_left _ hK
  have hpos : 0 < K*d := by omega
  have hsize : 4*Dens*t ≤ K*d := by omega
  obtain ⟨X,hX,hXw,b,Y,hbw,hbX,hY,hbY₀,hbY,hdisj,hYb,hcross⟩ :=
    anchored_fat_of_pinned G w (fun x y => C < (endFiber S x y).card) j (m+1) t Dens
      (K*d) budget hj hjk (Nat.succ_pos _) hpos hsize (fun v => by convert! (hdeg v).2) hp
      (fun x _ y _ hxy => rich_of_endFiber_large hw hpseg x y hxy)
  obtain ⟨M⟩ := Anchor.model_of_rich T c hc m G w b X Y hbw hbX hbY₀ hdisj hXw hYb
    (by rw [hX]; dsimp [t]; omega) (by rw [hY]; dsimp [t]; omega) (B := budget) le_rfl hcross
  exact hfree (M.contained hI)

private noncomputable def RootWitness.seed : RootWitness 0 where
  R := Unit
  U := Bool
  T := anchorSeed
  c := seedColor
  proper := @seedColor_ne
  conn := seed_connected.preconnected
  roots := seed_root_indep
  interior := seed_internal_edge
  shape := by rw [seed_card_edge]; simp
  upper := fun t _ ↦ seed_uniform_upper t

/-- The anchored rooted graph construction realizes every rational excess exponent. -/
theorem rational_turan_exponents :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^(α:ℝ)) := by
  intro α hα hα'
  obtain ⟨W⟩ : Nonempty (RootWitness (α-1)) := by
    apply anchorFraction_induction (P := fun x ↦ Nonempty (RootWitness x)) ⟨RootWitness.seed⟩ _ (α-1) (by linarith) (by linarith)
    rintro x hx hx' ⟨W⟩ (_|m) hk
    · omega
    rw [one_div, Nat.cast_succ, show (m:ℚ) + 1 + 1 = m + 2 by ring]
    refine ⟨W.step m hx' (Anchor.newColor W.T W.c m) (Anchor.newColor_proper W.T W.c m W.proper)
       (Anchor.roots_independent W.T W.c m W.roots)
       (Anchor.internalEdge_graph W.T W.c m W.proper W.interior)
       (Anchor.graph_preconnected W.T W.c m W.conn W.proper W.interior) ?_ ?_⟩
    · rw [Anchor.natCard_edgeSet_graph, Nat.add_comm]
    · intro t ht
      have hI : Nonempty (Fin t) := ⟨⟨0,ht⟩⟩
      have hfew := few_exceptional_of_anchored W.T W.c m W.proper hI
      have hpack := packed_bound_of_few W.T W.c m hI W.proper W.roots
        (rootedPower_preconnected W.conn inferInstance hI) hfew
      exact anchored_uniform_of_packed (by exact_mod_cast hx) (by exact_mod_cast hx')
        (W.upper t ht) hpack
  obtain ⟨u,v,h⟩ := W.interior
  obtain ⟨s, hs⟩ := Lower.power_lower_of_kernel Lower.host_kernel W.T W.roots u (W.card_le (by linarith))
  have hgoal := W.realize ⟨s,hs s (le_refl s)⟩
  simpa only [Rat.cast_sub, Rat.cast_one, add_sub_cancel] using hgoal

end Erdos571
