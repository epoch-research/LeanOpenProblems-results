import Submission.EG.Pair
import Submission.EG.ClosePackets
import Submission.EG.Proxy
import Submission.EG.HeavyBlocks

/-! # Compression at one core

Count hot contacts before pairing, so the same private vertices can be used
by the proxy lift. The lift spends only the residual internal supply; its
partition can therefore be added to the already-paid packet partition.
-/

namespace EG

/-- Each shell edge has exactly one incidence on the core side. -/
private theorem shell_incidence {B L : VSet} {F : Edges} (hd : Disjoint L B) (ac : Across L B F) :
    (∑ v ∈ B, (nbr F v L).card) = F.card := by
  have eqF : Cores.between F L B = F := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => exact Cores.mem_between_mk.trans ⟨And.left, fun he => ⟨he, ac he⟩⟩
  calc
    cross F B L = cross F L B := Cores.cross_comm ..
    _ = (Cores.between F L B).card := (Heavy.card_between_eq_cross F hd).symm
    _ = F.card := congrArg Finset.card eqF

/-- The lifted and packet partitions account for the original graph with
multiplicity one, even when the exterior graph meets the low side `L`. -/
private theorem lift_ledger {T B L : VSet} {W E F F₁ U₁ U₂ : Edges}
    (hd : Disjoint L B) (ht : Disjoint T B) (onW : On T W) (onE : On B E) (ac : Across L B F)
    (hF₁ : F₁ ⊆ F) (hU₁ : U₁ ⊆ E) (hU₂ : U₂ ⊆ E \ U₁) :
    ((W ∪ F₁) ∪ U₂).val + ((F \ F₁) ∪ U₁).val = ((W ∪ F) ∪ (U₁ ∪ U₂)).val := by
  have away : Disjoint W (F ∪ E) := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hw he
      obtain ⟨xt, yt, _⟩ := onW hw
      rcases Finset.mem_union.mp he with hf | he
      · rcases ac hf with ⟨_, yb⟩ | ⟨_, xb⟩
        · exact Finset.disjoint_left.mp ht yt yb
        · exact Finset.disjoint_left.mp ht xt xb
      · exact Finset.disjoint_left.mp ht xt (onE he).1
  have fe : Disjoint F E := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro hf he
      obtain ⟨xb, yb, _⟩ := onE he
      rcases ac hf with ⟨xl, _⟩ | ⟨yl, _⟩
      · exact Finset.disjoint_left.mp hd xl xb
      · exact Finset.disjoint_left.mp hd yl yb
  have dis : Disjoint ((W ∪ F₁) ∪ U₂) ((F \ F₁) ∪ U₁) := by
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · exact away.mono_right (Finset.union_subset_union Finset.sdiff_subset hU₁)
    · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, fe.mono hF₁ hU₁⟩
    · exact Finset.disjoint_union_right.mpr ⟨fe.symm.mono (hU₂.trans Finset.sdiff_subset) Finset.sdiff_subset,
        Finset.sdiff_disjoint.mono_left hU₂⟩
  have total : ((W ∪ F₁) ∪ U₂) ∪ ((F \ F₁) ∪ U₁) = (W ∪ F) ∪ (U₁ ∪ U₂) := calc
    _ = (W ∪ ((F \ F₁) ∪ F₁)) ∪ (U₁ ∪ U₂) := by ac_rfl
    _ = _ := by rw [Finset.sdiff_union_of_subset hF₁]
  exact congrArg Finset.val ((Finset.disjUnion_eq_union _ _ dis).trans total)

/-- Pair regular contacts, then lift the remaining contacts through a proxy
using only the unused core edges. -/
theorem compression : HasCompression := by
  intro B L E F h s m D mid len hd hs onE expE ac hm hD out pairBudget proxyBudget
  let Z := B.filter (fun v => D < (nbr F v L).card)
  have zB : Z ⊆ B := Finset.filter_subset ..
  have regular (v) (hv : v ∈ B \ Z) : (nbr F v L).card ≤ D := by
    obtain ⟨hvB, hvZ⟩ := Finset.mem_sdiff.mp hv
    exact le_of_not_gt fun hot => hvZ (Finset.mem_filter.mpr ⟨hvB, hot⟩)
  have load : Z.card * D ≤ m := calc
    _ = ∑ _v ∈ Z, D := by simp
    _ ≤ ∑ v ∈ Z, (nbr F v L).card := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ B, (nbr F v L).card := Finset.sum_le_sum_of_subset zB
    _ = F.card := shell_incidence hd ac
    _ ≤ m := hm
  have zNat : Z.card ≤ m / D := (Nat.le_div_iff_mul_le hD).mpr load
  have zReal : (Z.card : ℝ) ≤ (m : ℝ) / D :=
    (le_div_iff₀ (Nat.cast_pos.mpr hD)).mpr (by exact_mod_cast load)
  obtain ⟨F₁, hF₁, one, U₁, hU₁, rem₁, paid⟩ :=
    pairReduction closePackets B L Z E F h s m D mid len hd hs onE expE ac hm hD regular out pairBudget
  have regular₁ (v) (hv : v ∈ B \ Z) : (nbr F₁ v L).card ≤ D := by
    have sub : nbr F₁ v L ⊆ nbr F v L := Finset.monotone_filter_right L (fun _ _ he => hF₁ he)
    exact (Finset.card_le_card sub).trans (regular v hv)
  have budget : Route.Budget (3*h/4) s m D 1 Z.card len := by
    refine { proxyBudget with bans := le_trans ?_ proxyBudget.bans }
    gcongr
  obtain ⟨P, J, hP, acJ, hJ, nP, lift⟩ :=
    proxyLift B L Z (E \ U₁) F₁ (3*h/4) s m D len hd hs zB (fun {_ _} he => onE (Finset.sdiff_subset he))
      rem₁ (fun {_ _} he => ac (hF₁ he)) ((Finset.card_le_card hF₁).trans hm) regular₁ one budget
  refine ⟨P, J, hP, acJ, hJ.trans (Finset.card_le_card hF₁), nP.trans (add_le_add zReal le_rfl), ?_⟩
  intro T W ht onW b cov
  obtain ⟨U₂, hU₂, rem₂, restored⟩ := lift T W ht onW b cov
  refine ⟨U₁ ∪ U₂, Finset.union_subset hU₁ (hU₂.trans Finset.sdiff_subset), ?_, ?_⟩
  · have rate : h/2 ≤ 3*(3*h/4)/4 := by linarith only [pairBudget.pos]
    simpa only [sdiff_sdiff, Finset.sup_eq_union] using Cores.expands_mono rem₂ rate
  · obtain ⟨M, hM, edgesM, cardM⟩ := restored
    obtain ⟨N, hN, edgesN, cardN⟩ := paid
    refine ⟨M + N, fun A ha => (Multiset.mem_add.mp ha).elim (hM A) (hN A), ?_, ?_⟩
    · rw [Multiset.add_bind, edgesM, edgesN]
      exact lift_ledger hd ht onW onE ac hF₁ hU₁ hU₂
    · simpa only [Multiset.card_add, Nat.cast_add, add_zero] using add_le_add cardM cardN

end EG
