import Submission.LinksWeights184
import Submission.LinksTokens184

/-! # Physical links for a sketch

Draw from each hop's own inventory and attach two independent uniform slot
labels. A disjoint transversal forbids repeated edges outright and forbids
repeated slots at any tested port on each side. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u

namespace Linking
noncomputable section
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} (R : Sketch D)

private abbrev Choice (j : Pos R) := ↥(market R j) × Slots (t^900)
private def weight (j : Pos R) (z : Choice R j) := splitProb (t^900) (prob R j z.1.val)
private def resources (j : Pos R) (z : Choice R j) : Finset (Resource (Sym2 V) V (t^900)) :=
  footprint (linkEdges z.1.val) (fun b => tested b (key R j)) (fun b => endpoint b z.1.val) z.2

private theorem selection (ht : 20000000 ≤ t) :
    ∃ f : ∀ j, Choice R j, (∀ j, 0 < weight R j (f j)) ∧
      Pairwise fun i j => Disjoint (resources R i (f i)) (resources R j (f j)) := by
  have hn : 0 < t^900 := pow_pos (by omega) _
  apply independentTransversal (weight R) (resources R)
  · intro j z; exact div_nonneg (div_nonneg (prob_nonneg R j _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · intro j
    exact (split_total (fun a : market R j => prob R j a.val) hn).trans
      ((sum_coe_sort _ (prob R j)).trans (prob_total R j))
  · intro j z; exact footprint_card _ card_le_two _ _ _
  · rintro (e | ⟨b,x,s⟩)
    · apply le_trans _ (edge_load R e)
      apply le_of_eq (sum_congr rfl ?_); intro j _
      exact (split_edge (fun a : market R j => prob R j a.val) (fun a => linkEdges a.val)
        (fun b => tested b (key R j)) (fun a b => endpoint b a.val) hn e).trans
          (subtype_chance R j (fun a => e ∈ linkEdges a))
    · let hit (j : Pos R) := chance R j (fun a => tested b (key R j) ∧ endpoint b a = x)
      calc
        _ = ∑ j, hit j / (t^900 : ℕ) := by
          apply sum_congr rfl; intro j _
          exact (split_token (fun a : market R j => prob R j a.val) (fun a => linkEdges a.val)
            (fun b => tested b (key R j)) (fun a b => endpoint b a.val) hn b x s).trans
              (congrArg (fun v : ℝ => v / (t^900 : ℕ))
                (subtype_chance R j (fun a => tested b (key R j) ∧ endpoint b a = x)))
        _ = (∑ j, hit j) / (t^900 : ℕ) := (sum_div ..).symm
        _ ≤ 1 / 100 := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr <| calc
          (∑ j, hit j) ≤ (t^900 : ℕ) / (100 : ℝ) := port_load R ht b x
          _ = _ := by ring

/-- On a fixed side, positions using a particular port inject into its slots. -/
private theorem side_card (f : ∀ j, Choice R j)
    (hd : Pairwise fun i j => Disjoint (resources R i (f i)) (resources R j (f j))) (b : Bool) (x : V) :
    (univ.filter fun j => tested b (key R j) ∧ endpoint b (f j).1.val = x).card ≤ t^900 := by
  let slot (j : Pos R) := slotAt b (f j).2
  apply le_trans _ (show (univ : Finset (Fin (t^900))).card = t^900 by simp).le
  apply card_le_card_of_injOn slot (fun _ _ => mem_univ _)
  intro i hi j hj hs
  by_contra hne
  have mem : Sum.inr (b,x,slot i) ∈ resources R i (f i) :=
    (token_mem ..).mpr ⟨(mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2, rfl⟩
  exact disjoint_left.mp (hd hne) mem ((token_mem ..).mpr
    ⟨(mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2, hs.symm⟩)

end
end Linking

/-- In particular the three vertices of each chosen link are distinct and
its raw weight is positive, including when the right port is special. -/
theorem Links.geometry {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
    {F : Fans J B P} {D : Ready F} {R : Sketch D} (L : Links R) (j : Positions R.routes) :
    Linking.Geometry J B (hopAt R.routes j).key (L.link j) :=
  Linking.geometry B (R.known j) (mem_filter.mp (L.ok j)).1

open Linking in
/-- Every sufficiently large sketch has a realization by disjoint physical
links, with the combined load of ordinary port occurrences at most `t^930`. -/
theorem links_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} {D : Ready F}
      (R : Sketch D), Nonempty (Links R) := by
  refine ⟨20000000, ?_⟩
  intro V _ t ht J B P F D R
  obtain ⟨f,_,hd⟩ := selection R ht
  let link (j : Pos R) := (f j).1.val
  refine ⟨⟨link, fun j => (f j).1.property, ?_, ?_⟩⟩
  · intro i j hne
    apply disjoint_left.mpr; intro e hi hj
    exact disjoint_left.mp (hd hne) ((physical_mem ..).mpr hi) ((physical_mem ..).mpr hj)
  · intro x
    have hl : (univ.filter fun j => (link j).1 = x).card ≤ t^900 := by
      simpa [link, tested, endpoint] using side_card R f hd false x
    have hr : (univ.filter fun j => ordinary (key R j).2 ∧ (link j).2.2 = x).card ≤ t^900 := by
      simpa [link, tested, endpoint] using side_card R f hd true x
    rw [filter_or]
    apply (card_union_le ..).trans ((Nat.add_le_add hl hr).trans ?_)
    rw [← two_mul]
    exact Router.scale_le (by omega) (by omega) (by decide)

end EG184
