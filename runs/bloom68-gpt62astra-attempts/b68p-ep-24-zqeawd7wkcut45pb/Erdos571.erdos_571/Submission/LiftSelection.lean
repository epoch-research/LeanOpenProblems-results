import Submission.Interfaces
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A constant-fraction selection from bounded-multiplicity paths. We first separate
all positions by a single coloring. A greedy packing can then charge collisions at
the same position only. -/

namespace E571.Lift
noncomputable section
open Finset
open scoped Classical

variable {W : Type}

/-- Overwrite the colors on the range of one injection by the position labels.
Remembering the overwritten colors makes this operation injective. -/
private theorem color_count {I : Type} [Fintype I] [Fintype W] (p : I → W)
    (hp : Function.Injective p) :
    (univ : Finset (W → I)).card ≤ Fintype.card I ^ Fintype.card I *
      (univ.filter fun g : W → I => ∀ i, g (p i) = i).card := by
  classical
  let A := univ.filter fun g : W → I => ∀ i, g (p i) = i
  let save (g : W → I) : (I → I) × A :=
    (g ∘ p, ⟨Function.extend p id g, mem_filter.mpr ⟨mem_univ _, hp.extend_apply id g⟩⟩)
  have hs : Function.Injective save := by
    intro g h he
    funext w
    by_cases hw : ∃ i, p i = w
    · obtain ⟨i,rfl⟩ := hw
      exact congrFun (congrArg Prod.fst he) i
    · have he' := congrFun (congrArg (fun z : (I → I) × A => (z.2 : W → I)) he) w
      simpa only [save, Function.extend_apply' _ _ _ hw] using he'
  simpa only [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, A] using
    Fintype.card_le_of_injective save hs

/-- Average the number of paths respecting an assignment of colors to vertices. -/
private theorem color_paths {I : Type} [Fintype I] [Nonempty I] [Fintype W]
    (S : Finset (I → W)) (hinj : ∀ p ∈ S, Function.Injective p) :
    ∃ (g : W → I) (T : Finset (I → W)), T ⊆ S ∧
      S.card ≤ (Fintype.card I ^ Fintype.card I) * T.card ∧ ∀ p ∈ T, ∀ i, g (p i) = i := by
  classical
  let U : Finset (W → I) := univ
  let good (g : W → I) (p : I → W) := ∀ i, g (p i) = i
  let B := Fintype.card I ^ Fintype.card I
  suffices ∃ g ∈ U, S.card ≤ B * (S.filter (good g)).card by
    obtain ⟨g,_,hg⟩ := this
    exact ⟨g,S.filter (good g),filter_subset ..,hg,fun _ hp => (mem_filter.mp hp).2⟩
  apply exists_le_of_sum_le (show U.Nonempty from univ_nonempty)
  calc
    (∑ _g ∈ U, S.card) = ∑ _p ∈ S, U.card := by simp [mul_comm]
    _ ≤ ∑ p ∈ S, B * (U.filter (good · p)).card :=
      sum_le_sum fun p hp => color_count p (hinj p hp)
    _ = B * ∑ p ∈ S, (U.filter (good · p)).card := (mul_sum ..).symm
    _ = B * ∑ g ∈ U, (S.filter (good g)).card :=
      congrArg (B * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good (s := U) (t := S)).symm
    _ = _ := mul_sum ..

/-- Greedily take one object, deleting its closed conflict neighborhood. -/
private theorem packing {α : Type} (R : α → α → Prop) [∀ p, DecidablePred (R p)] (rr : ∀ p, R p p)
    (rs : ∀ {p q}, R p q → R q p) (B : ℕ) (S : Finset α)
    (hb : ∀ p ∈ S, (S.filter (R p)).card ≤ B) :
    ∃ T ⊆ S, S.card ≤ B * T.card ∧ ∀ p ∈ T, ∀ q ∈ T, R p q → p = q := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    let U := S.filter fun q => ¬ R p q
    have hu : U ⊂ S := filter_ssubset.mpr ⟨p,hp,not_not_intro (rr p)⟩
    obtain ⟨T,hTU,hs,ht⟩ := ih U hu (fun q hq =>
      (card_le_card (filter_subset_filter _ hu.subset)).trans (hb q (hu.subset hq)))
    have avoid {q} (hq : q ∈ T) : ¬ R p q := (mem_filter.mp (hTU hq)).2
    have hpt : p ∉ T := fun h => avoid h (rr p)
    refine ⟨insert p T,insert_subset hp (hTU.trans hu.subset), ?_, ?_⟩
    · have hsum : (S.filter (R p)).card + U.card = S.card := card_filter_add_card_filter_not _
      rw [card_insert_of_notMem hpt, Nat.mul_succ, ← hsum]
      exact (Nat.add_le_add (hb p hp) hs).trans_eq (Nat.add_comm ..)
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxp | hxT <;> rcases mem_insert.mp hy with hyp | hyT
      · exact hxp.trans hyp.symm
      · exact (avoid hyT (hxp ▸ hxy)).elim
      · exact (avoid hxT (rs (hyp ▸ hxy))).elim
      · exact ht x hxT y hyT hxy

/-- In a clean family, positions have prescribed colors, the two branch positions
determine a path, and so does any one occupied interior position. -/
structure Clean (k : ℕ) (T : Finset (Seq W (k+3))) (g : W → Fin ((k+3)+1)) : Prop where
  color : ∀ p ∈ T, ∀ i, g (p i) = i
  pair_eq : ∀ {p q}, p ∈ T → q ∈ T → p 1 = q 1 → p (penIdx k) = q (penIdx k) → p = q
  inner_eq : ∀ {p q}, p ∈ T → q ∈ T → ∀ i : Fin k, p (innerIdx i) = q (innerIdx i) → p = q

def loss (k C : ℕ) := (k+4)^(k+4) * ((k+1)*C)

theorem select [Fintype W] {k C : ℕ} (S : Finset (Seq W (k+3)))
    (hinj : ∀ p ∈ S, Function.Injective p)
    (hpairs : ∀ x y, (S.filter fun p => p 1 = x ∧ p (penIdx k) = y).card ≤ C)
    (hinner : ∀ (i : Fin k) z, (S.filter fun p => p (innerIdx i) = z).card ≤ C) :
    ∃ g, ∃ T ⊆ S, S.card ≤ loss k C * T.card ∧ Clean k T g := by
  classical
  obtain ⟨g,U,hUS,hg,hcolor⟩ := color_paths S hinj
  let R (p q : Seq W (k+3)) := (q 1 = p 1 ∧ q (penIdx k) = p (penIdx k)) ∨
    ∃ i : Fin k, q (innerIdx i) = p (innerIdx i)
  have rs {p q} : R p q → R q p := by
    rintro (⟨hx,hy⟩ | ⟨i,hi⟩)
    · exact Or.inl ⟨hx.symm,hy.symm⟩
    · exact Or.inr ⟨i,hi.symm⟩
  have hb (p : Seq W (k+3)) : (U.filter (R p)).card ≤ (k+1)*C := by
    let A := S.filter fun q => q 1 = p 1 ∧ q (penIdx k) = p (penIdx k)
    let B (i : Fin k) := S.filter fun q => q (innerIdx i) = p (innerIdx i)
    calc
      _ ≤ (A ∪ univ.biUnion B).card := by
        apply card_le_card; intro q hq
        obtain ⟨hq,h⟩ := mem_filter.mp hq
        rcases h with h | ⟨i,hi⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hUS hq,h⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hUS hq,hi⟩⟩)
      _ ≤ A.card + (univ.biUnion B).card := card_union_le ..
      _ ≤ C + ∑ i, (B i).card := Nat.add_le_add (hpairs ..) card_biUnion_le
      _ ≤ C + ∑ _i : Fin k, C := Nat.add_le_add_left (sum_le_sum fun i _ => hinner i _) _
      _ = _ := by simp [Nat.succ_mul, Nat.add_comm]
  obtain ⟨T,hTU,hcard,heq⟩ := packing R (fun _ => Or.inl ⟨rfl,rfl⟩) rs ((k+1)*C) U (fun p _ => hb p)
  refine ⟨g,T,hTU.trans hUS,?_,fun p hp => hcolor p (hTU hp),?_,?_⟩
  · have hs : S.card ≤ (k+4)^(k+4) * U.card := by
      simpa only [Fintype.card_fin] using hg
    exact hs.trans ((Nat.mul_le_mul_left _ hcard).trans_eq (Nat.mul_assoc ..).symm)
  · intro p q hp hq hx hy; exact heq p hp q hq (Or.inl ⟨hx.symm, hy.symm⟩)
  · intro p q hp hq i hi; exact heq p hp q hq (Or.inr ⟨i,hi.symm⟩)

end
end E571.Lift
