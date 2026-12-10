import Submission.OneSideLift713
import Submission.PencilCharge713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Extend any split Fano on excellent old line labels, in an ordinary base

With `b` vertices, maximum degree `d`, and at most `m` missing partners of
each original line, `7*m + 81*(d+1) < b` suffices for four disjoint anchor
stars. Other original labels, auxiliary labels and witnesses need not be
excellent. All indicators of a copy denote actual untyped physical vertices.
-/
namespace Erdos713.OneSide
open SimpleGraph Finset Polarity
open scoped Classical

variable {V : Type*} [Fintype V] {B : SimpleGraph V} [DecidableRel B.Adj]

abbrev Branch := Option Line
private def lineOf (f : Copy H B) (i : Line) := f (.inr i)

/-- One star avoids an arbitrary `U`. The 42 is an ordered-pair bound; 21
would suffice, but the difference has no asymptotic significance. -/
private theorem star (hB : CodegUnique B) (f : Copy H B) (U : Finset V) {D M : ℕ}
    (hm : ∀ i : Line, PencilCharge.missing B (f (.inr i)) ≤ M)
    (hd : ∀ v, B.degree v ≤ D) (hb : 7*M + (U.card+42)*(D+1) < Fintype.card V) :
    ∃ e : Branch ↪ V, (∀ a, e a ∉ U) ∧
      ∀ i, B.Adj (f (.inr i)) (e (some i)) ∧ B.Adj (e none) (e (some i)) := by
  classical
  let T := (univ : Finset Line).offDiag
  let I (p : Line × Line) := B.neighborFinset (lineOf f p.1) ∩ B.neighborFinset (lineOf f p.2)
  let J := T.biUnion I
  have h1 {p : Line × Line} (hp : p ∈ T) : (I p).card ≤ 1 := by
    have hn : lineOf f p.1 ≠ lineOf f p.2 := fun he => (mem_offDiag.1 hp).2.2 (Sum.inr.inj (f.injective he))
    apply card_le_one.mpr
    intro a ha b hbb
    obtain ⟨ha1,ha2⟩ := mem_inter.1 ha
    obtain ⟨hb1,hb2⟩ := mem_inter.1 hbb
    exact hB hn ((B.mem_neighborFinset _ _).1 ha1) ((B.mem_neighborFinset _ _).1 ha2)
      ((B.mem_neighborFinset _ _).1 hb1) ((B.mem_neighborFinset _ _).1 hb2)
  have hj : J.card ≤ 42 := by
    have h := card_biUnion_le_card_mul T I 1 (fun _ hp => h1 hp)
    have h42 : T.card = 42 := by dsimp only [T]; rw [offDiag_card]; decide
    simpa only [h42,Nat.mul_one] using h
  let K := U ∪ J
  let near := K.biUnion (fun v => B.neighborFinset v)
  let miss (i : Line) := univ.filter (fun z => z = lineOf f i ∨ ¬∃ x, B.Adj z x ∧ B.Adj (lineOf f i) x)
  let missing := univ.biUnion miss
  have hmiss : missing.card ≤ 7*M := by
    have he (i : Line) : (miss i).card = PencilCharge.missing B (f (.inr i)) := by
      unfold PencilCharge.missing
      apply congrArg Finset.card
      ext z; simp [miss,lineOf]
    have h := card_biUnion_le_card_mul univ miss M (fun i _ => le_trans (he i).le (hm i))
    simpa only [card_univ, (by decide : Fintype.card Line = 7)] using h
  let bad := missing ∪ (K ∪ near)
  have near_bound : near.card ≤ K.card * D := card_biUnion_le_card_mul K (fun v => B.neighborFinset v) D
    (fun v _ => by simpa using hd v)
  have kb : K.card ≤ U.card + 42 := (card_union_le U J).trans (Nat.add_le_add_left hj _)
  have bh : bad.card ≤ 7*M + (U.card+42)*(D+1) := calc
    _ ≤ missing.card + (K.card + near.card) := (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ 7*M + (K.card + K.card*D) := Nat.add_le_add hmiss (Nat.add_le_add_left near_bound _)
    _ = 7*M + K.card*(D+1) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ kb) _
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card (s:=bad) (t:=univ)
    (by simpa only [card_univ] using bh.trans_lt hb)
  have hz0 : z ∉ K := fun h => hz (mem_union_right _ (mem_union_left _ h))
  have hz1 : z ∉ near := fun h => hz (mem_union_right _ (mem_union_right _ h))
  have good (i : Line) : ∃ a, B.Adj z a ∧ B.Adj (lineOf f i) a := by
    by_contra h
    exact hz (mem_union_left _ (mem_biUnion.2 ⟨i,mem_univ _,mem_filter.2 ⟨mem_univ _,Or.inr h⟩⟩))
  choose a az al using good
  have aK (i : Line) : a i ∉ K := fun h => hz1 (mem_biUnion.2 ⟨a i,h,(B.mem_neighborFinset _ _).2 (az i).symm⟩)
  have ai : Function.Injective a := by
    intro i j hij
    by_contra hn
    have ht : (i,j) ∈ T := mem_offDiag.2 ⟨mem_univ _,mem_univ _,hn⟩
    have hi : a i ∈ I (i,j) := mem_inter.2 ⟨(B.mem_neighborFinset _ _).2 (al i),
      (B.mem_neighborFinset _ _).2 (hij ▸ al j)⟩
    exact aK i (mem_union_right _ (mem_biUnion.2 ⟨(i,j),ht,hi⟩))
  let e : Branch ↪ V := ⟨fun o => o.elim z a, by
    rintro (_|i) (_|j) he
    · rfl
    · exact ((az j).ne he).elim
    · exact ((az i).ne he.symm).elim
    · exact congrArg some (ai he)⟩
  refine ⟨e,?_,fun i => ⟨al i,az i⟩⟩
  rintro (_|i) hmU
  · exact hz0 (mem_union_left _ hmU)
  · exact aK i (mem_union_left _ hmU)

private structure Pack (f : Copy H B) (k : ℕ) where
  arr : Fin k → Branch ↪ V
  reach : ∀ j i, B.Adj (f (.inr i)) (arr j (some i)) ∧ B.Adj (arr j none) (arr j (some i))
  old : ∀ j a v, arr j a ≠ f v
  sep : ∀ j l, j ≠ l → ∀ a b, arr j a ≠ arr l b

private theorem pack (hB : CodegUnique B) (f : Copy H B) {D M : ℕ}
    (hm : ∀ i : Line, PencilCharge.missing B (f (.inr i)) ≤ M)
    (hd : ∀ v, B.degree v ≤ D) (hb : 7*M + 81*(D+1) < Fintype.card V) :
    ∀ k, k ≤ 4 → Nonempty (Pack f k) := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨⟨Fin.elim0,fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨q⟩ := ih (by omega)
    let old := univ.map f.toEmbedding
    let used := (univ : Finset (Fin k × Branch)).image fun jb => q.arr jb.1 jb.2
    let U := old ∪ used
    have hU : U.card ≤ 39 := by
      have ho : old.card = 15 := by simp only [old,card_map,card_univ,card_vertex]
      have hu := card_image_le (f:=fun jb : Fin k × Branch => q.arr jb.1 jb.2) (s:=univ)
      have hc : (univ : Finset (Fin k × Branch)).card = 8*k := by
        simp [Branch, (by decide : Fintype.card Line = 7),Nat.mul_comm]
      have hh := card_union_le old used
      change used.card ≤ _ at hu
      rw [hc] at hu; change U.card ≤ _ at hh; omega
    obtain ⟨e,clean,reach⟩ := star hB f U hm hd (lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show U.card+42 ≤ 81 by omega)) _) hb)
    have no_old (a : Branch) (v : Vertex) : e a ≠ f v := fun he =>
      clean a (mem_union_left _ (mem_map.2 ⟨v,mem_univ _,he.symm⟩))
    have no_used (a : Branch) (j : Fin k) (b : Branch) : e a ≠ q.arr j b := fun he =>
      clean a (mem_union_right _ (mem_image.2 ⟨(j,b),mem_univ _,he.symm⟩))
    refine ⟨⟨Fin.cons e q.arr, ?_, ?_, ?_⟩⟩
    · intro j i; rcases Fin.eq_zero_or_eq_succ j with rfl|⟨j,rfl⟩
      · exact reach i
      · simpa only [Fin.cons_succ] using q.reach j i
    · intro j a v; rcases Fin.eq_zero_or_eq_succ j with rfl|⟨j,rfl⟩
      · exact no_old a v
      · simpa only [Fin.cons_succ] using q.old j a v
    · intro j l h a b
      rcases Fin.eq_zero_or_eq_succ j with rfl|⟨j,rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ l with rfl|⟨l,rfl⟩
      · exact (h rfl).elim
      · simpa only [Fin.cons_zero,Fin.cons_succ] using no_used a l b
      · simpa only [Fin.cons_zero,Fin.cons_succ] using (no_used b j a).symm
      · simpa only [Fin.cons_succ] using q.sep j l (fun he => h (congrArg Fin.succ he)) a b

private def Pack.assign {f : Copy H B} (q : Pack f 4) : SVertex → V
  | .inl (.inl p) => f (.inl p)
  | .inr (.inl l) => f (.inr l)
  | .inl (.inr (l,j)) => q.arr j (some l)
  | .inr (.inr j) => q.arr j none

omit [Fintype V] [DecidableRel B.Adj] in
private theorem Pack.arr_inj {f : Copy H B} (q : Pack f 4) {j l : Fin 4} {a b : Branch}
    (h : q.arr j a = q.arr l b) : j = l ∧ a = b := by
  by_cases hj : j = l
  · subst l; exact ⟨rfl,(q.arr j).injective h⟩
  · exact (q.sep j l hj a b h).elim

private def Pack.toCopy {f : Copy H B} (q : Pack f 4) : Copy skeleton B where
  toHom := ⟨q.assign, by
    suffices mono : ∀ p l, inc p l → B.Adj (q.assign (.inl p)) (q.assign (.inr l)) by
      rintro (p|l) (p'|l') h
      · exact False.elim h
      · exact mono p l' h
      · exact (mono p' l h).symm
      · exact False.elim h
    rintro (p|⟨i,j⟩) (l|k) hi
    · exact f.toHom.map_rel (show H.Adj (.inl p) (.inr l) from hi)
    · exact False.elim hi
    · change i = l at hi; subst l; exact (q.reach j i).1.symm
    · change j = k at hi; subst k; exact (q.reach j i).2.symm⟩
  injective' := by
    change Function.Injective q.assign
    rintro ((p|⟨i,j⟩)|(l|a)) ((p'|⟨i',j'⟩)|(l'|a')) he
      <;> dsimp only [assign] at he
      <;> first | exact (q.old _ _ _ he).elim | exact (q.old _ _ _ he.symm).elim |
        have hh := f.injective he; simp_all | have hh := q.arr_inj he; simp_all

/-- Finite excellent extension. Old labels are fixed, not just re-selected. -/
theorem extend_original (hB : CodegUnique B) (f : Copy H B) {D M : ℕ}
    (hm : ∀ i : Line, PencilCharge.missing B (f (.inr i)) ≤ M)
    (hd : ∀ v, B.degree v ≤ D) (hb : 7*M + 81*(D+1) < Fintype.card V) :
    ∃ g : Copy skeleton B, g.comp original = f := by
  obtain ⟨q⟩ := pack hB f hm hd hb 4 (by decide)
  exact ⟨q.toCopy,Copy.ext (by rintro (p|l) <;> rfl)⟩

theorem lift_excellent (hB : CodegUnique B) (f : Copy H B) {D M : ℕ}
    (hm : ∀ i : Line, PencilCharge.missing B (f (.inr i)) ≤ M)
    (hd : ∀ v, B.degree v ≤ D) (hb : 7*M + 81*(D+1) < Fintype.card V)
    (hmin : ∀ v, 0 < B.degree v → 767 ≤ B.degree v) : Nonempty (Copy F (blow B 5)) := by
  obtain ⟨g,_⟩ := extend_original hB f hm hd hb
  exact lift_skeleton g hmin

end Erdos713.OneSide
