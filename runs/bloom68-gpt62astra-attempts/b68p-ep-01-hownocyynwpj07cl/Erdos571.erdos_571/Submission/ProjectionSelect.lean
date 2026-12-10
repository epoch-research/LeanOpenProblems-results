import Submission.Interfaces

/-! Coloring and packing paths with bounded local multiplicities. -/

open Finset SimpleGraph

namespace Erdos571.Work.ProjectionAux

open Classical in
/-- Overwriting the colors on an injective list of sites, while saving their
old colors, is a bijection. In particular the extension count is exact. -/
private theorem coloring_count {I W : Type} [Fintype I] [Fintype W] (q : I → W)
    (hq : Function.Injective q) (a : I → Fin 3) :
    Fintype.card (W → Fin 3) = 3^(Fintype.card I) *
      (univ.filter fun c : W → Fin 3 => ∀ i, c (q i) = a i).card := by
  classical
  let C := univ.filter fun c : W → Fin 3 => ∀ i, c (q i) = a i
  let equiv : (W → Fin 3) ≃ (I → Fin 3) × C := {
    toFun := fun c => (c ∘ q, ⟨Function.extend q a c, mem_filter.mpr ⟨mem_univ _, hq.extend_apply _ _⟩⟩)
    invFun := fun (b, c) => Function.extend q b c.val
    left_inv := by
      intro c; funext v
      by_cases h : ∃ i, q i = v
      · obtain ⟨i, rfl⟩ := h; exact hq.extend_apply _ _ _
      · simp [Function.extend_apply' _ _ _ h]
    right_inv := by
      rintro ⟨b, c⟩; apply Prod.ext
      · exact funext fun i => hq.extend_apply b c.val i
      · apply Subtype.ext; funext v
        by_cases h : ∃ i, q i = v
        · obtain ⟨i, rfl⟩ := h
          exact (hq.extend_apply a _ i).trans ((mem_filter.mp c.property).2 i).symm
        · simp [Function.extend_apply' _ _ _ h] }
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, C] using
    Fintype.card_congr equiv

open Classical in
/-- Double count incidence between paths and compatible colorings. -/
private theorem color_many {P I W : Type} [Fintype I] [Fintype W]
    (S : Finset P) (q : P → I → W) (hq : ∀ p ∈ S, Function.Injective (q p)) (a : I → Fin 3) :
    ∃ (c : W → Fin 3) (U : Finset P), U ⊆ S ∧ (∀ p ∈ U, ∀ i, c (q p i) = a i) ∧
      S.card ≤ 3^(Fintype.card I) * U.card := by
  classical
  let r (p : P) (c : W → Fin 3) := ∀ i, c (q p i) = a i
  let U := (univ : Finset (W → Fin 3))
  have hsum : (∑ _c ∈ U, S.card) = ∑ c ∈ U, 3^(Fintype.card I) * (S.bipartiteBelow r c).card := calc
    _ = ∑ _p ∈ S, Fintype.card (W → Fin 3) := by simp [U, Nat.mul_comm]
    _ = ∑ p ∈ S, 3^(Fintype.card I) * (U.bipartiteAbove r p).card :=
      sum_congr rfl fun p hp => coloring_count _ (hq p hp) a
    _ = _ := by rw [← mul_sum, ← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (s := U) univ_nonempty hsum.le
  exact ⟨c, S.bipartiteBelow r c, filter_subset .., fun _ hp => (mem_bipartiteBelow r).mp hp |>.2, hc⟩

open Classical in
/-- Greedy packing in a reflexive symmetric conflict relation. Each selected
object pays for its entire deleted neighborhood, including itself. -/
private theorem pack_conflicts {P : Type} (r : P → P → Prop) (refl : ∀ p, r p p)
    (sym : ∀ p q, r p q → r q p) (B : ℕ) (S : Finset P)
    (load : ∀ p ∈ S, (S.filter (r p)).card ≤ B) :
    ∃ T ⊆ S, S.card ≤ B*T.card ∧ ∀ p ∈ T, ∀ q ∈ T, r p q → p = q := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let F := S.filter (r p)
    have hF : F ⊆ S := filter_subset ..
    have hpF : p ∈ F := mem_filter.mpr ⟨hp, refl p⟩
    obtain ⟨T, hT, hsize, hsep⟩ := ih (S \ F) (sdiff_ssubset hF ⟨p, hpF⟩)
      (fun q hq => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (load q (sdiff_subset hq)))
    have hTS := hT.trans (sdiff_subset : S \ F ⊆ S)
    have sep (q) (hq : q ∈ T) : ¬ r p q := fun h =>
      (mem_sdiff.mp (hT hq)).2 (mem_filter.mpr ⟨hTS hq, h⟩)
    refine ⟨insert p T, insert_subset hp hTS, ?_, ?_⟩
    · rw [card_insert_of_notMem (fun h => sep p h (refl p)), Nat.mul_succ,
        ← card_sdiff_add_card_eq_card hF]
      exact Nat.add_le_add hsize (load p hp)
    · intro u hu v hv hr
      rcases mem_insert.mp hu with he | huT
      · subst u
        rcases mem_insert.mp hv with he | hvT
        · exact he.symm
        · exact (sep _ hvT hr).elim
      · rcases mem_insert.mp hv with he | hvT
        · subst v; exact (sep _ huT (sym _ _ hr)).elim
        · exact hsep _ huT _ hvT hr

variable {W : Type} {m : ℕ}

abbrev Long (W : Type) (m : ℕ) := Word W (m+3)

def seg (p : Long W m) : Word W (m+1) := slice p 1 (m+1) (by omega)
abbrev leftV (p : Long W m) := firstV (seg p)
abbrev rightV (p : Long W m) := lastV (seg p)
abbrev internalV (p : Long W m) (i : Fin m) := seg p i.castSucc.succ

theorem seg_route {G : SimpleGraph W} {p : Long W m} (h : Route G p) : Route G (seg p) := by
  constructor
  · intro i k e
    have he := congrArg Fin.val (h.1 e)
    change 1+i.val = 1+k.val at he
    exact Fin.ext (by omega)
  · intro i; exact h.2 ⟨1+i.val, by omega⟩

def rule (i : Fin (m+2)) : Fin 3 := if i.val = 0 then 0 else if i.val = m+1 then 1 else 2

def Fits (c : W → Fin 3) (p : Long W m) : Prop := ∀ i, c (seg p i) = rule i

theorem Fits.left {c : W → Fin 3} {p : Long W m} (h : Fits c p) : c (leftV p) = 0 := by
  simpa only [leftV, firstV, rule, Fin.val_zero, if_pos] using h 0

theorem Fits.right {c : W → Fin 3} {p : Long W m} (h : Fits c p) : c (rightV p) = 1 := by
  simpa [rightV, lastV, rule] using h (Fin.last (m+1))

theorem Fits.internal {c : W → Fin 3} {p : Long W m} (h : Fits c p) (i : Fin m) :
    c (internalV p i) = 2 := by
  simpa [rule, Fin.val_succ, show i.val ≠ m by omega] using h i.castSucc.succ

/-- Conflicts are only between equal ordered pairs or overlapping interiors;
colors already separate all other roles. -/
def Clash (p q : Long W m) : Prop := (leftV p = leftV q ∧ rightV p = rightV q) ∨
  ∃ i j : Fin m, internalV p i = internalV q j

def Packed (T : Finset (Long W m)) : Prop := ∀ p ∈ T, ∀ q ∈ T, Clash p q → p = q

def selectCost (m L : ℕ) := 3^(m+2) * ((m+1)*L)

open Classical in
/-- Extract compatible representatives at a cost independent of the host size. -/
theorem select_paths [Fintype W] {G : SimpleGraph W} (S : Finset (Long W m)) {L : ℕ}
    (hS : ∀ p ∈ S, Route G p)
    (pairs : ∀ u w : W, (S.filter fun p => leftV p = u ∧ rightV p = w).card ≤ L)
    (hits : ∀ v : W, (S.filter fun p => v ∈ innerSet (seg p)).card ≤ L) :
    ∃ (c : W → Fin 3) (T : Finset (Long W m)), T ⊆ S ∧ (∀ p ∈ T, Fits c p) ∧ Packed T ∧
      S.card ≤ selectCost m L * T.card := by
  classical
  obtain ⟨c, U, hUS, hfit, hcolor⟩ := color_many S seg (fun p hp => (seg_route (hS p hp)).1) rule
  have hcolor' : S.card ≤ 3^(m+2)*U.card := by simpa only [Fintype.card_fin] using hcolor
  have load (p : Long W m) : (U.filter (Clash p)).card ≤ (m+1)*L := by
    let A := S.filter fun q => leftV q = leftV p ∧ rightV q = rightV p
    let H (i : Fin m) := S.filter fun q => internalV p i ∈ innerSet (seg q)
    have cover : U.filter (Clash p) ⊆ A ∪ univ.biUnion H := by
      intro q hq
      obtain ⟨hq, h⟩ := mem_filter.mp hq
      rcases h with ⟨hu, hw⟩ | ⟨i, j, hv⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hUS hq, hu.symm, hw.symm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr
          ⟨hUS hq, j.castSucc.succ, Nat.succ_pos _, by simp, hv.symm⟩⟩)
    have hh : (univ.biUnion H).card ≤ m*L := by
      simpa only [card_univ, Fintype.card_fin] using card_biUnion_le_card_mul univ H L (fun i _ => hits _)
    calc
      _ ≤ A.card + (univ.biUnion H).card := (card_le_card cover).trans (card_union_le ..)
      _ ≤ L + m*L := Nat.add_le_add (pairs _ _) hh
      _ = _ := by rw [Nat.succ_mul, Nat.add_comm]
  obtain ⟨T, hT, hsize, hsep⟩ := pack_conflicts Clash (fun _ => .inl ⟨rfl, rfl⟩) (by
    intro p q h
    rcases h with ⟨hu, hw⟩ | ⟨i, j, he⟩
    · exact .inl ⟨hu.symm, hw.symm⟩
    · exact .inr ⟨j, i, he.symm⟩) _ U (fun p _ => load p)
  refine ⟨c, T, hT.trans hUS, fun p hp => hfit p (hT hp), hsep, ?_⟩
  exact (hcolor'.trans (Nat.mul_le_mul_left _ hsize)).trans_eq (Nat.mul_assoc ..).symm

end Erdos571.Work.ProjectionAux
