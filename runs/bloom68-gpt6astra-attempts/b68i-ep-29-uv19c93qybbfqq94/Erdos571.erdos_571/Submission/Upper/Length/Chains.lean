import Submission.Upper.Length.Paths
import Submission.Upper.Avoidance

/-! Uniformly bounded avoidance for arbitrary finite chains of relation links. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function

/-- An actual family of internally disjoint injective paths with fixed ends. -/
def PathBundle {V : Type*} (G : SimpleGraph V) (j Q : ℕ) (x y : V) : Prop :=
  ∃ s : Finset (FPath G j), Q ≤ s.card ∧
    (∀ p ∈ s, p.val.start = x ∧ p.val.finish = y) ∧
    (s : Set (FPath G j)).Pairwise (fun p q => Disjoint p.interior q.interior)

namespace PathBundle
variable {V : Type*} {G : SimpleGraph V} {j Q : ℕ} {x y : V}

theorem mono {Q' : ℕ} (h : PathBundle G j Q x y) (hQ : Q' ≤ Q) :
    PathBundle G j Q' x y := by
  obtain ⟨s, hs, he, hd⟩ := h
  exact ⟨s, hQ.trans hs, he, hd⟩

theorem count_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h : PathBundle G j Q x y) : Q ≤ FPath.countBetween G j x y := by
  classical
  obtain ⟨s, hs, he, hd⟩ := h
  apply hs.trans
  let f : s → {p : FPath.From G j x // p.val.val.finish = y} :=
    fun p => ⟨⟨p.val, (he p.val p.property).1⟩, (he p.val p.property).2⟩
  have hf : Injective f := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun z : {p : FPath.From G j x // p.val.val.finish = y} => z.val.val) hpq
  simpa [FPath.countBetween] using Fintype.card_le_of_injective f hf

theorem avoids [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h : PathBundle G j Q x y) (Z : Finset V) (hZ : Z.card < Q) :
    ∃ p : FPath G j, p.val.start = x ∧ p.val.finish = y ∧ Disjoint p.interior Z := by
  obtain ⟨s, hs, he, hd⟩ := h
  obtain ⟨p, hp, hZ⟩ := FPath.bundle_avoids s Z hd (hZ.trans_le hs)
  exact ⟨p, (he p hp).1, (he p hp).2, hZ⟩

end PathBundle

namespace Length

/-- The side on which a chain of `q` links ending on the true side starts.
Recursion handles both parities without a division or subtraction convention. -/
def startSide : ℕ → Bool
  | 0 => true
  | q + 1 => !(startSide q)

@[simp] theorem startSide_zero : startSide 0 = true := rfl
@[simp] theorem startSide_succ (q : ℕ) : startSide (q + 1) = !(startSide q) := rfl

private theorem exists_fresh {V : Type*} [DecidableEq V] (S Z : Finset V)
    (h : Z.card < S.card) : ∃ v ∈ S, v ∉ Z := by
  by_contra hn
  push Not at hn
  have := card_le_card hn
  omega

/-- Replace an arbitrary number of alternating relation links by genuine
paths. Only the two endpoints may lie in `Z`. All intermediate joining
vertices are chosen fresh, and all path interiors avoid `Z`.

`B` is a single fixed reservoir/bundle budget. In particular it is independent
of the host order, the degree parameter, and the cardinality of the row set. -/
theorem chain {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Bool → Finset V) (j B : ℕ) (hj : 1 ≤ j)
    (hS : ∀ c, B ≤ (S c).card)
    (step : ∀ c, ∀ x ∈ S c, ∀ y ∈ S (!c), ∀ Z : Finset V,
      Z.card < B → ∃ p : FPath G j,
        p.val.start = x ∧ p.val.finish = y ∧ Disjoint p.interior Z)
    (q : ℕ) (hq : 1 ≤ q) (x y : V) (hx : x ∈ S (startSide q))
    (hy : y ∈ S true) (hne : x ≠ y) (Z : Finset V)
    (hZ : Z.card + q * j + 2 ≤ B) :
    ∃ p : FPath G (q * j), p.val.start = x ∧ p.val.finish = y ∧
      Disjoint p.interior Z := by
  classical
  induction q generalizing x Z with
  | zero => omega
  | succ q ih =>
    by_cases hq0 : q = 0
    · subst q
      obtain ⟨p, hp, ht, hd⟩ := step false x hx y hy Z (by omega)
      exact ⟨p.cast (by ring), by simpa using hp, by simpa using ht, by simpa using hd⟩
    · have hq' : 1 ≤ q := by omega
      let W := insert x (insert y Z)
      have hW : W.card < (S (startSide q)).card := by
        have hw : W.card ≤ Z.card + 2 := by
          exact (card_insert_le _ _).trans (by have := card_insert_le y Z; omega)
        have hqj : 0 < (q + 1) * j := by positivity
        exact (show W.card < B by omega).trans_le (hS _)
      obtain ⟨w, hw, hwZ⟩ := exists_fresh (S (startSide q)) W hW
      have hwx : w ≠ x := by simpa [W] using fun h => hwZ (by simp [W, h])
      have hwy : w ≠ y := by intro h; exact hwZ (by simp [W, h])
      have hwZ' : w ∉ Z := fun h => hwZ (by simp [W, h])
      have hbudget : (insert x Z).card + q * j + 2 ≤ B := by
        have hh := card_insert_le x Z
        rw [Nat.succ_mul] at hZ
        omega
      obtain ⟨r, hrs, hrt, hrZ⟩ := ih hq' w hw hwy (insert x Z) hbudget
      have hxout : x ∉ r.vertices := by
        intro hv
        rcases r.vertices_cases hv with h | h | h
        · exact hwx (h.trans hrs).symm
        · exact hne (h.trans hrt)
        · exact disjoint_left.mp hrZ h (mem_insert_self _ _)
      have hbudget' : (Z ∪ r.vertices).card < B := by
        have hh := card_union_le Z r.vertices
        rw [FPath.card_vertices] at hh
        rw [Nat.succ_mul] at hZ
        omega
      have hw' : w ∈ S (!(startSide (q + 1))) := by simpa using hw
      obtain ⟨s, hsx, hsw, hsZ⟩ := step (startSide (q + 1)) x hx w hw'
        (Z ∪ r.vertices) hbudget'
      have hjoin : s.val.finish = r.val.start := hsw.trans hrs.symm
      have hcross := FPath.cross_of_avoids s r hjoin (by simpa [hsx] using hxout)
        ((disjoint_union_right.mp hsZ).2)
      let p := (s.join r hjoin hcross).cast (show j + q * j = (q + 1) * j by ring)
      refine ⟨p, by simp [p, hsx], by simp [p, hrt], ?_⟩
      simpa [p] using FPath.join_interior_avoids s r hjoin hcross Z
        (disjoint_union_right.mp hsZ).1
        (disjoint_of_subset_right (subset_insert x Z) hrZ) (by simpa [hsw] using hwZ')

/-- Finite greedy simultaneous realization. The generator must avoid any set
of the displayed bounded size; this lemma then supplies all paths at once,
with pairwise disjoint interiors and the prescribed endpoint functions. -/
theorem path_family {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (src dst : E → V) (Z : Finset V)
    (choose_path : ∀ e, ∀ W : Finset V, W.card ≤ Z.card + Fintype.card E * k →
      ∃ p : FPath G k, p.val.start = src e ∧ p.val.finish = dst e ∧
        Disjoint p.interior W) :
    ∃ p : E → FPath G k,
      (∀ e, (p e).val.start = src e ∧ (p e).val.finish = dst e ∧
        Disjoint (p e).interior Z) ∧
      (∀ e e', e ≠ e' → Disjoint (p e).interior (p e').interior) := by
  classical
  have hdefault (e : E) := choose_path e Z (by omega)
  choose p₀ hp₀ using hdefault
  have aux (s : Finset E) : ∃ p : E → FPath G k,
      (∀ e ∈ s, (p e).val.start = src e ∧ (p e).val.finish = dst e ∧
        Disjoint (p e).interior Z) ∧
      (∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → Disjoint (p e).interior (p e').interior) := by
    induction s using Finset.induction with
    | empty => exact ⟨p₀, by simp, by simp⟩
    | @insert e s hes ih =>
      obtain ⟨p, hp, hd⟩ := ih
      let W := Z ∪ s.biUnion (fun i => (p i).interior)
      have hW : W.card ≤ Z.card + Fintype.card E * k := by
        calc
          W.card ≤ Z.card + (s.biUnion (fun i => (p i).interior)).card := card_union_le _ _
          _ ≤ Z.card + ∑ i ∈ s, (p i).interior.card := Nat.add_le_add_left card_biUnion_le _
          _ ≤ Z.card + s.card * k := by simp; gcongr; exact Nat.sub_le k 1
          _ ≤ _ := by gcongr; exact card_le_univ s
      obtain ⟨r, hrs, hrt, hr⟩ := choose_path e W hW
      have hrZ : Disjoint r.interior Z := disjoint_of_subset_right subset_union_left hr
      have hrp (i : E) (hi : i ∈ s) : Disjoint r.interior (p i).interior := by
        apply disjoint_of_subset_right _ hr
        intro v hv
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, hv⟩)
      refine ⟨Function.update p e r, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa using And.intro hrs (And.intro hrt hrZ)
        · have hie : i ≠ e := fun h => hes (h ▸ hi)
          simpa [Function.update_of_ne hie] using hp i hi
      · intro i hi i' hi' hne
        by_cases hie : i = e
        · subst i
          have hie' : i' ≠ e := Ne.symm hne
          have hi's : i' ∈ s := (mem_insert.mp hi').resolve_left hie'
          simpa [Function.update_of_ne hie'] using hrp i' hi's
        · have his : i ∈ s := (mem_insert.mp hi).resolve_left hie
          by_cases hie' : i' = e
          · subst i'
            simpa [Function.update_of_ne hie] using (hrp i his).symm
          · have hi's : i' ∈ s := (mem_insert.mp hi').resolve_left hie'
            simpa [Function.update_of_ne hie, Function.update_of_ne hie'] using hd i his i' hi's hne
  obtain ⟨p, hp, hd⟩ := aux univ
  exact ⟨p, fun e => hp e (mem_univ _), fun e e' h => hd e (mem_univ _) e' (mem_univ _) h⟩

end Length
end Erdos571.Upper
