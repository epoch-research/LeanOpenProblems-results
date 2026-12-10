import FormalConjecturesUtil

/-! Simultaneous realization of robust path connections. -/

namespace Erdos571.RichPack

open Function Finset

variable {V E : Type*} {k B : ℕ}

/-- Internal vertices of an indexed path (endpoints excluded). -/
noncomputable def inside (p : Fin (k+1) → V) : Finset V := by
  classical exact (univ.filter (fun i : Fin (k+1) => 0 < i.val ∧ i.val < k)).image p

lemma mem_inside (p : Fin (k+1) → V) (i : Fin (k+1)) (hi : 0 < i.val) (hik : i.val < k) :
    p i ∈ inside p := by
  classical
  exact mem_image_of_mem p (mem_filter.mpr ⟨mem_univ _, hi, hik⟩)

lemma card_inside_le (p : Fin (k+1) → V) : (inside p).card ≤ k := by
  classical
  refine card_image_le.trans ?_
  let t : Finset (Fin (k+1)) := univ.erase (Fin.last k)
  refine (card_le_card (t := t) (fun i hi => ?_)).trans ?_
  · exact mem_erase.mpr ⟨fun h => by simpa [h] using (mem_filter.mp hi).2.2, mem_univ _⟩
  · simp [t]

/-- A simultaneous routing with indexed, internally vertex-disjoint copies of paths, whose interiors
avoid a given set. -/
structure Routing (G : SimpleGraph V) (k : ℕ) (src dst : E → V) (s : Finset V) where
  path : E → Fin (k+1) → V
  source (e : E) : path e 0 = src e
  target (e : E) : path e (Fin.last k) = dst e
  consecutive (e : E) (i : Fin k) : G.Adj (path e i.castSucc) (path e i.succ)
  injective (e : E) : Injective (path e)
  avoids (e : E) {z : V} : z ∈ inside (path e) → z ∉ s
  disjoint {e f : E} (h : e ≠ f) : Disjoint (inside (path e)) (inside (path f))

/-- Pack robust connections into a single simultaneous realization. For the hypotheses, one can
freely pass a `RichPath` assumption from `HeavyRich`. -/
theorem route (G : SimpleGraph V) (src dst : E → V) [Fintype E] (s : Finset V)
    (budget : s.card + Fintype.card E * k ≤ B)
    (rich : ∀ e (t : Finset V), t.card ≤ B → ∃ p : Fin (k+1) → V,
      p 0 = src e ∧ p (Fin.last k) = dst e ∧
      (∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) ∧ Injective p ∧
      ∀ i : Fin (k+1), 0 < i.val → i.val < k → p i ∉ t) :
    Nonempty (Routing G k src dst s) := by
  classical
  have aux (I : Finset E) : ∃ p : E → Fin (k+1) → V,
      (∀ e ∈ I, p e 0 = src e ∧ p e (Fin.last k) = dst e ∧
        (∀ i : Fin k, G.Adj (p e i.castSucc) (p e i.succ)) ∧ Injective (p e) ∧
        Disjoint (inside (p e)) s) ∧
      ∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint (inside (p e)) (inside (p f)) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun e _ => src e, by simp⟩
    | @insert e I he ih =>
      obtain ⟨p, hv, hd⟩ := ih
      let prev := I.biUnion (fun i => inside (p i))
      have hprev : prev.card ≤ Fintype.card E * k := by
        calc
          prev.card ≤ ∑ i ∈ I, (inside (p i)).card := card_biUnion_le
          _ ≤ ∑ _i ∈ I, k := sum_le_sum (fun i _ => card_inside_le (p i))
          _ = I.card * k := by simp
          _ ≤ _ := Nat.mul_le_mul_right k I.card_le_univ
      have hB : (s ∪ prev).card ≤ B := (card_union_le s prev).trans <| by omega
      obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ := rich e (s ∪ prev) hB
      have hq : Disjoint (inside q) (s ∪ prev) := by
        apply Finset.disjoint_left.mpr
        intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        exact hq5 i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
      have hqdis (f : E) (hf : f ∈ I) : Disjoint (inside q) (inside (p f)) := by
        apply hq.mono_right
        exact fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨_, hf, hz⟩)
      refine ⟨Function.update p e q, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · simpa only [Function.update_self] using
            (And.intro hq1 ⟨hq2, hq3, hq4, hq.mono_right subset_union_left⟩)
        · have hne : f ≠ e := fun h => he (h ▸ hf)
          simpa only [Function.update_of_ne hne] using hv f hf
      · intro f hf g hg hne
        rcases mem_insert.mp hf with rfl|hf <;> rcases mem_insert.mp hg with rfl|hg
        · exact False.elim (hne rfl)
        · simpa only [Function.update_self, Function.update_of_ne (Ne.symm hne)] using hqdis g hg
        · simpa only [Function.update_self, Function.update_of_ne hne] using (hqdis f (by simpa [hne] using hf)).symm
        · have hf' : f ≠ e := fun h => he (h ▸ hf)
          have hg' : g ≠ e := fun h => he (h ▸ hg)
          simpa only [Function.update_of_ne hf', Function.update_of_ne hg'] using hd f hf g hg hne
  obtain ⟨p, hv, hd⟩ := aux univ
  exact ⟨p, fun e => (hv e (mem_univ e)).1, fun e => (hv e (mem_univ e)).2.1,
    fun e => (hv e (mem_univ e)).2.2.1, fun e => (hv e (mem_univ e)).2.2.2.1,
    fun e {_} hz => Finset.disjoint_left.mp (hv e (mem_univ e)).2.2.2.2 hz,
    fun {e f} h => hd e (mem_univ _) f (mem_univ _) h⟩

end Erdos571.RichPack
