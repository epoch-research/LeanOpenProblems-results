import Submission.Lower.Connected
import Submission.Lower.ExtensionLemmas

/-! # Transporting connectedness over a modeled, path-replacing extension -/

namespace Erdos571.Lower

open SimpleGraph

/-- All sites on a chain are reachable from its first vertex. -/
theorem reachable_along_chain {Y : Type*} {H : SimpleGraph Y} {k : ℕ}
    (q : Fin (k + 1) → Y)
    (step : ∀ i : Fin k, H.Adj (q i.castSucc) (q i.succ)) :
    ∀ i : Fin (k + 1), H.Reachable (q 0) (q i) :=
  Fin.induction .rfl fun i ih => ih.trans (step i).reachable

/-- To transport connectedness we may replace each source edge by an arbitrary walk,
and attach any vertices outside the image by walks. -/
theorem connected_of_walk_model {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}
    (hG : G.Connected) (f : X → Y)
    (edge : ∀ {u v}, G.Adj u v → H.Reachable (f u) (f v))
    (attach : ∀ y, ∃ x, H.Reachable (f x) y) : H.Connected := by
  have lift {u v} (hr : G.Reachable u v) : H.Reachable (f u) (f v) := by
    obtain ⟨p⟩ := hr
    induction p with
    | nil => rfl
    | cons adj _ ih => exact (edge adj).trans ih
  obtain ⟨x⟩ := hG.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f x, fun y => ?_⟩
  obtain ⟨v, h⟩ := attach y
  exact (lift (hG x v)).trans h

namespace Pattern

/-- A typed stamp for the old vertices of a subdivision with two new anchors. -/
private abbrev includeOld {r a b k : ℕ} : Fin r ⊕ Fin a →
    (Fin r ⊕ Bool) ⊕ (Fin a ⊕ Fin b × Fin (k - 1)) := Sum.map Sum.inl Sum.inl

/-- The site on a subdivided edge corresponding to its `i`-th internal vertex. -/
def midSite {k : ℕ} (i : Fin (k-1)) : Fin (k+1) := ⟨i.val + 1, by omega⟩

/-- General connectivity transfer for a typed anchored subdivision pattern.  This
form does not prescribe the chosen equivalences used to number the new pattern. -/
theorem connected_extension_template {r a b R A B k : ℕ}
    (P : Pattern r a b) (Q : Pattern R A B) (hP : (P.power 1).Connected)
    (col : Fin r ⊕ Fin a → Bool) (anchorsUsed : ∀ c : Bool, ∃ i : Fin a, col (.inr i) = c)
    (re : (Fin r ⊕ Bool) ≃ Fin R) (ie : (Fin a ⊕ Fin b × Fin (k-1)) ≃ Fin A)
    (point : Fin b → Fin (k+1) → (Fin r ⊕ Bool) ⊕ (Fin a ⊕ Fin b × Fin (k-1)))
    (zero : ∀ e, point e 0 = includeOld (P.src e))
    (last : ∀ e, point e (Fin.last k) = includeOld (P.dst e))
    (mid : ∀ e i, point e (midSite i) = .inr (.inr (e,i)))
    (step : ∀ e (i : Fin k), (Q.power 1).Adj
      (node 0 (Sum.map re ie (point e i.castSucc)))
      (node 0 (Sum.map re ie (point e i.succ))))
    (anchor : ∀ i, (Q.power 1).Adj
      (node 0 (.inl (re <| .inr <| col (.inr i)))) (node 0 (.inr (ie <| .inl i)))) :
    (Q.power 1).Connected := by
  let pack := fun v => node (0 : Fin 1) (Sum.map re ie v)
  let f := fun (x : Fin r ⊕ Fin 1 × Fin a) => pack (includeOld (collapse x))
  have path (e : Fin b) (j : Fin (k+1)) :
      (Q.power 1).Reachable (pack (includeOld (P.src e))) (pack (point e j)) := by
    rw [← zero e]
    exact reachable_along_chain (fun j => pack (point e j)) (step e) j
  refine connected_of_walk_model hP f ?_ ?_
  · rintro u v ⟨j, e, h | h⟩
    all_goals
      rcases h with ⟨rfl,rfl⟩
      have h := path e (Fin.last k)
      rw [last] at h
      simp only [f, collapse_node]
      first | exact h | exact h.symm
  · rintro (x | ⟨j, x⟩)
    · obtain ⟨i | c, rfl⟩ := re.surjective x
      · exact ⟨.inl i, .rfl⟩
      · obtain ⟨i, rfl⟩ := anchorsUsed c
        exact ⟨.inr (0, i), (anchor i).symm.reachable⟩
    · obtain rfl : j = 0 := Subsingleton.elim ..
      obtain ⟨i | ⟨e,i⟩, rfl⟩ := ie.surjective x
      · exact ⟨.inr (0, i), .rfl⟩
      · refine ⟨node 0 (P.src e), ?_⟩
        have h := path e (midSite i)
        rw [mid] at h
        change (Q.power 1).Reachable (pack (includeOld (collapse (node 0 (P.src e))))) _
        rw [collapse_node]
        exact h

end Pattern

/-- With at least one attachment per color, adding the anchors and subdividing edges
preserves connectedness of one sheet of the pattern. -/
theorem Pattern.extension_connected_aux {r a b : ℕ}
    (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool) (k : ℕ) (hk : 0 < k)
    (Q : Pattern (r+2) (a+(k-1)*b) (k*b+a))
    (src : ∀ e, Q.src (extEidx a b k e) = Sum.map (extRidx r) (extAidx a b k) (extSrc P col k e))
    (dst : ∀ e, Q.dst (extEidx a b k e) = Sum.map (extRidx r) (extAidx a b k) (extDst P col k e))
    (hP : (P.power 1).Connected) (anchorsUsed : ∀ c : Bool, ∃ i : Fin a, col (.inr i) = c) :
    (Q.power 1).Connected := by
  apply connected_extension_template P Q hP col anchorsUsed (extRidx r) (extAidx a b k) (extPoint P k)
  · intro e
    simp only [extPoint, Fin.val_zero, ↓reduceDIte]
    cases P.src e <;> rfl
  · intro e
    simp only [extPoint, Fin.val_last, hk.ne', ↓reduceDIte]
    cases P.dst e <;> rfl
  · intro e i
    have h₁ : (midSite i).val ≠ 0 := by simp [midSite]
    have h₂ : (midSite i).val ≠ k := by have := i.isLt; simp [midSite]; omega
    rw [extPoint, dif_neg h₁, dif_neg h₂]
    cases i; rfl
  · intro e i
    simpa only [src, dst, extSrc, extDst] using Q.power_adj (0 : Fin 1) (extEidx a b k <| Sum.inl (e,i))
  · intro i
    simpa only [src, dst, extSrc, extDst, Sum.map_inl, Sum.map_inr] using
      Q.power_adj (0 : Fin 1) (extEidx a b k <| Sum.inr i)

/-- Adding the two used anchors and subdividing the edges preserves connectedness. -/
theorem Pattern.extension_connected {r a b : ℕ} (P : Pattern r a b)
    (col : Fin r ⊕ Fin a → Bool) (k : ℕ) (hk : 0 < k) (hP : (P.power 1).Connected)
    (hcol : ∀ c : Bool, ∃ i : Fin a, col (.inr i) = c) :
    ((P.extension col k hk).power 1).Connected :=
  P.extension_connected_aux col k hk _ (fun _ => by simp) (fun _ => by simp) hP hcol

end Erdos571.Lower
