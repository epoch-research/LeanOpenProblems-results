import Submission.ESSbase
import Submission.ESSframe

/-! # Extracting a marked neighbor during a greedy prefix scan -/

namespace ESS

variable {V : Type*}

/-- The first `k` comparisons, with the ordinary (non-rerooted) delimiters. -/
private def scanPrefix (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun b => (b, b+1)

private theorem scanPrefix_succ (k : ℕ) :
    scanPrefix (k+1) = scanPrefix k ++ [(k, k+1)] := by
  simp [scanPrefix, List.range_succ]

private theorem scan_assemble_append (v : ℕ → V) (B : ℕ → List V)
    (steps₁ steps₂ : List (ℕ × ℕ)) (tail : List V) :
    assemble v B (steps₁ ++ steps₂) tail = assemble v B steps₁ (assemble v B steps₂ tail) := by
  induction steps₁ with
  | nil => rfl
  | cons step steps ih => rcases step with ⟨b,t⟩; simp [assemble, ih]

/-- Choices made after time `k` do not affect the recorded prefix. -/
private theorem scanPrefix_congr {v₁ v₂ : ℕ → V} {B₁ B₂ : ℕ → List V} (k : ℕ)
    (hv : ∀ i ≤ k, v₁ i = v₂ i) (hB : ∀ i < k, B₁ i = B₂ i) (tail : List V) :
    assemble v₁ B₁ (scanPrefix k) tail = assemble v₂ B₂ (scanPrefix k) tail := by
  induction k generalizing tail with
  | zero => rfl
  | succ k ih =>
    simp only [scanPrefix_succ, scan_assemble_append, assemble]
    rw [hv (k+1) (by omega), hB k (by omega)]
    exact ih (fun i hi => hv i (by omega)) (fun i hi => hB i (by omega)) _

/-- Deleting the blocker blocks leaves the roles in order followed by the suffix. -/
private theorem scanPrefix_sublist (v : ℕ → V) (B : ℕ → List V) (k : ℕ) (tail : List V) :
    (List.ofFn (fun i : Fin (k+1) => v i.val) ++ tail).Sublist
      (v 0 :: assemble v B (scanPrefix k) tail) := by
  induction k generalizing tail with
  | zero => simp [scanPrefix, assemble]
  | succ k ih =>
    rw [List.ofFn_succ_last, scanPrefix_succ, scan_assemble_append]
    simp only [Fin.val_castSucc, Fin.val_last, assemble, List.append_assoc, List.singleton_append]
    exact ((List.sublist_append_right (B k) (v (k+1) :: tail)).append_left _).trans (ih _)

/-- Scan up to the first marked vertex or the first success. In the latter case the mark
is still in the suffix. -/
private theorem split_at_mark_or_success (P : V → Prop) {mark : V} {l : List V} (hm : mark ∈ l) :
    ∃ (block : List V) (y : V) (rest : List V), l = block ++ y :: rest ∧
      (∀ z ∈ block, ¬ P z) ∧ (y = mark ∨ P y ∧ mark ∈ rest) := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    by_cases heq : a = mark
    · exact ⟨[], a, l, rfl, by simp, Or.inl heq⟩
    have hm' : mark ∈ l := (List.mem_cons.mp hm).resolve_left (Ne.symm heq)
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, by simp, Or.inr ⟨ha, hm'⟩⟩
    obtain ⟨block, y, rest, hcut, hneg, hout⟩ := ih hm'
    refine ⟨a :: block, y, rest, by simp [hcut], ?_, hout⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact hneg z hz

/-- A live scan has recorded `k` successes but not yet consumed the mark. -/
private def ScanLive (G : SimpleGraph V) (p : ℕ → ℕ) (word : List V) (mark : V) (k : ℕ) : Prop :=
  ∃ (v : ℕ → V) (B : ℕ → List V) (tail : List V),
    word = v 0 :: assemble v B (scanPrefix k) tail ∧ mark ∈ tail ∧ G.Adj (v 0) mark ∧
      (∀ b < k, G.Adj (v (p b)) (v (b+1))) ∧ ∀ b < k, ∀ z ∈ B b, ¬ G.Adj (v (p b)) z

/-- The marked vertex is the delimiter at comparison `k`; no success is required at `k`. -/
private def ChargeAt (G : SimpleGraph V) (p : ℕ → ℕ) (word : List V) (mark : V) (k : ℕ) : Prop :=
  ∃ (v : ℕ → V) (B : ℕ → List V) (tail : List V),
    word = v 0 :: assemble v B (originalSteps k) tail ∧ mark = v (k+1) ∧
      G.Adj (v 0) (v (k+1)) ∧ (∀ b < k, G.Adj (v (p b)) (v (b+1))) ∧
      ∀ b ≤ k, ∀ z ∈ B b, ¬ G.Adj (v (p b)) z

private theorem scan_advance {G : SimpleGraph V} {p : ℕ → ℕ} (hp : ∀ i, p i ≤ i)
    {word : List V} {mark : V} {k : ℕ} (live : ScanLive G p word mark k) :
    ChargeAt G p word mark k ∨ ScanLive G p word mark (k+1) := by
  obtain ⟨v, B, tail, hword, hmark, hroot, hadj, hneg⟩ := live
  obtain ⟨block, y, rest, hcut, hblock, hout⟩ := split_at_mark_or_success (G.Adj (v (p k))) hmark
  let v' := Function.update v (k+1) y
  let B' := Function.update B k block
  have holdV (i : ℕ) (hi : i ≤ k) : v' i = v i := Function.update_of_ne (by omega) _ _
  have holdB (i : ℕ) (hi : i < k) : B' i = B i := Function.update_of_ne (by omega) _ _
  have hnewV : v' (k+1) = y := Function.update_self ..
  have hnewB : B' k = block := Function.update_self ..
  have hword' : word = v' 0 :: assemble v' B' (scanPrefix (k+1)) rest := by
    rw [holdV 0 (Nat.zero_le k), scanPrefix_succ, scan_assemble_append]
    simp only [assemble, hnewV, hnewB]
    rw [scanPrefix_congr k holdV holdB, ← hcut]
    exact hword
  have hroot' : G.Adj (v' 0) mark := by simpa only [holdV 0 (Nat.zero_le k)] using hroot
  have hadj' (i : ℕ) (hi : i < k) : G.Adj (v' (p i)) (v' (i+1)) := by
    simpa only [holdV (p i) ((hp i).trans hi.le), holdV (i+1) hi] using hadj i hi
  have hneg' (i : ℕ) (hi : i ≤ k) : ∀ z ∈ B' i, ¬ G.Adj (v' (p i)) z := by
    rw [holdV (p i) ((hp i).trans hi)]
    by_cases h : i = k
    · subst i; simpa only [hnewB] using hblock
    · have hlt : i < k := by omega
      simpa only [holdB i hlt] using hneg i hlt
  rcases hout with heq | ⟨hy, hmark'⟩
  · left
    refine ⟨v', B', rest, hword', heq.symm.trans hnewV.symm, ?_, hadj', hneg'⟩
    simpa only [hnewV, heq] using hroot'
  · right
    refine ⟨v', B', rest, hword', hmark', hroot', ?_, fun i hi => hneg' i (by omega)⟩
    intro i hi
    by_cases h : i = k
    · subst i; simpa only [holdV (p k) (hp k), hnewV] using hy
    · exact hadj' i (by omega)

/-- In the absence of the designated embedding, scanning from the root must encounter
its marked neighbor during a comparison strictly before `j`. -/
theorem extract_charge {V : Type*} (G : SimpleGraph V) (p : ℕ → ℕ) (hp : ∀ i, p i ≤ i)
    (j : ℕ) (s : List V) (hs : s.Nodup) (q : RootNeighbor G s)
    (hfree : ¬ ∃ f : Fin (j+2) ↪ V, G.Adj (f 0) (f (Fin.last (j+1))) ∧
      ∀ i : Fin j, G.Adj (f ⟨p i, by have := hp i.val; omega⟩) (f ⟨i.val+1, by omega⟩)) :
    ∃ m < j, ∃ (v : ℕ → V) (B : ℕ → List V) (tail : List V),
      q.val.1 = v 0 :: assemble v B (originalSteps m) tail ∧ q.val.2 = v (m+1) ∧
      G.Adj (v 0) (v (m+1)) ∧ (∀ b < m, G.Adj (v (p b)) (v (b+1))) ∧
      ∀ b ≤ m, ∀ z ∈ B b, ¬ G.Adj (v (p b)) z := by
  have run (k : ℕ) :
      (∃ m < k, ChargeAt G p q.val.1 q.val.2 m) ∨ ScanLive G p q.val.1 q.val.2 k := by
    induction k with
    | zero =>
      obtain ⟨x, tail, hword, hmark, hroot⟩ := q.property.2
      exact Or.inr ⟨fun _ => x, fun _ => [], tail, hword, hmark, hroot, by simp, by simp⟩
    | succ k ih =>
      rcases ih with ⟨m, hm, hc⟩ | live
      · exact Or.inl ⟨m, by omega, hc⟩
      rcases scan_advance hp live with hc | live'
      · exact Or.inl ⟨k, by omega, hc⟩
      · exact Or.inr live'
  rcases run j with hc | live
  · exact hc
  -- The only other possibility is that all j successes occurred before the mark.
  exfalso
  apply hfree
  obtain ⟨v, B, tail, hword, hmark, hroot, hadj, _⟩ := live
  let f : Fin (j+2) → V := fun i => if i.val < j+1 then v i.val else q.val.2
  have hcast (i : Fin (j+1)) : f i.castSucc = v i.val := if_pos i.isLt
  have hlast : f (Fin.last (j+1)) = q.val.2 := if_neg (by simp)
  have hfirst : f 0 = v 0 := by simp [f]
  have hlist : List.ofFn f = List.ofFn (fun i : Fin (j+1) => v i.val) ++ [q.val.2] := by
    rw [List.ofFn_succ_last]
    simp only [hcast, hlast]
  have hsub : (List.ofFn (fun i : Fin (j+1) => v i.val) ++ [q.val.2]).Sublist q.val.1 := by
    rw [hword]
    exact ((List.singleton_sublist.mpr hmark).append_left _).trans (scanPrefix_sublist ..)
  have hf : Function.Injective f := List.nodup_ofFn.mp <|
    hlist.symm ▸ hsub.nodup (q.property.1.nodup_iff.mpr hs)
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · change G.Adj (f 0) (f (Fin.last (j+1)))
    rwa [hfirst, hlast]
  · intro i
    change G.Adj (if p i.val < j+1 then v (p i.val) else _)
      (if i.val+1 < j+1 then v (i.val+1) else _)
    rw [if_pos (by have := hp i.val; omega), if_pos (by omega)]
    exact hadj i.val i.isLt

end ESS
