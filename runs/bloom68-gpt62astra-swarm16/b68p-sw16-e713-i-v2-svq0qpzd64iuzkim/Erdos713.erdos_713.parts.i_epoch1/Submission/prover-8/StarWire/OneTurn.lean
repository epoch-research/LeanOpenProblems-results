import Submission.StarWire.BadRoute

/-! # A robust single step supplies a private route on the original vertex names

The conflict count for cheapness uses labels on a *disjoint sum* of two shores. The
labels of its two types of four-stars are embedded back into one ordinary graph. We
pull a bounded forbidden set of ordinary names back through this embedding, then
read the certified word in its forward order. Endpoints may belong to the forbidden
set; only slots of strict internal stars have to avoid it.
-/

noncomputable section
open Finset Function
open scoped Classical

namespace Erdos713.WireConflict
namespace Net
variable {V E L : Type*} {G : Net V E}

private theorem chain_nodes {x y : V} {l : List E} (h : G.Chain x l y) :
    x :: l.map G.dst = l.map G.src ++ [y] := by
  induction l generalizing x with
  | nil => simpa [Chain] using h
  | cons e l ih =>
    change G.src e = x ∧ G.Chain (G.dst e) l y at h
    simp only [List.map_cons, List.cons_append, ← h.1, ih h.2]

/-- A finite, ordered (not just permutation-equivalent) view of all source states,
putting the omitted dart's source LAST, since it is the terminal state of the
return word. -/
theorem SafeReturn.ordered {v : V → Finset L} {f b : E → Finset L} {n : ℕ} {e : E}
    (r : G.SafeReturn v f b n e) :
    ∃ w : Fin (n+1) → V, w 0 = G.dst e ∧ w (Fin.last n) = G.src e ∧
      (∀ i : Fin n, ∃ a, G.src a = w i.castSucc ∧ G.dst a = w i.succ) ∧
      (∀ i j, i ≠ j → Disjoint (v (w i)) (v (w j))) ∧
      (∀ i : Fin (n+1), 0 < i.val → i.val < n → Disjoint (v (w i)) (b e)) := by
  let l := r.path.1.1
  have hlen : l.length = n := r.path.1.2
  let vs := l.map G.src ++ [G.src e]
  have hvlen : vs.length = n+1 := by simp [vs, hlen]
  let w := fun (i : Fin (n+1)) => vs[i.val]'(by rw [hvlen]; exact i.isLt)
  have hn : G.dst e :: l.map G.dst = vs := chain_nodes r.path.2
  have hlt (i : ℕ) (hi : i<n) : vs[i]'(by omega) = G.src l[i] := by
    simp [vs, List.getElem_append_left (as := l.map G.src) (i := i) (by simpa only [List.length_map, hlen] using hi)]
  have hnext (i : ℕ) (hi : i<n) : vs[i+1]'(by omega) = G.dst l[i] := by
    rw [List.getElem_of_eq hn.symm]
    simp
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · change vs[0] = _
    rw [List.getElem_of_eq hn.symm]; rfl
  · change vs[n] = _
    simp [vs, hlen, List.getElem_append_right]
  · intro i
    exact ⟨l[i.val]'(by rw [hlen]; exact i.isLt), (hlt i i.isLt).symm, (hnext i i.isLt).symm⟩
  · have hd : (vs.map v).Pairwise Disjoint := by
      have hd0 : ([v (G.src e)] ++ l.map (v ∘ G.src)).Pairwise Disjoint := by
        simpa only [List.singleton_append, Function.comp_def, List.map_cons] using r.states
      simpa only [vs, List.map_append, List.map_map, List.map_cons, List.map_nil] using
        hd0.perm List.perm_append_comm (fun h => h.symm)
    have hpair {i j : Fin (n+1)} (hij : i<j) : Disjoint (v (w i)) (v (w j)) := by
      have hei : i.val < (vs.map v).length := by rw [List.length_map, hvlen]; exact i.isLt
      have hej : j.val < (vs.map v).length := by rw [List.length_map, hvlen]; exact j.isLt
      have hd' : Disjoint ((vs.map v)[i.val]'hei) ((vs.map v)[j.val]'hej) :=
        List.pairwise_iff_getElem.mp hd i j hei hej hij
      exact (List.getElem_map v (h := hei)) ▸ (List.getElem_map v (h := hej)) ▸ hd' 
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact hpair h
    · exact (hpair h).symm
  · intro i hi hj
    have hmem : l[i.val]'(by omega) ∈ l.tail := by
      obtain ⟨a, h⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hi)
      have ha : a < l.tail.length := by rw [List.length_tail]; omega
      convert List.getElem_mem ha using 1
      rw [List.getElem_tail]; congr 1
    simpa only [w, hlt _ hj] using r.unblockState _ hmem

end Net

namespace Bip
variable {X Y M A W I : Type*} (G : Bip X Y M)

/-- Use every true state slot (I), in both shores, and remember its ordinary
label by an injection. The recovered word has ENCODED and ordinary injectivity;
no bound on supports/labels or inside-edge incompatibility is postulated. -/
theorem Robust.oneTurn {vx : X → Finset A} {vy : Y → Finset A} {f : M → Finset A} {n K : ℕ} {m : M}
    (r : G.Robust vx vy f n K m) (emb : A ↪ W)
    (u : X → I ↪ A) (v : Y → I ↪ A)
    (hu : ∀ x i, u x i ∈ vx x) (hv : ∀ y i, v y i ∈ vy y)
    (T : (I → W) → (I → W) → Prop)
    (hstep : ∀ a, T (emb ∘ u (G.left a)) (emb ∘ v (G.right a)))
    (hsymm : ∀ ⦃x y⦄, T x y → T y x)
    (B : Finset W) (hB : B.card ≤ K) :
    ∃ w : Fin (n+1) → I → W, w 0 = emb ∘ u (G.left m) ∧
      w (Fin.last n) = emb ∘ v (G.right m) ∧
      (∀ i : Fin n, T (w i.castSucc) (w i.succ)) ∧
      Injective (fun p : Fin (n+1) × I => w p.1 p.2) ∧
      (∀ (i : Fin (n+1)), 0 < i.val → i.val < n → ∀ s, w i s ∉ B) := by
  let H := B.preimage emb emb.injective.injOn
  have hH : H.card ≤ K := by simpa only [H, card_preimage] using (card_filter_le B _).trans hB
  obtain ⟨s⟩ := r H hH
  obtain ⟨p, p0, pe, hd, hdis, hblock⟩ := s.ordered
  let lab := Sum.elim u v
  have hlab (x : X ⊕ Y) i : lab x i ∈ Sum.elim vx vy x := by
    cases x with
    | inl x => exact hu x i
    | inr y => exact hv y i
  refine ⟨fun i => emb ∘ lab (p i), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [p0]; rfl
  · dsimp only; rw [pe]; rfl
  · intro i
    obtain ⟨a, hs, ht⟩ := hd i
    dsimp only
    rw [← hs, ← ht]
    cases a with
    | inl a => exact hstep a
    | inr a => exact hsymm (hstep a)
  · rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hh : lab (p i) a = lab (p j) b := emb.injective he
    by_cases hij : i = j
    · subst j
      simp [(lab (p i)).injective hh]
    · exact ((disjoint_left.mp (hdis i j hij) (hlab _ a)) (hh ▸ hlab _ b)).elim
  · intro i hi hj a ha
    exact disjoint_left.mp (hblock i hi hj) (hlab _ a) (mem_preimage.mpr ha)

end Bip
end Erdos713.WireConflict
