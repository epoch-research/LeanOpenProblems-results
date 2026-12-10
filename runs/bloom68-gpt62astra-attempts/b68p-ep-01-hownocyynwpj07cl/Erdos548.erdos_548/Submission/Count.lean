import Submission.Scan
import Submission.Encode
import Submission.Reorder

/-!
# Double counting permutations with a marked neighbor of their first vertex

Delete one leaf of the target tree, root the remainder at its parent, and order the
remaining `r = k - 1` edges parent before child. Given a vertex permutation (a word),
use its first letter for the root. Scan the word, accepting the first neighbor of each
requested parent in turn. Mark any neighbor of the first letter. If the scan finishes
strictly before the mark, the mark itself supplies the deleted leaf.

Otherwise, let `s` be the number of successful requests before the mark. The accepted
letters and mark realize a different tree: the first `s` edges and the root-to-mark
edge. Reroot it at the parent requested at stage `s`. Its parent requests are now a
permutation of the original requests through stage `s` (`exists_reorder`). Move each
gap of rejected letters to a request for the same parent, and order the distinguished
letters in the new tree order. Scanning this word recovers the distinguished letters
and the gaps uniquely (`encode_injective`). Thus in the absence of a copy there are
at most `r` marked words per permutation *on average*. The average number of marks is
the average degree, giving the desired bound.
-/

namespace Erdos548.Words

private abbrev PermWord (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Marked {n : ℕ} (G : SimpleGraph (Fin (n+1))) :=
  {z : PermWord (n+1) × Fin (n+1) // G.Adj (z.1 0) z.2}

/-- Repacking a permutation of the vertex word still gives a vertex word. -/
private theorem exists_perm_word {n : ℕ} {w : PermWord n} {l : List (Fin n)}
    (hl : l.Perm (List.ofFn (⇑w))) : ∃ e : PermWord n, List.ofFn (⇑e) = l := by
  classical
  have len : n = l.length := by simpa using hl.length_eq.symm
  have hn := hl.nodup_iff.mpr (List.nodup_ofFn_ofInjective w.injective)
  have hm : ∀ v : Fin n, v ∈ l := fun v ↦ hl.mem_iff.mpr ((List.mem_ofFn' _ _).mpr (w.surjective v))
  let e := (finCongr len).trans (List.Nodup.getEquivOfForallMemList l hn hm)
  refine ⟨e, List.ext_get (by simpa using len) ?_⟩
  intro i hi hi'
  rw [List.get_ofFn]
  rfl

/-- For a fixed stage the rerooted scan decodes a charge. Keeping the stage lets
us recover charges from all the stages at once. -/
private theorem sigma_encode_inj {V : Type*} {G : SimpleGraph V} {r : ℕ} {p : ℕ → ℕ}
    (h : (s : Fin r) → Reorder s.val p) : Function.Injective
      (fun c : Σ s : Fin r, Charge G p s.val ↦ (c.1, encode (h c.1) c.2)) := by
  rintro ⟨s,c⟩ ⟨t,d⟩ heq
  have hst : s = t := congrArg Prod.fst heq
  subst t
  have hcd : c = d := encode_injective (h s) (congrArg Prod.snd heq)
  cases hcd
  rfl

private theorem marked_card_le {n r : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj]
    (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i) (hG : ¬ Hosts G r p) :
    Fintype.card (Marked G) ≤ r * Fintype.card (PermWord (n+1)) := by
  classical
  let h (s : Fin r) := (exists_reorder s.val p (fun i hi ↦ hp i (hi.trans_lt s.isLt))).some
  have charge (z : Marked G) : ∃ c : Σ s : Fin r, Charge G p s.val,
      pack c.2.x c.2.a c.2.rest = List.ofFn (⇑z.val.1) ∧
      c.2.x (Fin.last (c.1.val + 1)) = z.val.2 := by
    let w := z.val.1
    let v := z.val.2
    let l := List.ofFn (fun i : Fin n ↦ w i.succ)
    have heq : List.ofFn (⇑w) = w 0 :: l := List.ofFn_succ
    have hn : (w 0 :: l).Nodup := heq ▸ List.nodup_ofFn_ofInjective w.injective
    have hmem : v ∈ w 0 :: l := heq ▸ (List.mem_ofFn' _ _).mpr (w.surjective v)
    have hv : v ∈ l := (List.mem_cons.mp hmem).resolve_left z.property.ne.symm
    obtain ⟨s,c,hw,hm⟩ := (charge_exists_or_hosts G (w 0) v l z.property hn hv r p hp).resolve_left hG
    exact ⟨⟨s,c⟩, hw.trans heq.symm, hm⟩
  choose c hc hm using charge
  let enc (z : Marked G) := encode (h (c z).1) (c z).2
  have hw (z : Marked G) : ∃ e : PermWord (n+1), List.ofFn (⇑e) = enc z := by
    apply exists_perm_word (w := z.val.1)
    rw [← hc z]
    exact encode_perm _ _
  choose e he using hw
  let f (z : Marked G) := ((c z).1, e z)
  have hinj : Function.Injective f := by
    intro z z' hz
    have hs : (c z).1 = (c z').1 := congrArg Prod.fst hz
    have hw' : e z = e z' := congrArg Prod.snd hz
    have hx : enc z = enc z' := by rw [← he z, ← he z', hw']
    have hc' : c z = c z' := sigma_encode_inj h (Prod.ext hs hx)
    apply Subtype.ext
    apply Prod.ext
    · apply Equiv.ext
      have hl : List.ofFn (⇑z.val.1) = List.ofFn (⇑z'.val.1) := by rw [← hc z, ← hc z', hc']
      exact congrFun (List.ofFn_inj.mp hl)
    · rw [← hm z, ← hm z', hc']
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- To place an arbitrary dart on a word, swap its tail to the head and remember
its old position. The swapped word has its neighbor marked. -/
private theorem dart_word_card_le {n : ℕ} (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj] :
    Fintype.card (PermWord (n+1)) * Fintype.card G.Dart ≤ Fintype.card (Marked G) * (n+1) := by
  classical
  let f (z : PermWord (n+1) × G.Dart) : Marked G × Fin (n+1) :=
    let i := z.1.symm z.2.fst
    let w := (Equiv.swap i 0).trans z.1
    (⟨(w,z.2.snd), by simp [w, i]⟩,i)
  let g (z : Marked G × Fin (n+1)) : PermWord (n+1) × G.Dart :=
    ((Equiv.swap z.2 0).trans z.1.val.1, ⟨(z.1.val.1 0,z.1.val.2), z.1.property⟩)
  have hgf : Function.LeftInverse g f := by
    intro z
    apply Prod.ext
    · apply Equiv.ext; intro i
      simp [f, g, Equiv.swap_apply_self]
    · apply SimpleGraph.Dart.ext
      simp [g, f]
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hgf.injective

/-- The marked-word bound written as an edge-density bound. -/
theorem edges_le_of_not_hosts {n r : ℕ} (G : SimpleGraph (Fin (n+1)))
    (p : ℕ → ℕ) (hp : ∀ i < r, p i ≤ i) (hG : ¬ Hosts G r p) :
    2 * G.edgeSet.ncard ≤ r * (n+1) := by
  classical
  have h := (dart_word_card_le G).trans (Nat.mul_le_mul_right (n+1) (marked_card_le G p hp hG))
  have h' : Fintype.card (PermWord (n+1)) * Fintype.card G.Dart ≤
      Fintype.card (PermWord (n+1)) * (r * (n+1)) :=
    h.trans_eq (by ac_rfl)
  have he := Nat.le_of_mul_le_mul_left h' Fintype.card_pos
  rw [G.dart_card_eq_twice_card_edges] at he
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact he

end Erdos548.Words
