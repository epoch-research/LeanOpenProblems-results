import Submission.ScanMass
import Submission.ScanDecode
import Submission.ScanTree
import Submission.ScanShuffle

/-!
# Charging the marked permutations to scan stages

At a given stage, move the root of the previously accepted tree to the current
parent; the monitored letter then attaches to the old root. Every previous
parent still has just the right number of outgoing slots for its rejected
blocks. Shuffling the blocks this way makes the new permutation decodable.
-/

open List SimpleGraph
namespace Erdos548.Scan

variable {V W : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}

private def AtStage (r : V) (as : List (V × V)) (e : V × V) (z : Marked G) : Prop :=
  ∃ (f : V → Fin n) (b : V → List (Fin n)) (tail : List (Fin n)),
    z.1.1.val = word r (as ++ [e]) f b tail ∧ f e.2 = z.1.2 ∧
    Follows G as f ∧ Rejects G (as ++ [e]) f b ∧ G.Adj (f r) z.1.2

private theorem word_congr {r : V} {es : List (V × V)} {f g : V → W}
    {b c : V → List W} {t u : List W}
    (hf : ∀ v ∈ labels r es, f v = g v) (hb : ∀ e ∈ es, b e.2 = c e.2) (ht : t = u) :
    word r es f b t = word r es g c u := by
  have hseg : segment f b es = segment g c es := by
    apply List.flatMap_congr
    intro e he
    rw [hb e he, hf e.2 (by simp [labels, mem_map_of_mem (f := Prod.snd) he])]
  simp only [word, hseg, ht, hf r (by simp [labels])]

/-- A single stage admits at most one marked input per output word. -/
private theorem stage_encoding (r : V) (as : List (V × V)) (e : V × V)
    (hv : Valid [r] (as ++ [e])) :
    Nonempty ({z : Marked G // AtStage r as e z} ↪ PW n) := by
  classical
  let Z := {z : Marked G // AtStage r as e z}
  obtain ⟨bs, hbs, hs, hl, hedges⟩ := reroot_step hv
  obtain ⟨sh, hperm, hrej, hinv⟩ := exists_shuffle (W := Fin n) hv hbs hs hl
  choose f b tail hw hx hf hb ha using fun z : Z => z.property
  have newFollows (z : Z) : Follows G bs (f z) := by
    intro d hd
    rcases hedges d hd with old | rev | hlast
    · exact hf z d old
    · exact (hf z d.swap rev).symm
    · subst d
      change G.Adj (f z r) (f z e.2)
      rw [hx z]
      exact ha z
  let encode (z : Z) : PW n := ⟨word e.1 bs (f z) (sh (b z)) (tail z), by
    exact (hperm (f z) (b z) (tail z)).symm.trans ((hw z).symm ▸ z.1.1.1.property)⟩
  refine ⟨⟨encode, ?_⟩⟩
  intro z z' he
  obtain ⟨hfn, hbn, htn⟩ := decode G hbs (newFollows z) (newFollows z')
    (hrej G (f z) (b z) (hb z)) (hrej G (f z') (b z') (hb z')) (congrArg Subtype.val he)
  have hfo (v : V) (hv' : v ∈ labels r (as ++ [e])) := hfn v (hl.mem_iff.mp hv')
  have hbo := hinv (b z) (b z') hbn
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact (hw z).trans ((word_congr hfo hbo htn).trans (hw z').symm)
  · exact (hx z).symm.trans ((hfo e.2 (by simp [labels])).trans (hx z'))

private theorem valid_prefix {s : List V} {a c : List (V × V)} (h : Valid s (a ++ c)) : Valid s a := by
  induction a generalizing s with
  | nil => trivial
  | cons d a ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- Sum the one-word-per-stage bound over all stages. A missing tree makes
*every* marked neighbor chargeable, because otherwise it can be the last leaf. -/
theorem edge_bound_of_missing_tree {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) (hn : 0 < n) (habs : ¬T.IsContained G) :
    2 * G.edgeSet.ncard ≤ (Fintype.card V - 2) * n := by
  classical
  obtain ⟨r, l, es, hv, cover, edges, hlen⟩ := plan_of_tree T hT hcard
  let A (i : Fin es.length) := es.take i.val
  let E (i : Fin es.length) := es[i.val]
  have validI (i : Fin es.length) : Valid [r] (A i ++ [E i]) := by
    have h : Valid [r] es := valid_prefix hv
    have ht : Valid [r] (es.take (i.val+1) ++ es.drop (i.val+1)) := by simpa using h
    simpa only [A, E, take_append_getElem] using valid_prefix ht
  have hidx (z : Marked G) : ∃ i : Fin es.length, AtStage r (A i) (E i) z := by
    obtain ⟨y, hy, hx, hyx⟩ := marked_data z
    obtain ⟨as, cs, e, f, b, tail, hs, hw, hc, hf, hb, ha⟩ :=
      trace_of_not_isContained T G hv cover edges habs (pw_nodup z.1.1) hy hx hyx
    have hi : as.length < es.length := by simp [hs]
    let i : Fin es.length := ⟨as.length, hi⟩
    have hA : A i = as := by simp [A, i, hs]
    have hE : E i = e := by simp [E, i, hs]
    exact ⟨i, by rw [hA,hE]; exact ⟨f,b,tail,hw,hc,hf,hb,ha⟩⟩
  choose idx hidx using hidx
  let enc (i : Fin es.length) := (stage_encoding (G := G) r (A i) (E i) (validI i)).some
  let code (z : Marked G) : Fin es.length × PW n := (idx z, enc (idx z) ⟨z, hidx z⟩)
  have hinj : Function.Injective code := by
    intro z z' h
    have hi := congrArg Prod.fst h
    change idx z = idx z' at hi
    have hw := congrArg Prod.snd h
    change enc (idx z) ⟨z, hidx z⟩ = enc (idx z') ⟨z', hidx z'⟩ at hw
    have hz : AtStage r (A (idx z')) (E (idx z')) z := hi ▸ hidx z
    have hh : enc (idx z') ⟨z, hz⟩ = enc (idx z') ⟨z', hidx z'⟩ := by
      convert hw using 1
      generalize idx z' = j at hi hz ⊢
      subst j
      rfl
    exact congrArg Subtype.val ((enc _).injective hh)
  have hbound := edge_bound_of_marked_injective hn code hinj
  have he : Fintype.card V - 2 = es.length := by omega
  simpa only [he] using hbound

end Erdos548.Scan
