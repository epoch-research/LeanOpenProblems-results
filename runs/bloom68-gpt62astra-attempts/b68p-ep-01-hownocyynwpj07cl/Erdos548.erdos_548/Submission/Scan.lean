import Submission.WordDefs

/-! The greedy scan of the portion of a word strictly before a marked neighbor. -/

namespace Erdos548.Words

variable {V : Type*}

private abbrev snoc {α : Type*} {n : ℕ} (f : Fin n → α) (z : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) f z

/-- Consuming a gap and its following vertex leaves the packed word unchanged. -/
private theorem pack_snoc {s : ℕ} (x : Fin (s + 1) → V) (a : Fin s → List V)
    (gap : List V) (z : V) (rest : List V) :
    pack (snoc x z) (snoc a gap) rest = pack x a (gap ++ z :: rest) := by
  unfold pack
  rw [List.ofFn_succ_last]
  simp only [snoc, Fin.snoc_apply_zero, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc,
    Fin.snoc_last, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.singleton_append]

private theorem hits_sublist {j : ℕ} (f : Fin j → V) (a : Fin j → List V) :
    (List.ofFn f).Sublist (List.ofFn (fun i ↦ a i ++ [f i])).flatten := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc, List.singleton_append]
    exact List.sublist_append_of_sublist_right
      ((ih (fun i ↦ f i.succ) (fun i ↦ a i.succ)).cons_cons _)

private theorem injective_of_pack_nodup {j : ℕ} (x : Fin (j + 1) → V) (a : Fin j → List V)
    (rest : List V) (hn : (pack x a rest).Nodup) : Function.Injective x := by
  apply List.nodup_ofFn.mp
  refine List.Nodup.sublist ?_ hn
  rw [pack, List.ofFn_succ (f := x)]
  exact (List.sublist_append_of_sublist_left (hits_sublist (fun i ↦ x i.succ) a)).cons_cons _

/-- The first `s` successful requests. Each stage records its parent, the misses in
its gap, and the edge to the vertex accepted just after the gap. -/
private structure ScanPrefix (G : SimpleGraph V) (p : ℕ → ℕ) (s : ℕ) where
  x : Fin (s + 1) → V
  a : Fin s → List V
  stage (i : Fin s) : ∃ b : Fin (s + 1), b.val = p i.val ∧
    (∀ w ∈ a i, ¬ G.Adj (x b) w) ∧ G.Adj (x b) (x i.succ)

variable {G : SimpleGraph V} {p : ℕ → ℕ} {s : ℕ}

private def ScanPrefix.accept (P : ScanPrefix G p s) (b : Fin (s + 1)) (hb : b.val = p s)
    (gap : List V) (z : V) (hm : ∀ w ∈ gap, ¬ G.Adj (P.x b) w) (hz : G.Adj (P.x b) z) :
    ScanPrefix G p (s + 1) where
  x := snoc P.x z
  a := snoc P.a gap
  stage i := by
    cases i using Fin.lastCases with
    | cast i =>
      obtain ⟨j, hj, hm', hz'⟩ := P.stage i
      exact ⟨j.castSucc, hj, by simpa [snoc] using hm',
        by simpa only [snoc, Fin.succ_castSucc, Fin.snoc_castSucc] using hz'⟩
    | last =>
      exact ⟨b.castSucc, hb, by simpa [snoc] using hm, by simpa [snoc, Fin.succ_last] using hz⟩

/-- Appending the mark preserves the accepted parent edges and realizes the extra
root-to-mark edge (in either orientation). -/
private theorem ScanPrefix.mark_good (P : ScanPrefix G p s) {v : V} (hv : G.Adj (P.x 0) v)
    (b c : Fin (s + 2)) (h : MarkAdj s p b.val c.val) :
    G.Adj (snoc P.x v b) (snoc P.x v c) := by
  have root {b c : Fin (s + 2)} (hb : b.val = 0) (hc : c.val = s + 1) :
      G.Adj (snoc P.x v b) (snoc P.x v c) := by
    have eb : b = 0 := Fin.ext hb
    have ec : c = Fin.last (s + 1) := Fin.ext hc
    simpa [snoc, eb, ec] using hv
  have edge {b c : Fin (s + 2)} (i : Fin s) (hb : b.val = p i.val) (hc : c.val = i.val + 1) :
      G.Adj (snoc P.x v b) (snoc P.x v c) := by
    obtain ⟨j, hj, _, he⟩ := P.stage i
    have eb : b = j.castSucc := Fin.ext (hb.trans hj.symm)
    have ec : c = i.succ.castSucc := Fin.ext hc
    simpa only [eb, ec, snoc, Fin.snoc_castSucc] using he
  rcases h with ⟨hb, hc⟩ | ⟨hc, hb⟩ | ⟨i, hi, ⟨hb, hc⟩ | ⟨hc, hb⟩⟩
  · exact root hb hc
  · exact (root hc hb).symm
  · exact edge ⟨i, hi⟩ hb hc
  · exact (edge ⟨i, hi⟩ hc hb).symm

private def ScanPrefix.charge (P : ScanPrefix G p s) {v : V} (hv : G.Adj (P.x 0) v)
    (j : Fin (s + 1)) (hj : j.val = p s) (gap rest : List V)
    (hm : ∀ w ∈ gap, ¬ G.Adj (P.x j) w) : Charge G p s where
  x := snoc P.x v
  a := snoc P.a gap
  rest := rest
  good := P.mark_good hv
  miss i b hb := by
    cases i using Fin.lastCases with
    | cast i =>
      obtain ⟨k, hk, hgap, _⟩ := P.stage i
      have eb : b = k.castSucc := Fin.ext (hb.trans hk.symm)
      simpa [snoc, eb] using hgap
    | last =>
      have eb : b = j.castSucc := Fin.ext (hb.trans hj.symm)
      simpa [snoc, eb] using hm

/-- The unconsumed word has the form `before ++ v :: rest`. Search only `before`:
if it runs out, the mark is charged *before* testing whether it fits the request. -/
private theorem scan_from_prefix {r : ℕ} (hp : ∀ i < r, p i ≤ i) {word : List V}
    (hn : word.Nodup) (v : V) (rest : List V) {s : ℕ} (hs : s ≤ r) :
    ∀ (P : ScanPrefix G p s) (before : List V), G.Adj (P.x 0) v →
      pack P.x P.a (before ++ v :: rest) = word → Hosts G r p ∨
        ∃ (k : Fin r) (c : Charge G p k.val), pack c.x c.a c.rest = word ∧
          c.x (Fin.last (k.val + 1)) = v := by
  classical
  induction hs using Nat.decreasingInduction with
  | self =>
    intro P before hv hw
    have hpack := (pack_snoc P.x P.a before v rest).trans hw
    have hnod := hpack.symm ▸ hn
    exact Or.inl ⟨⟨_, injective_of_pack_nodup _ _ _ hnod⟩, P.mark_good hv⟩
  | of_succ s hs ih =>
    intro P before hv hw
    let b : Fin (s + 1) := ⟨p s, Nat.lt_succ_of_le (hp s hs)⟩
    cases hfind : before.find? (fun z ↦ decide (G.Adj (P.x b) z)) with
    | none =>
      have hm : ∀ w ∈ before, ¬ G.Adj (P.x b) w := by simpa using List.find?_eq_none.mp hfind
      let c := P.charge hv b rfl before rest hm
      refine Or.inr ⟨⟨s, hs⟩, c, (pack_snoc P.x P.a before v rest).trans hw, ?_⟩
      simp [c, ScanPrefix.charge, snoc]
    | some z =>
      obtain ⟨hz, gap, tail, heq, hmiss⟩ := List.find?_eq_some_iff_append.mp hfind
      have hm : ∀ w ∈ gap, ¬ G.Adj (P.x b) w := by simpa using hmiss
      let Q := P.accept b rfl gap z hm (of_decide_eq_true hz)
      apply ih Q tail
      · change G.Adj (snoc P.x z 0) v
        simpa [snoc] using hv
      · change pack (snoc P.x z) (snoc P.a gap) (tail ++ v :: rest) = word
        rw [pack_snoc]
        simpa [heq, List.append_assoc] using hw

/-- Scanning strictly before `v` either finishes all requests, giving a copy with
`v` as the last leaf, or gives a charge at the first unfinished request. -/
theorem charge_exists_or_hosts {V : Type*} (G : SimpleGraph V) (u v : V) (l : List V)
    (huv : G.Adj u v) (hn : (u :: l).Nodup) (hv : v ∈ l) (r : ℕ) (p : ℕ → ℕ)
    (hp : ∀ i < r, p i ≤ i) : Hosts G r p ∨
      ∃ (s : Fin r) (c : Charge G p s.val), pack c.x c.a c.rest = (u :: l) ∧
        c.x (Fin.last (s.val + 1)) = v := by
  obtain ⟨before, rest, heq⟩ := List.mem_iff_append.mp hv
  let P : ScanPrefix G p 0 := ⟨fun _ ↦ u, Fin.elim0, fun i ↦ i.elim0⟩
  apply scan_from_prefix hp hn v rest (Nat.zero_le r) P before huv
  simp [P, pack, heq]

end Erdos548.Words
