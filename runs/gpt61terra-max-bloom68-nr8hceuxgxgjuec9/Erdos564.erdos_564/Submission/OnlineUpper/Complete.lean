import Submission.OnlineUpper.Frame
import Submission.CanonicalUpper

/-!
# Assembling the vertex-online trie

An occupied word carries an actual selected vertex.  A query transcript is
translated to a path of occupied proper prefixes, with its edge colors valid
on the same final reservoir.
-/

namespace Erdos564Research.VertexOnlineComplete

open Erdos564Research.VertexOnlineFrame

variable {α : Type*} [DecidableEq α]

/-- Query the vertex at the current word, stopping at the first vacancy. -/
def trieChoose (P : Finset (List Bool)) (node : List Bool → α)
    (w : List Bool) : Option α :=
  if w ∈ P then some (node w) else none

/-- The actual transcript of a trie traversal supplies all occupied prefixes,
queried endpoints, and their answers, on its final common reservoir. -/
theorem trace_trie_path (χ : Finset α → Bool) (x : α)
    (P : Finset (List Bool)) (node : List Bool → α) (T : Finset α)
    {st : List Bool} {Q : Finset α} {q : ℕ} {st' : List Bool} {Q' : Finset α}
    (h : QueryTrace χ x (trieChoose P node) (fun s b => s ++ [b]) T st Q q st' Q') :
    Q ⊆ Q' ∧ ∃ bits : List Bool, st' = st ++ bits ∧ q = bits.length ∧
      ∀ pre b post, bits = pre ++ b :: post →
        st ++ pre ∈ P ∧ node (st ++ pre) ∈ Q' ∧
        ∀ z ∈ T, χ (insert z {node (st ++ pre), x}) = b := by
  classical
  induction h with
  | done st Q =>
      refine ⟨Finset.Subset.rfl, [], by simp, by simp, ?_⟩
      intro pre b post heq
      cases pre <;> simp at heq
  | @step st st' Q Q' u b q hchoose hbit hrest ih =>
      obtain ⟨hsub, bits, hword, hlen, hpath⟩ := ih
      have hst : st ∈ P := by
        by_contra hn
        simp [trieChoose, hn] at hchoose
      have hu : u = node st := by
        simpa [trieChoose, hst] using hchoose.symm
      refine ⟨(Finset.subset_insert u Q).trans hsub, b :: bits, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using hword
      · simp [hlen]
      · intro pre c post heq
        cases pre with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, _⟩ := heq
            simp only [List.append_nil]
            exact ⟨hst, hsub (by simp [hu]), by simpa [hu] using hbit⟩
        | cons a pre =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, heq⟩ := heq
            simpa [List.append_assoc] using hpath pre c post heq


/-- A prefix-closed trie, with a distinct selected vertex at each occupied
word. Every occupied descendant exposes the ancestor edge with precisely the
next bit, and the bit is valid throughout the single current reservoir. -/
structure TrieFrame (χ : Finset α → Bool) (V U S : Finset α)
    (E : Finset (Finset α)) (P : Finset (List Bool))
    (node : List Bool → α) : Prop where
  sparse : SparseFrame χ V U S E
  labels : ∀ w ∈ P, node w ∈ U
  injective : ∀ p ∈ P, ∀ w ∈ P, node p = node w → p = w
  closed : ∀ p b tail, p ++ b :: tail ∈ P → p ∈ P
  edges : ∀ p b tail, p ++ b :: tail ∈ P →
    {node p, node (p ++ b :: tail)} ∈ E ∧
    ∀ z ∈ S, χ (insert z {node p, node (p ++ b :: tail)}) = b

/-- The initial empty trie. -/
theorem trie_empty (χ : Finset α → Bool) (V : Finset α) (node : List Bool → α) :
    TrieFrame χ V ∅ V ∅ ∅ node := by
  refine ⟨sparse_empty χ V, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Commit one completed traversal: the new node is fresh, all its proper
prefixes were queried, and all old edges retain their colors on the nested
reservoir. -/
theorem trie_commit {χ : Finset α → Bool} {V U S T Q : Finset α}
    {E : Finset (Finset α)} {P : Finset (List Bool)} {node : List Bool → α}
    {x : α} {w : List Bool}
    (F : TrieFrame χ V U S E P node) (hx : x ∈ S)
    (hT : T ⊆ S.erase x)
    (hframe : SparseFrame χ V (insert x U) T (E ∪ arrivalEdges Q x))
    (hnew : w ∉ P)
    (hpath : ∀ p b tail, w = p ++ b :: tail →
      p ∈ P ∧ node p ∈ Q ∧ ∀ z ∈ T, χ (insert z {node p, x}) = b) :
    TrieFrame χ V (insert x U) T (E ∪ arrivalEdges Q x)
      (insert w P) (Function.update node w x) := by
  classical
  have hTS : T ⊆ S := hT.trans (Finset.erase_subset _ _)
  have hxU : x ∉ U := fun hh => (Finset.disjoint_left.mp F.sparse.disjoint hh) hx
  have hne (p : List Bool) (hp : p ∈ P) : p ≠ w := by
    intro he
    apply hnew
    simpa [he] using hp
  refine ⟨hframe, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp
    · rw [Function.update_of_ne (hne p hp)]
      exact Finset.mem_insert_of_mem (F.labels p hp)
  · intro p hp r hr heq
    rcases Finset.mem_insert.mp hp with hpw | hpP
    · subst p
      rcases Finset.mem_insert.mp hr with hrw | hrP
      · exact hrw.symm
      · rw [Function.update_self, Function.update_of_ne (hne r hrP)] at heq
        exact (hxU (heq ▸ F.labels r hrP)).elim
    · rcases Finset.mem_insert.mp hr with hrw | hrP
      · subst r
        rw [Function.update_of_ne (hne p hpP), Function.update_self] at heq
        exact (hxU (heq ▸ F.labels p hpP)).elim
      · rw [Function.update_of_ne (hne p hpP), Function.update_of_ne (hne r hrP)] at heq
        exact F.injective p hpP r hrP heq
  · intro p b tail hp
    rcases Finset.mem_insert.mp hp with heq | hp
    · exact Finset.mem_insert_of_mem ((hpath p b tail heq.symm).1)
    · exact Finset.mem_insert_of_mem (F.closed p b tail hp)
  · intro p b tail hp
    rcases Finset.mem_insert.mp hp with heq | hp
    · have hh := hpath p b tail heq.symm
      have hpn := hne p hh.1
      rw [Function.update_of_ne hpn, heq, Function.update_self]
      constructor
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨node p, hh.2.1, rfl⟩
      · exact hh.2.2
    · have hpP := F.closed p b tail hp
      have hpn := hne p hpP
      have hwn := hne (p ++ b :: tail) hp
      rw [Function.update_of_ne hpn, Function.update_of_ne hwn]
      obtain ⟨he, hc⟩ := F.edges p b tail hp
      exact ⟨Finset.mem_union_left _ he, fun z hz => hc z (hTS hz)⟩


/-- One whole adaptive arrival stops at the first vacant word, at depth at
most `d`, and commits its actual transcript to the global trie frame. -/
theorem trie_arrival {χ : Finset α → Bool} {V U S : Finset α}
    {E : Finset (Finset α)} {P : Finset (List Bool)} {node : List Bool → α}
    {x : α} {d : ℕ} (F : TrieFrame χ V U S E P node) (hx : x ∈ S)
    (hdepth : ∀ w ∈ P, w.length < d) :
    ∃ (T Q : Finset α) (q : ℕ) (w : List Bool),
      T ⊆ S.erase x ∧ Q ⊆ U ∧ q = w.length ∧ q ≤ d ∧
      (S.erase x).card ≤ 2 ^ q * T.card ∧ w ∉ P ∧
      TrieFrame χ V (insert x U) T (E ∪ arrivalEdges Q x)
        (insert w P) (Function.update node w x) := by
  classical
  have legit : ∀ st u, trieChoose P node st = some u → u ∈ U := by
    intro st u hc
    by_cases hst : st ∈ P
    · have he : node st = u := by simpa [trieChoose, hst] using hc
      simpa [← he] using F.labels st hst
    · simp [trieChoose, hst] at hc
  obtain ⟨Q, T, q, st, hQU, hT, hq, hcost, hframe, htrace, hstop⟩ :=
    sparse_adaptive_arrival F.sparse hx (trieChoose P node) (fun s b => s ++ [b])
      legit d []
  obtain ⟨_, bits, hword, hlen, hpath⟩ := trace_trie_path χ x P node T htrace
  have hst : st = bits := by simpa using hword
  subst st
  have hnew : bits ∉ P := by
    intro hb
    have hlt := hdepth bits hb
    rcases hstop with hnone | hfull
    · simp [trieChoose, hb] at hnone
    · omega
  have hp : ∀ p b tail, bits = p ++ b :: tail →
      p ∈ P ∧ node p ∈ Q ∧ ∀ z ∈ T, χ (insert z {node p, x}) = b := by
    intro p b tail heq
    simpa using hpath p b tail heq
  exact ⟨T, Q, q, bits, hT, hQU, hlen, hq, hcost, hnew,
    trie_commit F hx hT hframe hnew hp⟩

/-- A whole batch of adaptive halvings preserves the integer ledger. -/
theorem ledger_batch {N q a s r t : ℕ} (h : Ledger N q a s)
    (hcost : s ≤ 2 ^ r * t) : Ledger N (q + r) a t := by
  unfold Ledger at *
  have hp : 1 ≤ 2 ^ r := by
    have hp0 : 0 < (2 : ℕ) ^ r := by positivity
    omega
  have ha : a ≤ 2 ^ r * a := by nlinarith
  calc
    N ≤ 2 ^ q * (s + a) := h
    _ ≤ 2 ^ q * (2 ^ r * t + 2 ^ r * a) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hcost ha)
    _ = 2 ^ (q + r) * (t + a) := by rw [pow_add]; ring


/-- Iterate the actual arrivals.  Before the final arrival the occupied words
are shallower than `d` and the total number of queries is at most
`(d-1) * P.card`.  The final insertion may spend one extra query. -/
theorem trie_grow (χ : Finset α → Bool) (V : Finset α) (N d : ℕ)
    (hd : 1 ≤ d)
    (hfund : (2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1) ≤ N) :
    ∀ k : ℕ, ∀ (U S : Finset α) (E : Finset (Finset α))
      (P : Finset (List Bool)) (node : List Bool → α) (q : ℕ),
      TrieFrame χ V U S E P node → P.card + k = 2 ^ d →
      (∀ w ∈ P, w.length < d) → q ≤ (d - 1) * P.card →
      Ledger N q P.card S.card →
      ∃ (U' S' : Finset α) (E' : Finset (Finset α))
        (P' : Finset (List Bool)) (node' : List Bool → α) (w : List Bool),
        TrieFrame χ V U' S' E' P' node' ∧ S'.Nonempty ∧ w ∈ P' ∧ w.length = d := by
  classical
  intro k
  induction k with
  | zero =>
      intro U S E P node q F hcount hdepth hq hledger
      have hfull : 2 ^ d ≤ P.card := by omega
      obtain ⟨w, hw, hlong⟩ := exists_long_word P hfull
      have hshort := hdepth w hw
      omega
  | succ k ih =>
      intro U S E P node q F hcount hdepth hq hledger
      have ht : P.card + 1 ≤ 2 ^ d := by omega
      have hqbudget : q ≤ (d - 1) * 2 ^ d + 1 := by
        have hh := Nat.mul_le_mul_left (d - 1) (show P.card ≤ 2 ^ d by omega)
        omega
      have hremaining := ledger_remaining hledger hqbudget hfund
      have hSpos : 0 < S.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hSpos
      obtain ⟨T, Q, r, w, hT, hQU, hrlen, hr, hcost, hnew, Fnew⟩ :=
        trie_arrival F hx hdepth
      have herase : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
      have hledger0 : Ledger N q P.card ((S.erase x).card + 1) := by
        simpa only [herase] using hledger
      have hledger1 : Ledger N q (P.card + 1) (S.erase x).card :=
        ledger_delete hledger0
      have hledger2 : Ledger N (q + r) (P.card + 1) T.card :=
        ledger_batch hledger1 hcost
      have hqtotal0 : q + r ≤ (d - 1) * (P.card + 1) + 1 := by
        calc
          q + r ≤ (d - 1) * P.card + d := Nat.add_le_add hq hr
          _ = (d - 1) * (P.card + 1) + 1 := by
            rw [Nat.mul_add]
            simp only [Nat.mul_one]
            omega
      have hqtotal : q + r ≤ (d - 1) * 2 ^ d + 1 := by
        have hh := Nat.mul_le_mul_left (d - 1) ht
        omega
      have hremaining' := ledger_remaining hledger2 hqtotal hfund
      have hTpos : 0 < T.card := by omega
      have hTnon : T.Nonempty := Finset.card_pos.mp hTpos
      have hnewcard : (insert w P).card = P.card + 1 := Finset.card_insert_of_notMem hnew
      by_cases hwlast : w.length = d
      · exact ⟨insert x U, T, E ∪ arrivalEdges Q x, insert w P,
          Function.update node w x, w, Fnew, hTnon, by simp, hwlast⟩
      · have hwshort : w.length < d := by omega
        have hrsmall : r ≤ d - 1 := by omega
        have hqsmall : q + r ≤ (d - 1) * (insert w P).card := by
          rw [hnewcard, Nat.mul_add]
          simp only [Nat.mul_one]
          exact Nat.add_le_add hq hrsmall
        have hdepth' : ∀ u ∈ insert w P, u.length < d := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hwshort
          · exact hdepth u hu
        have hcount' : (insert w P).card + k = 2 ^ d := by rw [hnewcard]; omega
        have hledger' : Ledger N (q + r) (insert w P).card T.card := by
          simpa only [hnewcard] using hledger2
        exact ih (insert x U) T (E ∪ arrivalEdges Q x) (insert w P)
          (Function.update node w x) (q + r) Fnew hcount' hdepth' hqsmall hledger'


/-- Split a finite prefix immediately after its `i`th bit. -/
theorem split_take {w : List Bool} {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    w.take j = w.take i ++ w[i]'(lt_of_lt_of_le hij hj) ::
      (w.take j).drop (i + 1) := by
  have hlen : (w.take j).length = j := List.length_take_of_le hj
  have hi : i < (w.take j).length := by omega
  have heq := (List.take_append_drop i (w.take j)).symm
  rw [List.drop_eq_getElem_cons hi] at heq
  simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)] using heq

/-- Every finite prefix of an occupied word is occupied. -/
theorem trie_prefix_mem {χ : Finset α → Bool} {V U S : Finset α}
    {E : Finset (Finset α)} {P : Finset (List Bool)} {node : List Bool → α}
    (F : TrieFrame χ V U S E P node) {w : List Bool} (hw : w ∈ P)
    {i : ℕ} (hi : i ≤ w.length) : w.take i ∈ P := by
  by_cases heq : i = w.length
  · subst i
    simpa using hw
  · have hlt : i < w.length := by omega
    have hsplit : w = w.take i ++ w[i] :: w.drop (i + 1) := by
      have hh := (List.take_append_drop i w).symm
      rw [List.drop_eq_getElem_cons hlt] at hh
      exact hh
    apply F.closed (w.take i) w[i] (w.drop (i + 1))
    rw [← hsplit]
    exact hw

/-- An occupied word of depth `d` gives the exact branch required by the
certificate, with its `d+1` distinct vertices and its actual exposed bits. -/
theorem trie_extract {χ : Finset α → Bool} {V U S : Finset α}
    {E : Finset (Finset α)} {P : Finset (List Bool)} {node : List Bool → α}
    {d : ℕ} {w : List Bool} {z : α}
    (F : TrieFrame χ V U S E P node) (hw : w ∈ P) (hlen : w.length = d)
    (hz : z ∈ S) :
    ∃ (branch : Fin (d + 1) → α) (label : Fin d → Bool),
      Function.Injective branch ∧ (∀ i, branch i ∈ U) ∧
      ∀ (i : Fin d) (j : Fin (d + 1)), i.castSucc < j →
        {branch i.castSucc, branch j} ∈ E ∧
        χ (insert z {branch i.castSucc, branch j}) = label i := by
  classical
  have hle (i : Fin (d + 1)) : i.val ≤ w.length := by rw [hlen]; omega
  let branch : Fin (d + 1) → α := fun i => node (w.take i.val)
  let label : Fin d → Bool := fun i => w[i.val]'(by rw [hlen]; exact i.isLt)
  refine ⟨branch, label, ?_, ?_, ?_⟩
  · intro i j heq
    have hi : w.take i.val ∈ P := trie_prefix_mem F hw (hle i)
    have hj : w.take j.val ∈ P := trie_prefix_mem F hw (hle j)
    have heq' : w.take i.val = w.take j.val := F.injective _ hi _ hj heq
    have hlength := congrArg List.length heq'
    rw [List.length_take_of_le (hle i), List.length_take_of_le (hle j)] at hlength
    exact Fin.ext hlength
  · intro i
    exact F.labels _ (trie_prefix_mem F hw (hle i))
  · intro i j hij
    have hij' : i.val < j.val := by
      change i.val < j.val at hij
      exact hij
    have hsplit := split_take (w := w) hij' (hle j)
    have hocc : w.take i.val ++ label i :: (w.take j.val).drop (i.val + 1) ∈ P := by
      rw [← hsplit]
      exact trie_prefix_mem F hw (hle j)
    have hedges := F.edges (w.take i.val) (label i) ((w.take j.val).drop (i.val + 1)) hocc
    change {node (w.take i.val), node (w.take j.val)} ∈ E ∧
      χ (insert z {node (w.take i.val), node (w.take j.val)}) = label i
    constructor
    · simpa only [label, ← hsplit] using hedges.1
    · simpa only [label, ← hsplit] using hedges.2 z hz


/-- The full cross-arrival strategy constructs the required branch certificate
using exactly the stated funding. -/
theorem branch_certificate (d : ℕ) (hd : 1 ≤ d) :
    BranchCertificate ((2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1)) d := by
  classical
  let N : ℕ := (2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1)
  change BranchCertificate N d
  intro χ
  have hNpos : 0 < N := by dsimp [N]; positivity
  let node0 : List Bool → Fin N := fun _ => ⟨0, hNpos⟩
  have hfund : (2 ^ d + 1) * 2 ^ ((d - 1) * 2 ^ d + 1) ≤ N := by
    dsimp [N]
    exact le_rfl
  have hledger : Ledger N 0 (∅ : Finset (List Bool)).card
      (Finset.univ : Finset (Fin N)).card := by
    simp [Ledger]
  obtain ⟨U, S, E, P, node, w, F, hnon, hw, hlen⟩ :=
    trie_grow χ (Finset.univ : Finset (Fin N)) N d hd hfund (2 ^ d)
      ∅ Finset.univ ∅ ∅ node0 0
      (trie_empty χ Finset.univ node0) (by simp) (by simp) (by simp) hledger
  obtain ⟨z, hz⟩ := hnon
  obtain ⟨branch, label, hinj, hnodes, hpath⟩ := trie_extract F hw hlen hz
  exact ⟨U, S, E, z, branch, label, F.sparse, hz, hinj, hnodes, hpath⟩

/-- The unconditional raw vertex-online Ramsey bound. -/
theorem vertex_online_raw_upper {n : ℕ} (hn : 2 ≤ n) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤
      (2 ^ (2 * n - 3) + 1) *
        2 ^ (((2 * n - 3) - 1) * 2 ^ (2 * n - 3) + 1) := by
  have hd : 1 ≤ 2 * n - 3 := by omega
  exact hypergraphRamsey_le_of_branch hn (le_refl _) (branch_certificate _ hd)

/-- A simpler single-exponent form of the same unconditional bound. -/
theorem vertex_online_simple_upper {n : ℕ} (hn : 2 ≤ n) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤
      2 ^ ((2 * n - 3) * 2 ^ (2 * n - 3) + 1) := by
  have hd : 1 ≤ 2 * n - 3 := by omega
  exact (vertex_online_raw_upper hn).trans (trie_raw_le_simple _ hd)

/-- The unconditional double-exponential form.  This is an upper bound only;
it does not settle Erdős problem 564. -/
theorem vertex_online_double_upper {n : ℕ} (hn : 2 ≤ n) :
    Combinatorics.hypergraphRamsey 3 (n + 1) ≤
      2 ^ (2 ^ ((2 * n - 3) + Nat.clog 2 ((2 * n - 3) + 1))) := by
  have hd : 1 ≤ 2 * n - 3 := by omega
  exact double_upper_of_branch_certificate hn (le_refl _) hd (branch_certificate _ hd)

#print axioms branch_certificate
#print axioms vertex_online_raw_upper
#print axioms vertex_online_simple_upper
#print axioms vertex_online_double_upper

end Erdos564Research.VertexOnlineComplete
