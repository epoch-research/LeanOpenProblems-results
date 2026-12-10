import Submission.Partition

/-!
# End-homogeneous arrays of paths

For any well-orders `J,L` and palette `C`, we want paths indexed by `J ×ₗ L`
whose pair colors depend only on the earlier index. Their geometry matters:
any path from row `i` first differs from every subsequent path at `i`.

A `Log` requests a path extending a prefix of a main path, with prescribed
colors to earlier paths and with a new entry in its row. The alphabet is the
powerset of the set of all tagged logs. When picking entry `i` of the main
path we can evaluate *every* request for row `i`, because it only consults
the earlier entries. Cantor's theorem gives an entry different from every
one of their outputs there. Once the main path is complete, request its
actual colors: at each step the main path itself certifies feasibility.
-/

namespace E595
noncomputable section

/-- `a,b` have their first disagreement at `j`. -/
def Split {J A : Type*} [LT J] (j : J) (a b : J → A) : Prop :=
  (∀ i < j, a i = b i) ∧ a j ≠ b j

theorem Split.unique {J A : Type*} [LinearOrder J] {i j : J} {a b : J → A}
    (hi : Split i a b) (hj : Split j a b) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2 (hj.1 i h)).elim
  · exact h
  · exact (hj.2 (hi.1 j h)).elim

theorem Split.extend {J A : Type*} [LinearOrder J] {i j : J} {a b c : J → A}
    (h : i < j) (hi : Split i a b) (hj : Split j b c) : Split i a c :=
  ⟨fun k hk => (hi.1 k hk).trans (hj.1 k (hk.trans h)), fun he => hi.2 (he.trans (hj.1 i h).symm)⟩

/-- A formal request at `k` can consult a request at every earlier position.
The colors requested against those positions are parameters. -/
inductive Log (K C : Type*) [LT K] : K → Type _
  | node (k : K) (p : (q : K) → q < k → C) (past : (q : K) → q < k → Log K C q) : Log K C k

abbrev Code (J L C : Type*) [LT J] [LT L] := (k : J ×ₗ L) × Log (J ×ₗ L) C k
abbrev Alphabet (J L C : Type*) [LT J] [LT L] := Set (Code J L C)
abbrev Paths (J L C : Type*) [LT J] [LT L] := J → Alphabet J L C

private def pickPath {X : Type*} [Inhabited X] (P : X → Prop) : X := open Classical in
  if h : ∃ x, P x then h.choose else default
private theorem pickPath_spec {X : Type*} [Inhabited X] {P : X → Prop} (h : ∃ x, P x) :
    P (pickPath P) := by simpa [pickPath,h] using h.choose_spec

section Array
variable {J L C : Type*} [LinearOrder J] [LinearOrder L]
local notation "K" => J ×ₗ L
local notation "A" => Alphabet J L C
local notation "X" => Paths J L C

abbrev level (k : J ×ₗ L) : J := (ofLex k).1

private theorem level_le {q k : K} (h : q < k) : level q ≤ level k :=
  Prod.Lex.monotone_fst q k h.le

-- The oracle given to a log is just the main path *strictly below* its row.
private def readLog (c : X → X → C) : {k : K} → Log K C k → ((i : J) → i < level k → A) → X
  | _, .node k p past, s =>
    let a (q : K) (h : q < k) := readLog c (past q h) (fun i hi => s i (hi.trans_le (level_le h)))
    pickPath fun z => (∀ i hi, z i = s i hi) ∧
      (∀ q h, c (a q h) z = p q h) ∧
      ∀ q h, level q = level k → z (level k) ≠ a q h (level k)

private theorem main_path [WellFoundedLT J] (c : X → X → C) :
    ∃ y : X, ∀ k (t : Log K C k), y (level k) ≠ readLog c t (fun i _ => y i) (level k) := by
  classical
  let P (i : J) (s : (j : J) → j < i → A) (v : A) :=
    ∀ (k : K) (e : level k = i) (t : Log K C k), v ≠ readLog c t (fun j hj => s j (e ▸ hj)) i
  have step (i : J) (s : (j : J) → j < i → A) : ∃ v, P i s v := by
    let f (a : Code J L C) : A := if e : level a.1 = i then
      readLog c a.2 (fun j hj => s j (e ▸ hj)) i else ∅
    obtain ⟨v,hv⟩ := Classical.not_forall.mp (Function.cantor_surjective f)
    refine ⟨v, fun k e t he => hv ⟨⟨k,t⟩, ?_⟩⟩
    simpa only [f,dif_pos e] using he.symm
  obtain ⟨y,hy⟩ := build P step
  exact ⟨y,fun k t => hy (level k) k rfl t⟩

/-- For any coloring of ordered pairs of paths, an array end-homogeneous in
lexicographic order on `J × L`. Within each row the paths split pairwise at
the row coordinate, and the same is true from this row to every later row. -/
theorem path_array [WellFoundedLT J] [WellFoundedLT L] (c : X → X → C) :
    ∃ (x : K → X) (m : K → C),
      ∀ p q : K, p < q → Split (level p) (x p) (x q) ∧ c (x p) (x q) = m p := by
  obtain ⟨y,hy⟩ := main_path c
  let ev {k : K} (t : Log K C k) := readLog c t (fun i _ => y i)
  let op (k : K) (a : (q : K) → q < k → Log K C q) : Log K C k :=
    .node k (fun q h => c (ev (a q h)) y) a
  let t : (k : K) → Log K C k := wellFounded_lt.fix op
  let x (k : K) : X := ev (t k)
  have H (k : K) : (∀ i < level k, x k i = y i) ∧
      (∀ q < k, c (x q) (x k) = c (x q) y) ∧
      ∀ q < k, level q = level k → x k (level k) ≠ x q (level k) := by
    have he : t k = op k (fun q _ => t q) := wellFounded_lt.fix_eq _ _
    let P (z : X) := (∀ i < level k, z i = y i) ∧
      (∀ q < k, c (x q) z = c (x q) y) ∧ ∀ q < k, level q = level k → z (level k) ≠ x q (level k)
    have hyP : P y := ⟨fun _ _ => rfl, fun _ _ => rfl, fun q _ he => by
      rw [← he]; exact hy q (t q)⟩
    have hx : x k = pickPath P := by
      change ev (t k) = _
      rw [he]
      rfl
    exact show P (x k) from hx ▸ pickPath_spec ⟨y,hyP⟩
  refine ⟨x,fun p => c (x p) y, fun p q h => ⟨⟨?_,?_⟩,(H q).2.1 p h⟩⟩
  · intro i hi
    exact ((H p).1 i hi).trans ((H q).1 i (hi.trans_le (level_le h))).symm
  · rcases (level_le h).lt_or_eq with hl|hl
    · rw [(H q).1 _ hl]; exact (hy p (t p)).symm
    · simpa [hl] using ((H q).2.2 p h hl).symm

end Array
end
end E595
