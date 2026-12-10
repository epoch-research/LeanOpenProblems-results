import Submission.CombSpec

/-!
# Combs with prescribed splitting levels

A history at `i` records the colors on levels strictly below `i`. A pool at `i` has one
leaf for each history: if possible, a leaf matching the history against the candidates
it selects in the earlier pools. The digit at level `i` of the master leaf is chosen by
diagonalizing against this pool. Once all pools and the master leaf are fixed, a second
well-founded recursion reads the colors against the master to select a path of candidates.
-/

namespace Erdos595Proof

universe u

variable {L K : Type u} [LinearOrder L]

private abbrev History (K : Type u) (i : L) := Set.Iio i → K
private abbrev Digit (L K : Type u) [LinearOrder L] := (Σ i : L, History K i) → Bool
private abbrev Leaf (L K : Type u) [LinearOrder L] := L → Digit L K
private abbrev Pool (K : Type u) (i : L) := History K i → Leaf L K
private abbrev Past (K : Type u) (i : L) := (j : L) → j < i → Pool K j

private def FirstSplit (i : L) (x y : Leaf L K) : Prop :=
  (∀ k, k < i → x k = y k) ∧ x i ≠ y i

/-- The digit avoids the entry of each candidate at its own history token. -/
private def diagonal {i : L} (p : Pool K i) : Digit L K :=
  fun ⟨j, h⟩ => if e : j = i then !(p (e ▸ h) i ⟨j, h⟩) else false

private theorem ne_diagonal {i : L} (p : Pool K i) (h : History K i) :
    p h i ≠ diagonal p := by
  intro e
  have bad := congrFun e ⟨i, h⟩
  simp [diagonal] at bad

private def restrictHistory {j i : L} (hji : j < i) (h : History K i) : History K j :=
  fun k => h ⟨k.1, lt_trans k.2 hji⟩

private def Fits (f : Leaf L K → Leaf L K → K) {i : L} (past : Past K i)
    (h : History K i) (y : Leaf L K) : Prop :=
  ∀ j (hj : j < i), y j = diagonal (past j hj) ∧
    f (past j hj (restrictHistory hj h)) y = h ⟨j, hj⟩

private noncomputable def nextPool (f : Leaf L K → Leaf L K → K) (i : L)
    (past : Past K i) : Pool K i := by
  classical
  intro h
  exact if w : ∃ y, Fits f past h y then w.choose
    else fun j => if hj : j < i then diagonal (past j hj) else fun _ => false

private noncomputable def pool [WellFoundedLT L] (f : Leaf L K → Leaf L K → K)
    (i : L) : Pool K i :=
  wellFounded_lt.fix (C := fun j : L => Pool K j) (nextPool f) i

private theorem pool_fits [WellFoundedLT L] (f : Leaf L K → Leaf L K → K)
    {i : L} (h : History K i) (hw : ∃ y, Fits f (fun j _ => pool f j) h y) :
    Fits f (fun j _ => pool f j) h (pool f i h) := by
  have he : pool f i = nextPool f i (fun j _ => pool f j) :=
    wellFounded_lt.fix_eq (C := fun j : L => Pool K j) (nextPool f) i
  rw [he, nextPool, dif_pos hw]
  exact hw.choose_spec

private theorem realizeLeaves [WellFoundedLT L] (f : Leaf L K → Leaf L K → K) :
    ∃ (x : L → Leaf L K) (z : Leaf L K), (∀ i, FirstSplit i (x i) z) ∧
      ∀ ⦃i j⦄, i < j → FirstSplit i (x i) (x j) ∧ f (x i) (x j) = f (x i) z := by
  let z : Leaf L K := fun i => diagonal (pool f i)
  let colorStep (i : L) (old : (j : L) → j < i → K) : K :=
    f (pool f i (fun j => old j.1 j.2)) z
  let g : L → K := wellFounded_lt.fix (C := fun _ : L => K) colorStep
  let profile (i : L) : History K i := fun j => g j.1
  let x : L → Leaf L K := fun i => pool f i (profile i)
  have color (i : L) : g i = f (x i) z :=
    wellFounded_lt.fix_eq (C := fun _ : L => K) colorStep i
  -- Restricting `profile i` to `j < i` gives `profile j` definitionally. Thus `z`
  -- itself witnesses that the requested history can be matched, at every level.
  have hx (i : L) : Fits f (fun j _ => pool f j) (profile i) (x i) :=
    pool_fits f (profile i) ⟨z, fun j _ => ⟨rfl, (color j).symm⟩⟩
  have agree {k i : L} (hki : k < i) : x i k = z k := (hx i k hki).1
  have diff (i : L) : x i i ≠ z i := ne_diagonal (pool f i) (profile i)
  refine ⟨x, z, fun i => ⟨fun _ hk => agree hk, diff i⟩, ?_⟩
  intro i j hij
  refine ⟨⟨fun _ hk => (agree hk).trans (agree (lt_trans hk hij)).symm, ?_⟩,
    ((hx j i hij).2).trans (color i)⟩
  exact fun e => diff i (e.trans (agree hij))

/-- Combs exist uniformly over all well-ordered level types and all table types. -/
theorem hasCombs : HasCombs.{u} := by
  intro L K _ _
  refine ⟨{ X := Leaf L K, split := FirstSplit, sep := ?_, uniq := ?_, trans := ?_,
            realize := realizeLeaves }⟩
  · rintro i x y h rfl
    exact h.2 rfl
  · intro i j x y hi hj
    rcases lt_trichotomy i j with hij | heq | hji
    · exact (hi.2 (hj.1 i hij)).elim
    · exact heq
    · exact (hj.2 (hi.1 j hji)).elim
  · intro i j x y z hij hxy hyz
    exact ⟨fun k hk => (hxy.1 k hk).trans (hyz.1 k (lt_trans hk hij)),
      fun e => hxy.2 (e.trans (hyz.1 i hij).symm)⟩

end Erdos595Proof
