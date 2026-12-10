import Submission.ConstructionDefs

/-!
Coordinate congruences and the two-jump successor, starting at level zero.
The successor is constructed directly on Boolean cubes; no residue uniqueness
or results from the parameter-bounds development are needed here.
-/

namespace Erdos1Construction

/-- Each coordinate satisfies the congruence relating the two linear forms. -/
theorem tag_congruence (k : ℕ) (i : Index k) :
    auxT k ∣ auxN k * tag k i - 2 * auxP k * coeff k i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases i with a | (i | i)
      · refine ⟨-2 * auxP (k+1), ?_⟩
        simp only [tag, coeff]
        ring
      · simp only [tag, coeff, auxT_succ, auxN_succ, auxP_succ]
        rw [leftCongruence]
        obtain ⟨q, hq⟩ := ih i
        refine ⟨2 * auxN k * q, ?_⟩
        rw [hq]
        ring
      · simp only [tag, coeff, auxT_succ, auxN_succ, auxP_succ]
        rw [rightCongruence]
        refine ⟨4 * auxP k * coeff k i, ?_⟩
        ring

/-- Summing the coordinate congruences gives the congruence for every cube. -/
theorem sums_congruence (k : ℕ) (u : Cube k) :
    auxT k ∣ auxN k * Y k u - 2 * auxP k * X k u := by
  unfold Y X cubeSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  cases hu : u i with
  | false => simp
  | true => simpa [hu] using tag_congruence k i

private theorem successor_auxN_pos (k : ℕ) : 0 < auxN k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [auxN_succ]
      exact mul_pos (by norm_num) (pow_pos ih 2)

/-- Every cube admits a jump by `auxT`, possibly with one wrap by `auxN`.
On a forward jump the cardinality increases by one and the tag sum is unchanged. -/
theorem successor_exists (k : ℕ) (u : Cube k) :
    ∃ v : Cube k,
      (X k v = X k u + auxT k ∨ X k v = X k u + auxT k - auxN k) ∧
      (X k v = X k u + auxT k → H k v = H k u + 1 ∧ Y k v = Y k u) := by
  induction k with
  | zero =>
      cases hu : u () with
      | false =>
          refine ⟨fun _ => true, ?_⟩
          simp [hu]
      | true =>
          refine ⟨fun _ => false, ?_⟩
          simp [hu]
  | succ k ih =>
      obtain ⟨b, l, r, rfl⟩ :
          ∃ (b : Bool) (l r : Cube k), u = join b l r :=
        ⟨root u, left u, right u, (join_parts u).symm⟩
      cases b with
      | false =>
          -- Adding the root is always a forward jump.
          refine ⟨join true l r, Or.inl ?_, ?_⟩
          · simp only [X_join, Bool.false_eq_true, ↓reduceIte]
            ring
          · intro _
            constructor
            · simp only [H_join, Bool.false_eq_true, ↓reduceIte]
              ring
            · simp only [Y_join]
      | true =>
          obtain ⟨r', hrjump, hrlabel⟩ := ih r
          rcases hrjump with hrf | hrb
          · obtain ⟨l', hljump, hllabel⟩ := ih l
            rcases hljump with hlf | hlb
            · -- Both children advance: remove the root and retain both labels.
              refine ⟨join false l' r', Or.inl ?_, ?_⟩
              · simp only [X_join, Bool.false_eq_true, ↓reduceIte,
                  hlf, hrf, auxT_succ]
                ring
              · intro _
                obtain ⟨hHl, hYl⟩ := hllabel hlf
                obtain ⟨hHr, _⟩ := hrlabel hrf
                constructor
                · simp only [H_join, Bool.false_eq_true, ↓reduceIte, hHl, hHr]
                  ring
                · simp only [Y_join, hYl, hlf, hrf]
                  ring
            · -- The right child advances but the left child wraps.
              have hb : X (k+1) (join false l' r') =
                  X (k+1) (join true l r) + auxT (k+1) - auxN (k+1) := by
                simp only [X_join, Bool.false_eq_true, ↓reduceIte,
                  hlb, hrf, auxT_succ, auxN_succ]
                ring
              refine ⟨join false l' r', Or.inr hb, ?_⟩
              intro hf
              exfalso
              have hN := successor_auxN_pos (k+1)
              linarith
          · -- A right-child wrap leaves the left child unchanged.
            have hb : X (k+1) (join false l r') =
                X (k+1) (join true l r) + auxT (k+1) - auxN (k+1) := by
              simp only [X_join, Bool.false_eq_true, ↓reduceIte,
                hrb, auxT_succ, auxN_succ]
              ring
            refine ⟨join false l r', Or.inr hb, ?_⟩
            intro hf
            exfalso
            have hN := successor_auxN_pos (k+1)
            linarith

end Erdos1Construction
