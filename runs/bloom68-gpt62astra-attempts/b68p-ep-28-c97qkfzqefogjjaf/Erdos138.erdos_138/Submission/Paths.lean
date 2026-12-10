import Submission.Geometry
import Submission.TestCount
import Submission.CarryCount
import Submission.Criteria

/-! # From tables on fitting progressions to a coloring of the box -/

namespace E138

/-- A coloring in which every positive-step `k`-term progression in `[0, N)` sees both colors. -/
def BoxColor (k N : ℕ) : Prop :=
  ∃ χ : ℕ → Bool, ∀ a d : ℕ, 0 < d → (∀ i : Fin k, a + i.val * d < N) →
    ∀ c : Bool, ∃ i : Fin k, χ (a + i.val * d) = c

private abbrev BoxPath (k N : ℕ) :=
  {p : Fin N × Fin N // 0 < p.2.val ∧ ∀ i : Fin k, p.1.val + i.val * p.2.val < N}

/-- Supply the actual finite family of paths and its entropy bounds to a table builder,
then pull its coloring back along the label and energy maps. -/
theorem paths_to_box {k r T b l u S R V : ℕ} (hk : 2 ≤ k) (hr : 0 < r) (hT : 2 ≤ T)
    (hb : 4 * k ^ 2 + 2 ≤ b) (hs : k ≤ l * S) (hrc : k ≤ u * R) (P : ℕ → ℕ)
    (hp : ∀ v, (P v).Prime ∧ k < P v ∧ P v ≤ V)
    (build : ∀ {σ : Type} [Fintype σ] (Y E : σ → Fin k → ℕ) (law : ∀ s, Law r T (Y s) (E s)),
      (∀ s i, Y s i < b ^ r) → (Finset.univ.image Y).card ≤ labelBound k r b →
      (Finset.univ.image (fun s => med l u P (law s).C (Y s) (E s))).card ≤
        labelBound k r b * ((V + 2) ^ 6) ^ S →
      (Finset.univ.image (fun s => big u (Y s) (E s))).card ≤
        labelBound k r b * ((2 * coefBound k r T + 10) ^ 6) ^ R →
      Fintype.card σ ≤ (T ^ r) ^ 2 →
      ∃ f : ℕ → Bool, ∃ g j : ℕ × ℕ → Bool, ∀ s, ∀ c : Bool, ∃ i : Fin k,
        fullColor P f g j (Y s i, E s i) = c) : BoxColor k (T ^ r) := by
  classical
  let start (s : BoxPath k (T ^ r)) := s.val.1.val
  let step (s : BoxPath k (T ^ r)) := s.val.2.val
  let Y (s : BoxPath k (T ^ r)) (i : Fin k) := label r T b (start s + i.val * step s)
  let E (s : BoxPath k (T ^ r)) (i : Fin k) := energy r T (start s + i.val * step s)
  let law (s : BoxPath k (T ^ r)) : Law r T (Y s) (E s) :=
    Classical.choice (geometry (by omega : 0 < k) hr hT hb s.property.1 s.property.2)
  have hbpos : 0 < b := by omega
  have hY : (Finset.univ.image Y).card ≤ labelBound k r b :=
    card_label_words start step k r T b (by omega) hbpos
  have hA : Fintype.card (BoxPath k (T ^ r)) ≤ (T ^ r) ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
      Fintype.card_le_of_injective (fun s : BoxPath k (T ^ r) => s.val) Subtype.val_injective
  obtain ⟨f, g, j, hcolors⟩ := build Y E law (fun _ _ => Nat.mod_lt _ (pow_pos hbpos r)) hY
    ((card_med_words Y E law P (fun s i => hp (Y s i)) hs).trans (Nat.mul_le_mul_right _ hY))
    ((card_big_words Y E law hrc).trans (Nat.mul_le_mul_right _ hY)) hA
  refine ⟨fun n => fullColor P f g j (label r T b n, energy r T n), ?_⟩
  intro a d hd hfit c
  have ha : a < T ^ r := by simpa using hfit ⟨0, by omega⟩
  have had : a + d < T ^ r := by simpa using hfit ⟨1, by omega⟩
  let s : BoxPath k (T ^ r) := ⟨(⟨a, ha⟩, ⟨d, by omega⟩), hd, hfit⟩
  exact hcolors s c

end E138
