import Submission.Base

namespace T571
namespace Star

open Finset

/-- The center is `none`; the leaf `some i` belongs to the spoke indexed by `i`. -/
def diagram (t : ℕ) : Diagram where
  V := Option (Fin t)
  E := Fin t
  src := fun _ ↦ none
  dst := some
  col := Option.isSome
  proper := fun _ ↦ Bool.false_ne_true

theorem simple (t : ℕ) : (diagram t).Simple := by
  intro i j hij
  exact Option.some.inj (Sym2.congr_right.mp hij)

theorem packets : Packets diagram 1 1 := by
  refine ⟨1, fun t ↦ ?_⟩
  dsimp only [diagram]
  let : DecidableEq (Option (Fin t)) := Classical.decEq _
  refine ⟨{none}, fun i ↦ {some i}, fun i ↦ {i}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro i
    exact disjoint_singleton.mpr nofun
  · intro i j hij
    exact disjoint_singleton.mpr (fun h ↦ hij (Option.some.inj h))
  · intro i j hij
    exact disjoint_singleton.mpr hij
  · intro i e he
    obtain rfl := mem_singleton.mp he
    exact ⟨mem_union_left _ (mem_singleton_self _), mem_union_right _ (mem_singleton_self _)⟩

/-- Distinct neighbors give the leaves. The center's color determines the global flip. -/
theorem fits_of_degree {X : Type} {G : SimpleGraph X} {c : X → Bool} (hc : Proper G c)
    {t : ℕ} (x : X) [Fintype (G.neighborSet x)] (hx : t ≤ G.degree x) : (diagram t).Fits G c := by
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := G.neighborSet x)
    (by simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hx)
  let leaf : Fin t ↪ X := p.trans (Function.Embedding.subtype _)
  have adj (i : Fin t) : G.Adj x (leaf i) := (p i).property
  have fresh : x ∉ Set.range leaf := by
    rintro ⟨i, hi⟩
    exact (adj i).ne hi.symm
  refine ⟨leaf.optionElim x fresh, adj, c x, ?_⟩
  rintro (_ | i)
  · change c x = (false ^^ c x)
    simp
  · change c (leaf i) = (true ^^ c x)
    simpa only [Bool.true_xor] using Bool.eq_not_of_ne (hc (adj i)).symm

theorem upper (t : ℕ) : Upper (diagram t) 0 := by
  classical
  refine ⟨((t + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro X _ G c hc hfree
  have hdeg (x : X) : G.degree x < t :=
    lt_of_not_ge fun hx ↦ hfree (fits_of_degree hc x hx)
  have hbound : ec G ≤ (t + 1) * Fintype.card X := calc
    ec G ≤ 2 * ec G := by omega
    _ = ∑ x, G.degree x := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _ : X, (t + 1) := sum_le_sum fun x _ ↦ (hdeg x).le.trans (Nat.le_succ t)
    _ = (t + 1) * Fintype.card X := by simp [Nat.mul_comm]
  simp only [add_zero, Real.rpow_one]
  exact_mod_cast hbound

end Star

/-- The star family is the base case with one private leaf and one spoke per packet. -/
theorem star_family : ∃ D : ℕ → Diagram, (∀ t, (D t).Simple) ∧ Packets D 1 1 ∧
    ∀ t, Upper (D t) 0 :=
  ⟨Star.diagram, Star.simple, Star.packets, Star.upper⟩

end T571
