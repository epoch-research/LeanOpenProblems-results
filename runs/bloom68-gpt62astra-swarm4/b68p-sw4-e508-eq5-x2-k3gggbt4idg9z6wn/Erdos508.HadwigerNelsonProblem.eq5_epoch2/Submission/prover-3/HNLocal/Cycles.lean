import Submission.HNLocal.TraceLists

namespace HNLocal
open Set MeasureTheory

/-- In a list of size at most two, some value occurs at least twice in any triple. -/
private theorem exists_majority {s : Finset Ink} {x y z : Ink} (hs : s.card ≤ 2)
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    ∃ q, (q = x ∧ q = y) ∨ (q = y ∧ q = z) ∨ (q = z ∧ q = x) := by
  by_cases hxy : x = y
  · exact ⟨x, Or.inl ⟨rfl, hxy⟩⟩
  by_cases hyz : y = z
  · exact ⟨y, Or.inr (.inl ⟨rfl, hyz⟩)⟩
  by_cases hzx : z = x
  · exact ⟨z, Or.inr (.inr ⟨rfl, hzx⟩)⟩
  exact (hs.not_gt (Finset.two_lt_card_iff.mpr
    ⟨x, y, z, hx, hy, hz, hxy, Ne.symm hzx, hyz⟩)).elim

/-- The slotwise majority of the three edge-omitting words is a proper word
on the two colors outside the triangle, contradicting `NoAlt`. -/
theorem no_triangle {C : Ink → Set ℂ} (hC : Core C) (hno : ∀ p, NoAlt (lists C p))
    (p : ℂ) (a b c : Ink) :
    ¬ ((graph C p).Adj a b ∧ (graph C p).Adj b c ∧ (graph C p).Adj c a) := by
  classical
  rintro ⟨hab, hbc, hca⟩
  let T : Finset Ink := {a, b, c}
  have hT : T.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, hca.ne.symm, hbc.ne, rfl⟩
  have hcomp : Tᶜ.card = 2 := by simp [Finset.card_compl, hT, Ink]
  obtain ⟨u, v, huv, huvT⟩ := Finset.card_eq_two.mp hcomp
  apply hno p u v huv
  have hsize := trace_lists hC hno p
  have hslot (j : Slot) :=
    (measurePreserving_add_right volume ((j.val : ℝ) * step)).quasiMeasurePreserving.ae hsize
  filter_upwards [ae_all_iff.2 hslot, trace_omit_edge hC hab, trace_omit_edge hC hbc,
    trace_omit_edge hC hca] with t hs ⟨x, hx, ox⟩ ⟨y, hy, oy⟩ ⟨z, hz, oz⟩
  choose w hw using fun j : Slot => exists_majority (hs j).2 (hx.1 j) (hy.1 j) (hz.1 j)
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro j
    rcases hw j with h | h | h
    · exact h.1.symm ▸ hx.1 j
    · exact h.1.symm ▸ hy.1 j
    · exact h.1.symm ▸ hz.1 j
  · intro j
    -- The two majorities share at least one of the three proper words.
    have h₀ := hw j
    have h₁ := hw (j + 1)
    have nx := hx.2 j
    have ny := hy.2 j
    have nz := hz.2 j
    grind only
  · intro j
    have hm : w j ∈ Tᶜ := by
      apply Finset.mem_compl.mpr
      have hmj := hw j
      have hxj := ox j
      have hyj := oy j
      have hzj := oz j
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hxj hyj hzj ⊢
      grind only
    simpa only [huvT, Finset.mem_insert, Finset.mem_singleton] using hm

/-- An isolated vertex leaves room for at most four distinct vertices on a cycle. -/
theorem acyclic_of_cases (G : SimpleGraph (Fin 5)) (hiso : ∃ i, ∀ j, ¬ G.Adj i j)
    (h3 : ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (h4 : ∀ a b c d, a ≠ c → b ≠ d → ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)) :
    G.IsAcyclic := by
  rintro u w hw
  obtain ⟨i, hi⟩ := hiso
  let v (j : Fin w.length) := w.getVert j.val
  have hinj : Function.Injective v := by
    intro j k hjk
    exact Fin.ext (hw.getVert_injOn' (Nat.le_pred_of_lt j.isLt) (Nat.le_pred_of_lt k.isLt) hjk)
  have hmiss : i ∉ Set.range v := by
    rintro ⟨j, rfl⟩
    exact hi _ (w.adj_getVert_succ j.isLt)
  have hmax : w.length < 5 := by
    simpa using Fintype.card_lt_of_injective_of_notMem v hinj hmiss
  have hmin := hw.three_le_length
  have e01 := w.adj_getVert_succ (i := 0) (by omega)
  have e12 := w.adj_getVert_succ (i := 1) (by omega)
  have close (k : ℕ) (hk : k + 1 = w.length) : G.Adj (w.getVert k) (w.getVert 0) := by
    simpa only [hk, w.getVert_zero, w.getVert_length] using w.adj_getVert_succ (i := k) (by omega)
  rcases (show w.length = 3 ∨ w.length = 4 by omega) with h | h
  · exact h3 _ _ _ ⟨e01, e12, close 2 (by omega)⟩
  · exact h4 _ _ _ _ (hw.getVert_sub_one_ne_getVert_add_one (i := 1) (by omega))
      (hw.getVert_sub_one_ne_getVert_add_one (i := 2) (by omega))
      ⟨e01, e12, w.adj_getVert_succ (i := 2) (by omega), close 3 (by omega)⟩

end HNLocal

alias acyclic_of_cases := HNLocal.acyclic_of_cases
