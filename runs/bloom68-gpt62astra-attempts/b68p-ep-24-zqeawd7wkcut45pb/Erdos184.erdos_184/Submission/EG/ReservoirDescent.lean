import Submission.EG.ReservoirLayers
import Submission.EG.RouteState

/-! # Descent inside a backward-hitting reservoir

The supply graph itself need not expand on `U`. The inputs to `descend` are
its backward hit counts, an arbitrary set of spent edges (bounded degrees
only on `U`), and arbitrary vertex bans missing the two endpoints. The
output has no repeated vertices, even before any simplification.
-/
namespace EG.Reservoir
open Route
noncomputable section

/-- The hits required for descent; neither endpoints nor intermediate words
are chosen at the time the reservoir is constructed. -/
def BackHits (E : Edges) (S U : VSet) (a b : ℝ) (L : ℕ) : Prop :=
  ∀ r ∈ S, ∀ o ∈ S, ∀ j < L, ∀ v ∈ fresh E S (layer E S r o a j) a,
    b ≤ (((nbr E v (layer E S r o a j)) ∩ U).card : ℝ)

private theorem prepend {E S u v y l} (hp : Path E S v y l) (hu : u ∈ S)
    (hn : u ∉ l.toFinset) (he : s(u,v) ∈ E) : Path E S u y (u :: l) := by
  cases l with
  | nil => exact (hp.nonempty rfl).elim
  | cons z zs =>
    have hz : z = v := Option.some.inj hp.first
    subst z
    exact ⟨by simp, rfl, List.getLast?_cons_cons.trans hp.last,
      List.nodup_cons.mpr ⟨fun h => hn (List.mem_toFinset.mpr h), hp.simple⟩,
      by simpa only [List.toFinset_cons, Finset.insert_subset_iff] using And.intro hu hp.vertices,
      by simpa only [line, List.toFinset_cons, Finset.insert_subset_iff] using And.intro he hp.edges⟩

/-- A short fresh simple path. At every descent step exclude the spent
neighbors of *both* the current vertex and the root. Consequently the last
edge into the root is usable. Omitting `x` from the initial neighbors of `y`
prevents an already spent `xy` from being mistaken for an available shortcut. -/
theorem descend {E F : Edges} {S U B : VSet} {x y L : ℕ} {a b d : ℝ}
    (hU : U ⊆ S) (hcov : layer E S y x a L = S) (hits : BackHits E S U a b L)
    (hF : ∀ v ∈ U, ((nbr F v U).card : ℝ) ≤ d) (hroom : (B.card : ℝ) + 2*d < b)
    (hx : x ∈ U \ B) (hy : y ∈ U \ B) :
    ∃ l, Path (E \ F) (U \ B) x y l ∧ (line l).length ≤ L+1 := by
  let X := layer E S y x a
  have hxU := (Finset.mem_sdiff.mp hx).1
  have hyU := (Finset.mem_sdiff.mp hy).1
  have descendAt (j : ℕ) (hj : j ≤ L) : ∀ v ∈ X j, v ∈ U \ B →
      (v = x ∨ s(y,v) ∉ F) → ∃ l, Path (E \ F) ((U \ B) ∩ X j) v y l ∧ (line l).length ≤ j+1 := by
    induction j with
    | zero =>
      intro v hv hvU hvF
      have hyX : y ∈ X 0 := Finset.mem_insert_self ..
      have hy' := Finset.mem_inter.mpr ⟨hy, hyX⟩
      by_cases heq : v = y
      · subst v
        exact ⟨[y], ⟨by simp, rfl, rfl, by simp, by simpa using hy', by simp [line]⟩, by simp [line]⟩
      have hvN := Finset.mem_erase.mp ((Finset.mem_insert.mp hv).resolve_left heq)
      have he : s(v,y) ∈ E \ F := by
        rw [Sym2.eq_swap (a := v) (b := y)]
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hvN.2).2, hvF.resolve_left hvN.1⟩
      exact ⟨[v,y], ⟨by simp, rfl, rfl, by simpa using heq,
        by simpa only [List.toFinset_cons, List.toFinset_nil, Finset.insert_subset_iff, Finset.empty_subset, and_true] using And.intro (Finset.mem_inter.mpr ⟨hvU, hv⟩) hy', by simpa [line] using he⟩, by simp [line]⟩
    | succ j ih =>
      intro v hv hvU hvF
      have hm : X j ⊆ X (j+1) := layer_step j
      have hm' : (U \ B) ∩ X j ⊆ (U \ B) ∩ X (j+1) := Finset.inter_subset_inter (Finset.Subset.refl _) hm
      by_cases hvX : v ∈ X j
      · obtain ⟨l,hp,hl⟩ := ih (by omega) v hvX hvU hvF
        exact ⟨l, hp.mono (Finset.Subset.refl _) hm', by omega⟩
      have hnew := (Finset.mem_union.mp hv).resolve_left hvX
      let A := nbr E v (X j) ∩ U
      let bad := (B ∪ nbr F y U) ∪ nbr F v U
      have hA : b ≤ (A.card : ℝ) := hits y (hU hyU) x (hU hxU) j (by omega) v hnew
      have hbad : bad.card ≤ B.card + (nbr F y U).card + (nbr F v U).card :=
        (Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
      have hlt : bad.card < A.card := by
        have hbad' : (bad.card : ℝ) ≤ B.card + ((nbr F y U).card : ℝ) + (nbr F v U).card := by exact_mod_cast hbad
        exact_mod_cast (show (bad.card : ℝ) < A.card by linarith only [hbad', hF y hyU, hF v (Finset.mem_sdiff.mp hvU).1, hroom, hA])
      obtain ⟨w, hw, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨hwN, hwU⟩ := Finset.mem_inter.mp hw
      obtain ⟨hwX, hvw⟩ := Finset.mem_filter.mp hwN
      have hwB : w ∉ B := fun h => hgood (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hwY : s(y,w) ∉ F := fun h => hgood (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU,h⟩)))
      have hwV : s(v,w) ∉ F := fun h => hgood (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU,h⟩))
      obtain ⟨l,hp,hl⟩ := ih (by omega) w hwX (Finset.mem_sdiff.mpr ⟨hwU,hwB⟩) (Or.inr hwY)
      have hnot : v ∉ l.toFinset := fun h => hvX (Finset.mem_inter.mp (hp.vertices h)).2
      have hp' := prepend (hp.mono (Finset.Subset.refl _) hm') (Finset.mem_inter.mpr ⟨hvU,hv⟩) hnot (Finset.mem_sdiff.mpr ⟨hvw,hwV⟩)
      exact ⟨_, hp', by have h1 := hp.length_eq; have h2 := hp'.length_eq; simp only [List.length_cons] at h2; omega⟩
  have hxX : x ∈ X L := by simpa only [X, hcov] using hU hxU
  obtain ⟨l,hp,hl⟩ := descendAt L le_rfl x hxX hx (Or.inl rfl)
  exact ⟨l, hp.mono (Finset.Subset.refl _) Finset.inter_subset_left, hl⟩

end
end EG.Reservoir
