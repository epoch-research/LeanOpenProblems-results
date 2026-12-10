import Submission.DenseAPI

/-! # Routing through colored layers -/

namespace Erdos184.Dense

open SimpleGraph

variable {V : Type*}

/-- A third index is available even if the current vertex and the destination have
unrelated indices. In that color class the forbidden set cannot exhaust the choices. -/
private theorem fresh_color (A B : Finset V) (c : V → Palette) (b : Bool) (v y : V)
    (hAB : ∀ i : Fin 3, B.card < (colorIn A c (b, i)).card) :
    ∃ w ∈ A, w ∉ B ∧ (c w).1 = b ∧ (c w).2 ≠ (c v).2 ∧ (c w).2 ≠ (c y).2 := by
  obtain ⟨i, hiv, hiy⟩ := Fin.exists_ne_and_ne_of_two_lt (c v).2 (c y).2 (by decide)
  obtain ⟨w, hw, hwB⟩ := Finset.exists_mem_notMem_of_card_lt_card (hAB i)
  obtain ⟨hwA, hc⟩ := Finset.mem_filter.mp hw
  exact ⟨w, hwA, hwB, by simp [hc], by simpa [hc] using hiv, by simpa [hc] using hiy⟩

/-- From any ready vertex we can descend to rank zero and then take one last edge.
The tail walk, including its start but excepting its destination, avoids `S`. -/
private theorem descend {R F : SimpleGraph V} {S : Finset V} {y : V}
    (d : V → ℕ) (Ready : V → Prop) (outside : ∀ v, Ready v → v ∉ S)
    (finish : ∀ v, Ready v → d v = 0 → R.Adj v y ∧ ¬ F.Adj v y)
    (step : ∀ v, Ready v → 0 < d v → ∃ w, Ready w ∧ R.Adj v w ∧ ¬ F.Adj v w ∧ d w < d v)
    (v : V) (hv : Ready v) :
    ∃ p : R.Walk v y, p.length ≤ d v + 1 ∧ (∀ e ∈ p.edges, e ∉ F.edgeSet) ∧
      ∀ z ∈ p.support, z ≠ y → z ∉ S := by
  induction v using (measure d).wf.induction with
  | h v ih =>
    have hvS := outside v hv
    rcases Nat.eq_zero_or_pos (d v) with hz | hpos
    · obtain ⟨hvy, hf⟩ := finish v hv hz
      refine ⟨hvy.toWalk, ?_, ?_, ?_⟩
      · simp [hvy.length_toWalk, hz]
      · simpa [hvy.edges_toWalk] using hf
      · simp [hvy.support_toWalk, hvS]
    · obtain ⟨w, hw, hvw, hf, hlt⟩ := step v hv hpos
      obtain ⟨p, hlen, he, hs⟩ := ih w hlt hw
      refine ⟨p.cons hvw, ?_, ?_, ?_⟩
      · rw [Walk.length_cons]
        omega
      · simpa only [Walk.edges_cons, List.forall_mem_cons, mem_edgeSet] using And.intro hf he
      · simpa only [Walk.support_cons, List.forall_mem_cons] using And.intro (fun _ => hvS) hs

open scoped Classical in
/-- Abundant neighbors of each index, both at the start and in earlier layers,
make each half-palette a robust router. -/
theorem robustRouter_of_colored_layers [Fintype V] (G : SimpleGraph V) (C : Finset V)
    (c : V → Palette) (b : Bool) (ℓ Z Δ h : ℕ) (rank : V → V → ℕ)
    (lay : ∀ r ∈ C, Layered G C r ℓ 0 (rank r))
    (neigh : ∀ v ∈ C, ∀ i : Fin 3, h ≤ (colorIn (nb G C v) c (b, i)).card)
    (prev : ∀ r ∈ C, ∀ v ∈ C, 0 < rank r v → ∀ i : Fin 3,
      h ≤ (colorIn (earlier G C (rank r) v) c (b, i)).card)
    (bound : Z + 2 * Δ + 2 < h) :
    RobustRouter (router G C c b) (C.filter (fun v => (c v).1 = b)) (ℓ + 2) Z Δ := by
  classical
  intro F hF S hS x hx y hy
  by_cases hxy : x = y
  · subst y
    exact ⟨.nil, Walk.IsPath.nil, by simp, by simp, by simp⟩
  obtain ⟨hxC, hxb⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyC, hyb⟩ := Finset.mem_filter.mp hy
  let R := router G C c b
  -- All interiors avoid D. One more forbidden neighborhood suffices to make the
  -- edge out of the current vertex fresh as well.
  let D := insert x (insert y (S ∪ F.neighborFinset y))
  have deg (u : V) : (F.neighborFinset u).card ≤ Δ := by
    simpa only [neighborFinset_def, ← Set.ncard_eq_toFinset_card'] using hF u
  have hcard (v : V) : (D ∪ F.neighborFinset v).card < h := by
    have h₁ := Finset.card_union_le S (F.neighborFinset y)
    have h₂ := Finset.card_insert_le y (S ∪ F.neighborFinset y)
    have h₃ : D.card ≤ (insert y (S ∪ F.neighborFinset y)).card + 1 := Finset.card_insert_le ..
    have h₄ := Finset.card_union_le D (F.neighborFinset v)
    have := deg y
    have := deg v
    omega
  let Ready (v : V) := v ∈ C ∧ (c v).1 = b ∧ (c v).2 ≠ (c y).2 ∧ v ∉ D
  have chooseNext (v : V) (hvC : v ∈ C) (hvb : (c v).1 = b) (A : Finset V)
      (hA : A ⊆ nb G C v) (large : ∀ i : Fin 3, h ≤ (colorIn A c (b, i)).card) :
      ∃ w ∈ A, Ready w ∧ R.Adj v w ∧ ¬ F.Adj v w := by
    obtain ⟨w, hwA, hwD, hwb, hwv, hwy⟩ := fresh_color A (D ∪ F.neighborFinset v) c b v y
      (fun i => (hcard v).trans_le (large i))
    obtain ⟨hwC, hvw⟩ := Finset.mem_filter.mp (hA hwA)
    simp only [Finset.mem_union, mem_neighborFinset, not_or] at hwD
    exact ⟨w, hwA, ⟨hwC, hwb, hwy, hwD.1⟩, ⟨hvw, hvC, hwC, hvb, hwb, hwv.symm⟩, hwD.2⟩
  have outside (v : V) (hv : Ready v) : v ∉ S := fun h => hv.2.2.2 (by simp [D, h])
  have finish (v : V) (hv : Ready v) (hz : rank y v = 0) : R.Adj v y ∧ ¬ F.Adj v y := by
    obtain ⟨hvC, hvb, hvi, hvD⟩ := hv
    have hvy : v ≠ y := fun e => hvD (by simp [D, e])
    have hadj := ((lay y hyC).near v hvC hz).resolve_left hvy
    exact ⟨⟨hadj, hvC, hyC, hvb, hyb, hvi⟩, fun f => hvD (by simp [D, f.symm])⟩
  have down (v : V) (hv : Ready v) (hp : 0 < rank y v) :
      ∃ w, Ready w ∧ R.Adj v w ∧ ¬ F.Adj v w ∧ rank y w < rank y v := by
    obtain ⟨w, hwA, hw, hvw, hf⟩ := chooseNext v hv.1 hv.2.1 (earlier G C (rank y) v)
      (Finset.filter_subset ..) (prev y hyC v hv.1 hp)
    exact ⟨w, hw, hvw, hf, (Finset.mem_filter.mp hwA).2⟩
  -- The unrestricted first step puts us in a ready state even when x has y's index.
  obtain ⟨w, -, hw, hxw, hf⟩ := chooseNext x hxC hxb (nb G C x) (by rfl) (neigh x hxC)
  obtain ⟨p, hlen, he, hs⟩ := descend (rank y) Ready outside finish down w hw
  let q := p.cons hxw
  refine ⟨q.bypass, q.bypass_isPath, q.length_bypass_le_length.trans ?_, ?_, ?_⟩
  · change p.length + 1 ≤ ℓ + 2
    have := (lay y hyC).bounded w hw.1
    omega
  · have hq : ∀ e ∈ q.edges, e ∉ F.edgeSet := by
      simpa only [q, Walk.edges_cons, List.forall_mem_cons, mem_edgeSet] using And.intro hf he
    exact fun e h => hq e (q.edges_bypass_subset_edges h)
  · intro z hz hzx hzy
    have hzq := q.support_bypass_subset_support hz
    exact hs z ((List.mem_cons.mp hzq).resolve_left hzx) hzy

end Erdos184.Dense
