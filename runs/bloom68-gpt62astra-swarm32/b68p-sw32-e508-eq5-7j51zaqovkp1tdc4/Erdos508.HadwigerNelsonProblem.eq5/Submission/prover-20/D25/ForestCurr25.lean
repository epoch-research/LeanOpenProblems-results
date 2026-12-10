import FormalConjecturesUtil

/-!
# Integer currents on forests and walks

The sign convention is positive in the direction of traversal: an edge from `x`
to `y` contributes `+1` to the divergence at `x` and `-1` at `y`.
`sum_divergence_eq_cut` gives both vanishing on forest edges (cut at a bridge)
and the endpoint formula for the `0 → 1` simplex side (cut at color `0`).
-/

namespace FC25

open SimpleGraph
open scoped BigOperators

/-- Integer flow on ordered pairs of vertices. -/
abbrev Current (V : Type*) := V → V → ℤ

variable {V : Type*} {G : SimpleGraph V} {F : Current V}

/-- Reversing an ordered pair negates the current. -/
def Antisymmetric (F : Current V) : Prop := ∀ i j, F i j = -F j i

/-- A current supported on `G` vanishes on every nonedge. -/
def Supported (G : SimpleGraph V) (F : Current V) : Prop :=
  ∀ i j, ¬G.Adj i j → F i j = 0

/-- Total net flow out of `i`. -/
def divergence [Fintype V] (F : Current V) (i : V) : ℤ := ∑ j, F i j

private theorem internal_sum_eq_zero (ha : Antisymmetric F) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S, F i j = 0 := by
  have h : (∑ i ∈ S, ∑ j ∈ S, F i j) = -(∑ i ∈ S, ∑ j ∈ S, F i j) := calc
    (∑ i ∈ S, ∑ j ∈ S, F i j) = ∑ j ∈ S, ∑ i ∈ S, F i j := Finset.sum_comm
    _ = ∑ j ∈ S, ∑ i ∈ S, -F j i :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ha i j
    _ = _ := by simp only [Finset.sum_neg_distrib]
  omega

/-- The sum of divergences in `S` is the signed flow from `S` to its complement. -/
theorem sum_divergence_eq_cut [Fintype V] [DecidableEq V] (ha : Antisymmetric F) (S : Finset V) :
    ∑ i ∈ S, divergence F i = ∑ i ∈ S, ∑ j ∈ Sᶜ, F i j := calc
  _ = ∑ i ∈ S, ((∑ j ∈ S, F i j) + ∑ j ∈ Sᶜ, F i j) :=
    Finset.sum_congr rfl fun i _ ↦ (S.sum_add_sum_compl (F i)).symm
  _ = _ := by rw [Finset.sum_add_distrib, internal_sum_eq_zero ha, zero_add]

/-- No divergence-free current can flow across a bridge. -/
theorem current_eq_zero_on_bridge [Fintype V] {u v : V} (hb : G.IsBridge s(u, v))
    (ha : Antisymmetric F) (hs : Supported G F) (hd : ∀ i, divergence F i = 0) : F u v = 0 := by
  classical
  let H := G.deleteEdges {s(u, v)}
  let S := Finset.univ.filter (H.Reachable u)
  have memS (i : V) : i ∈ S ↔ H.Reachable u i := by simp [S]
  have hu : u ∈ S := (memS u).2 (.refl u)
  have hv : v ∉ S := fun h ↦ isBridge_iff.mp hb ((memS v).1 h)
  -- An undeleted edge out of `S` would extend reachability, so every crossing
  -- edge is the deleted one. Only one of its two orientations points out of `S`.
  have crossing {i j : V} (hi : i ∈ S) (hj : j ∉ S) (hij : G.Adj i j) : i = u ∧ j = v := by
    have he : s(i, j) = s(u, v) := by
      by_contra hne
      have hadj : H.Adj i j := deleteEdges_adj.mpr ⟨hij, by simpa using hne⟩
      exact hj ((memS j).2 (((memS i).1 hi).trans hadj.reachable))
    rcases Sym2.eq_iff.mp he with h | ⟨rfl, rfl⟩
    · exact h
    · exact (hv hi).elim
  have hcut : (∑ i ∈ S, ∑ j ∈ Sᶜ, F i j) = F u v := calc
    _ = ∑ j ∈ Sᶜ, F u j := by
      refine Finset.sum_eq_single_of_mem u hu fun i hi hne ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      exact hs i j (fun hij ↦ hne (crossing hi (Finset.mem_compl.mp hj) hij).1)
    _ = F u v := by
      refine Finset.sum_eq_single_of_mem v (Finset.mem_compl.mpr hv) fun j hj hne ↦ ?_
      exact hs u j (fun hij ↦ hne (crossing hu (Finset.mem_compl.mp hj) hij).2)
  rw [← hcut, ← sum_divergence_eq_cut ha]
  exact Finset.sum_eq_zero fun i _ ↦ hd i

/-- A finite forest has no nonzero antisymmetric, divergence-free current supported on it. -/
theorem current_eq_zero_of_isAcyclic [Fintype V] (hg : G.IsAcyclic)
    (ha : Antisymmetric F) (hs : Supported G F) (hd : ∀ i, divergence F i = 0) : F = 0 := by
  funext u v
  by_cases huv : G.Adj u v
  · exact current_eq_zero_on_bridge (isAcyclic_iff_forall_adj_isBridge.mp hg huv) ha hs hd
  · exact hs u v huv

section Walk

variable [DecidableEq V] {x y : V}

/-- One positive unit from `a` to `b`, with a negative unit on the reverse pair. -/
def edgeCurrent (a b : V) : Current V := fun i j ↦
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

private theorem edgeCurrent_antisymmetric (a b : V) : Antisymmetric (edgeCurrent a b) := by
  intro i j
  simp only [edgeCurrent, neg_sub, and_comm]

private theorem divergence_edgeCurrent [Fintype V] (a b i : V) :
    divergence (edgeCurrent a b) i = (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
  simp only [divergence, edgeCurrent, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_irrel,
    Finset.sum_ite_eq', Finset.sum_const_zero, Finset.mem_univ, if_true]

/-- Signed traversal counts, adding the oriented current of each step. -/
def walkCurrent {x y : V} : G.Walk x y → Current V
  | .nil => 0
  | .cons' a b _ _ p => edgeCurrent a b + walkCurrent p

theorem walkCurrent_antisymmetric (p : G.Walk x y) : Antisymmetric (walkCurrent p) := by
  induction p with
  | nil => intro i j; simp [walkCurrent]
  | @cons a b c _ p ih =>
    intro i j
    change edgeCurrent a b i j + walkCurrent p i j = -(edgeCurrent a b j i + walkCurrent p j i)
    rw [edgeCurrent_antisymmetric a b i j, ih i j, neg_add]

/-- In fact the current vanishes off the edges actually traversed, not just off `G`. -/
theorem walkCurrent_eq_zero_of_notMem_edges (p : G.Walk x y) {i j : V} (h : s(i, j) ∉ p.edges) :
    walkCurrent p i j = 0 := by
  induction p with
  | nil => rfl
  | cons hab p ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at h
    obtain ⟨h₁, h₂⟩ := not_or.mp (mt Sym2.eq_iff.mpr h.1)
    simp [walkCurrent, edgeCurrent, h₁, h₂, ih h.2]

theorem walkCurrent_supported (p : G.Walk x y) : Supported G (walkCurrent p) :=
  fun _ _ hij ↦ walkCurrent_eq_zero_of_notMem_edges p fun he ↦ hij (p.adj_of_mem_edges he)

/-- All intermediate contributions cancel, even for walks with repeated vertices. -/
theorem divergence_walkCurrent [Fintype V] (p : G.Walk x y) (i : V) :
    divergence (walkCurrent p) i = (if i = x then 1 else 0) - (if i = y then 1 else 0) := by
  induction p with
  | nil => simp [walkCurrent, divergence]
  | @cons a b c _ p ih =>
    change (∑ j, (edgeCurrent a b i j + walkCurrent p i j)) = _
    rw [Finset.sum_add_distrib]
    change divergence (edgeCurrent a b) i + divergence (walkCurrent p) i = _
    rw [divergence_edgeCurrent, ih]
    abel

/-- Reachability suffices; no acyclicity, connectedness, or distinctness of the endpoints is needed. -/
theorem exists_current_of_reachable [Fintype V] (h : G.Reachable x y) :
    ∃ F : Current V, Antisymmetric F ∧ Supported G F ∧
      ∀ i, divergence F i = (if i = x then 1 else 0) - (if i = y then 1 else 0) := by
  obtain ⟨p⟩ := h
  exact ⟨walkCurrent p, walkCurrent_antisymmetric p, walkCurrent_supported p, divergence_walkCurrent p⟩

end Walk

open scoped Classical in
/-- Classical version requiring no `DecidableEq V` instance. -/
theorem exists_current_of_reachable_classical [Fintype V] {x y : V} (h : G.Reachable x y) :
    ∃ F : Current V, Antisymmetric F ∧ Supported G F ∧
      ∀ i, divergence F i = (if i = x then 1 else 0) - (if i = y then 1 else 0) :=
  exists_current_of_reachable h

section Side

variable [Fintype V] (q : V → Fin 3)

/-- Evaluation on the oriented `0 → 1` side of the coarse simplex. -/
def χ (F : Current V) : ℤ := ∑ i with q i = 0, ∑ j with q j = 1, F i j

/-- If no current goes from `0` to `2`, the `0 → 1` side is the full cut out of color `0`. -/
theorem χ_eq_sum_divergence (ha : Antisymmetric F)
    (h02 : ∀ i j, q i = 0 → q j = 2 → F i j = 0) :
    χ q F = ∑ i with q i = 0, divergence F i := by
  classical
  rw [sum_divergence_eq_cut ha]
  unfold χ
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_subset ?_ ?_
  · intro j hj
    have h₁ := (Finset.mem_filter.mp hj).2
    simp [h₁]
  · intro j hj hnot
    apply h02 i j (Finset.mem_filter.mp hi).2
    have hj₀ : q j ≠ 0 := by simpa using hj
    have hj₁ : q j ≠ 1 := by simpa using hnot
    exact (show ∀ k : Fin 3, k ≠ 0 → k ≠ 1 → k = 2 by decide) _ hj₀ hj₁

/-- Evaluation for any such current with one unit source `x` and one unit sink `y`. -/
theorem χ_eq_endpoints [DecidableEq V] {x y : V} (ha : Antisymmetric F)
    (h02 : ∀ i j, q i = 0 → q j = 2 → F i j = 0)
    (hd : ∀ i, divergence F i = (if i = x then 1 else 0) - (if i = y then 1 else 0)) :
    χ q F = (if q x = 0 then 1 else 0) - (if q y = 0 then 1 else 0) := by
  rw [χ_eq_sum_divergence q ha h02]
  simp only [hd, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Along a walk using only colors `0,1`, the net side count is the change of the
color-`1` indicator from start to finish. Vertices off the walk are unrestricted. -/
theorem χ_walkCurrent_of_two_colors [DecidableEq V] {x y : V} (p : G.Walk x y)
    (hq : ∀ v ∈ p.support, q v = 0 ∨ q v = 1) :
    χ q (walkCurrent p) = (if q y = 1 then 1 else 0) - (if q x = 1 then 1 else 0) := by
  have h02 (i j : V) (_ : q i = 0) (hj : q j = 2) : walkCurrent p i j = 0 := by
    apply walkCurrent_eq_zero_of_notMem_edges
    intro he
    simpa [hj] using hq j (p.snd_mem_support_of_mem_edges he)
  rw [χ_eq_endpoints q (walkCurrent_antisymmetric p) h02 (divergence_walkCurrent p)]
  rcases hq x p.start_mem_support with hx | hx <;>
    rcases hq y p.end_mem_support with hy | hy <;> simp [hx, hy]

/-- Vanishing on the rectangle `q⁻¹{0} × q⁻¹{1}` suffices, with no divergence assumption. -/
theorem χ_eq_zero_of_no_crossing (h : ∀ i j, q i = 0 → q j = 1 → F i j = 0) : χ q F = 0 :=
  Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦
    h i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- A missing color makes the corresponding side sum empty, for *any* current. -/
theorem χ_eq_zero_of_missing_color (F : Current V) (hq : (∀ v, q v ≠ 0) ∨ (∀ v, q v ≠ 1)) :
    χ q F = 0 :=
  χ_eq_zero_of_no_crossing q fun i j hi hj ↦ (hq.elim (fun h ↦ h i hi) (fun h ↦ h j hj)).elim

/-- If either end color of the side is missing from the walk, its evaluation is zero.
Here color `2` *is* allowed on the walk. -/
theorem χ_walkCurrent_eq_zero_of_missing_color [DecidableEq V] {x y : V} (p : G.Walk x y)
    (hq : (∀ v ∈ p.support, q v ≠ 0) ∨ (∀ v ∈ p.support, q v ≠ 1)) : χ q (walkCurrent p) = 0 := by
  apply χ_eq_zero_of_no_crossing
  intro i j hi hj
  apply walkCurrent_eq_zero_of_notMem_edges
  intro he
  exact hq.elim (fun h ↦ h i (p.fst_mem_support_of_mem_edges he) hi)
    (fun h ↦ h j (p.snd_mem_support_of_mem_edges he) hj)

end Side

end FC25

#print axioms FC25.sum_divergence_eq_cut
#print axioms FC25.current_eq_zero_on_bridge
#print axioms FC25.current_eq_zero_of_isAcyclic
#print axioms FC25.walkCurrent
#print axioms FC25.walkCurrent_antisymmetric
#print axioms FC25.walkCurrent_eq_zero_of_notMem_edges
#print axioms FC25.walkCurrent_supported
#print axioms FC25.divergence_walkCurrent
#print axioms FC25.exists_current_of_reachable
#print axioms FC25.exists_current_of_reachable_classical
#print axioms FC25.χ_eq_sum_divergence
#print axioms FC25.χ_eq_endpoints
#print axioms FC25.χ_walkCurrent_of_two_colors
#print axioms FC25.χ_eq_zero_of_no_crossing
#print axioms FC25.χ_eq_zero_of_missing_color
#print axioms FC25.χ_walkCurrent_eq_zero_of_missing_color
