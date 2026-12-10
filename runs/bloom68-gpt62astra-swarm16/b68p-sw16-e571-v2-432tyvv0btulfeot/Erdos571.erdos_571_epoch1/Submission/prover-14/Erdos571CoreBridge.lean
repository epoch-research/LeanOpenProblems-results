import FormalConjecturesUtil

/-! # Minimum-degree scaffold from common rich path endpoints

For a rich pair of endpoints `(u,z)`, not all internal vertices of the
many length-`j` routes can be blocked by a small set.  In particular, the
last neighbours of `z` in the exact `(j-1)`-step frontier of `u` are many.
The frontier has bounded relative size, so one can peel it together with
its opposite shore to get high minimum degree even after prescribed
vertices have been removed.
-/

namespace Erdos571.CoreBridge

open Finset SimpleGraph
variable {V : Type*}
noncomputable section

open scoped Classical in
/-- Vertices reachable by exactly `i` (possibly repeated) edge steps. -/
def reach [Fintype V] (G : SimpleGraph V) (u : V) : ℕ → Finset V
  | 0 => {u}
  | j+1 => (reach G u j).biUnion (fun w => G.neighborFinset w)

/-- Extending walks one step grows their endpoint bound by at most `D`. -/
theorem card_reach_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (j : ℕ) : (reach G u j).card ≤ D^j := by
  classical
  induction j with
  | zero => simp [reach]
  | succ j ih =>
    rw [reach, pow_succ]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _w ∈ reach G u j, D := sum_le_sum fun w _ => by rw [card_neighborFinset_eq_degree]; convert! hD w using 2
      _ = (reach G u j).card * D := by simp
      _ ≤ _ := Nat.mul_le_mul_right D ih

/-- Every vertex of an indexed path lands in the corresponding frontier. -/
theorem mem_reach [Fintype V] {G : SimpleGraph V} {j : ℕ} (p : Fin (j+1) → V)
    (adj : ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) (i : Fin (j+1)) :
    p i ∈ reach G (p 0) i.val := by
  classical
  induction i using Fin.induction with
  | zero => simp [reach]
  | succ i hi =>
    rw [Fin.val_succ, reach]
    exact mem_biUnion.mpr ⟨_, hi, by simpa using adj i⟩

private theorem reach_oneColor [Fintype V] {G : SimpleGraph V} (C : G.Coloring (Fin 2))
    (u : V) (j : ℕ) : ∀ a ∈ reach G u j, ∀ b ∈ reach G u j, C a = C b := by
  classical
  induction j with
  | zero => simp [reach]
  | succ j ih =>
    intro a ha b hb
    obtain ⟨a', ha', had⟩ := mem_biUnion.mp (show a ∈ (reach G u j).biUnion (fun w => G.neighborFinset w) from ha)
    obtain ⟨b', hb', hbd⟩ := mem_biUnion.mp (show b ∈ (reach G u j).biUnion (fun w => G.neighborFinset w) from hb)
    have hc := ih _ ha' _ hb'
    have hc1 := C.valid ((G.mem_neighborFinset _ _).mp had)
    have hc2 := C.valid ((G.mem_neighborFinset _ _).mp hbd)
    rw [hc] at hc1
    exact Fin.ext (by have h1 := Fin.val_ne_of_ne hc1; have h2 := Fin.val_ne_of_ne hc2; omega)

/-- There is a simple length-`j` route avoiding any requested set of at most
`L` forbidden internal vertices. -/
def Avoid (G : SimpleGraph V) (j L : ℕ) (u z : V) : Prop :=
  ∀ M : Finset V, M.card ≤ L → ∃ p : Fin (j+1) ↪ V,
    p 0 = u ∧ p (Fin.last j) = z ∧
    (∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) ∧
    (∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ M)

theorem Avoid.mono {G : SimpleGraph V} {j L' L : ℕ} {u z : V} (h : Avoid G j L u z)
    (hL : L' ≤ L) : Avoid G j L' u z := fun M hm => h M (hm.trans hL)

private theorem card_lastNeighbours [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {j L : ℕ}
    (hj : 2 ≤ j) {u z : V} (h : Avoid G j L u z) :
    L < #((reach G u (j-1)).filter (G.Adj z)) := by
  classical
  by_contra! he
  obtain ⟨p, ha, hb, hadj, hav⟩ := h _ he
  let i : Fin j := ⟨j-1, by omega⟩
  have hlast : i.succ = Fin.last j := Fin.ext (by dsimp [i]; omega)
  have hpre := mem_reach (p : Fin (j+1) → V) hadj i.castSucc
  rw [ha] at hpre
  have hstep := hadj i
  rw [hlast, hb] at hstep
  exact hav i.castSucc (by dsimp [i]; omega) i.isLt (mem_filter.mpr ⟨hpre, hstep.symm⟩)

/-- Cross-edges counted from the first shore. -/
private def E (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) := ∑ x ∈ s, #(t.filter (G.Adj x))

private theorem E_comm (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V) : E G s t = E G t s := by
  classical
  unfold E
  simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, ← G.adj_comm] using
    (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := s) (t := t))

private theorem peel [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {M : ℕ} (h : M * (A.card + B.card) < E G A B) :
    ∃ X ⊆ A, ∃ Y ⊆ B, X.Nonempty ∧ Y.Nonempty ∧
      (∀ a ∈ X, M < #(Y.filter (G.Adj a))) ∧ (∀ b ∈ Y, M < #(X.filter (G.Adj b))) := by
  classical
  by_cases ha : ∀ a ∈ A, M < #(B.filter (G.Adj a))
  · by_cases hb : ∀ b ∈ B, M < #(A.filter (G.Adj b))
    · refine ⟨A, Subset.rfl, B, Subset.rfl, ?_, ?_, ha, hb⟩ <;> by_contra! hz <;> simp [hz, E] at h
    · push Not at hb
      obtain ⟨b, hb, hd⟩ := hb
      have he : E G (B.erase b) A + #(A.filter (G.Adj b)) = E G B A :=
        by unfold E; exact sum_erase_add _ _ hb
      rw [E_comm G (B.erase b) A, E_comm G B A] at he
      have hh : M * (#A + #(B.erase b)) < E G A (B.erase b) := by
        rw [← card_erase_add_one hb, ← Nat.add_assoc, Nat.mul_add, Nat.mul_one] at h
        omega
      obtain ⟨X, hX, Y, hY, hy⟩ := peel G hh
      exact ⟨X, hX, Y, hY.trans (erase_subset b B), hy⟩
  · push Not at ha
    obtain ⟨a, ha, hd⟩ := ha
    have he : E G (A.erase a) B + #(B.filter (G.Adj a)) = E G A B :=
      by unfold E; exact sum_erase_add _ _ ha
    have hh : M * (#(A.erase a) + #B) < E G (A.erase a) B := by
      rw [← card_erase_add_one ha, Nat.add_right_comm, Nat.mul_add, Nat.mul_one] at h
      omega
    obtain ⟨X, hX, Y, hY, hy⟩ := peel G hh
    exact ⟨X, hX.trans (erase_subset a A), Y, hY, hy⟩
termination_by A.card + B.card
decreasing_by all_goals first | have := card_erase_add_one hb; omega | have := card_erase_add_one ha; omega

/-- The heavy-pair forbidden-set threshold required to get minimum degree `N`,
discarding up to `f` vertices, when the first shore has at most `Q` times
the cardinality of the second. -/
def load (N f Q : ℕ) := (N+f+1)*(Q+1)

/-- Common rich endpoints yield a disjoint bipartite pair of nonempty shores
`Y', Z'` of minimum degree at least `N`, with `Z' ⊆ Z`, and neither shore
hitting the prescribed labels `F`. -/
theorem scaffold [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) {D j N f Q : ℕ} (hD : ∀ v, G.degree v ≤ D) (hj : 2 ≤ j)
    (F Z : Finset V) (u : V) (hf : F.card ≤ f) (hz : Z.Nonempty) (hZ : D^(j-1) ≤ Q*Z.card)
    (hR : ∀ z ∈ Z, Avoid G j (load N f Q) u z) :
    ∃ Y' Z' : Finset V, Z' ⊆ Z ∧ Y'.Nonempty ∧ Z'.Nonempty ∧ Disjoint Y' Z' ∧ Disjoint Y' F ∧
      Disjoint Z' F ∧ (∀ y ∈ Y', N ≤ #(Z'.filter (G.Adj y))) ∧ (∀ z ∈ Z', N ≤ #(Y'.filter (G.Adj z))) := by
  classical
  let Y := reach G u (j-1)
  have hy : #Y ≤ Q * #Z := (card_reach_le G u D hD _).trans hZ
  have hdg (z) (hz : z ∈ Z) : load N f Q < #(Y.filter (G.Adj z)) := card_lastNeighbours G hj (hR z hz)
  have hsep : Disjoint Y Z := by
    obtain ⟨C⟩ := hG
    refine disjoint_left.mpr fun z hyz hz => ?_
    obtain ⟨y, hy'⟩ := card_pos.mp <| (Nat.zero_le _).trans_lt <| hdg z hz
    obtain ⟨hyy, hadj⟩ := mem_filter.mp hy'
    exact C.valid hadj (reach_oneColor C u (j-1) z hyz y hyy)
  have hsum : load N f Q * #Z < E G Z Y := by
    calc
      _ = ∑ _z ∈ Z, load N f Q := by simp [mul_comm]
      _ < E G Z Y := by unfold E; exact Finset.sum_lt_sum_of_nonempty hz hdg
  have hcap : (N+f+1) * (#Z+#Y) < E G Z Y := by
    refine lt_of_le_of_lt ?_ hsum
    calc
      _ ≤ (N+f+1)*(#Z+Q*#Z) := by gcongr
      _ = _ := by unfold load; ring
  obtain ⟨Z₁, hz₁, Y₁, hy₁, hneZ, hneY, hminZ, hminY⟩ := peel G hcap
  have bigY : f < Y₁.card := by
    obtain ⟨z, hz⟩ := hneZ
    have := (hminZ z hz).trans_le (card_filter_le _ _)
    omega
  have bigZ : f < Z₁.card := by
    obtain ⟨y, hy⟩ := hneY
    have := (hminY y hy).trans_le (card_filter_le _ _)
    omega
  have shrink (B : Finset V) (x : V) (hx : N+f+1 < #(B.filter (G.Adj x))) :
      N ≤ #((B\F).filter (G.Adj x)) := by
    have heq : (B\F).filter (G.Adj x) = (B.filter (G.Adj x))\F := by ext a; simp; tauto
    rw [heq]
    have := @card_le_card_sdiff_add_card _ (B.filter (G.Adj x)) F _
    omega
  exact ⟨Y₁\F, Z₁\F, sdiff_subset.trans hz₁,
    sdiff_nonempty.mpr (fun h => (bigY.trans_le' hf).not_ge (card_le_card h)),
    sdiff_nonempty.mpr (fun h => (bigZ.trans_le' hf).not_ge (card_le_card h)),
    hsep.mono (sdiff_subset.trans hy₁) (sdiff_subset.trans hz₁), disjoint_sdiff.symm, disjoint_sdiff.symm,
    fun y hy => shrink _ _ (hminY y (sdiff_subset hy)), fun z hz => shrink _ _ (hminZ z (sdiff_subset hz))⟩

/-- Form of `scaffold` that uses the pivot theorem's embedded labels `W`
and spare `u`, and outputs the clean data for route assembly. -/
theorem of_common [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) {D j N h Q : ℕ} (hD : ∀ v, G.degree v ≤ D) (hj : 2 ≤ j)
    (x u : V) (W : Fin h ↪ V) (Z : Finset V) (hz : Z.Nonempty) (hZ : D^(j-1) ≤ Q*Z.card)
    (hu : ∀ z ∈ Z, Avoid G j (load N (h+2) Q) u z)
    (hW : ∀ i : Fin h, ∀ z ∈ Z, Avoid G j (load N (h+2) Q) (W i) z) :
    ∃ Y' Z' : Finset V, Y'.Nonempty ∧ Z'.Nonempty ∧ Disjoint Y' Z' ∧
      x ∉ Y' ∧ x ∉ Z' ∧ (∀ i, W i ∉ Y' ∧ W i ∉ Z') ∧
      (∀ y ∈ Y', N ≤ #(Z'.filter (G.Adj y))) ∧ (∀ z ∈ Z', N ≤ #(Y'.filter (G.Adj z))) ∧
      ∀ i : Fin h, ∀ z ∈ Z', Avoid G j N (W i) z := by
  classical
  let F := insert x (insert u (univ.map W))
  have hf : F.card ≤ h + 2 := (card_insert_le ..).trans <| by
    grw [card_insert_le, card_map, card_univ, Fintype.card_fin]
  obtain ⟨Y, Z', hZZ, hy, hz', hsep, hYF, hZF, hdegY, hdegZ⟩ :=
    scaffold G hG hD hj F Z u hf hz hZ hu
  have hX : x ∈ F := mem_insert_self ..
  have hWi (i : Fin h) : W i ∈ F := by simp [F]
  refine ⟨Y, Z', hy, hz', hsep, disjoint_right.mp hYF hX, disjoint_right.mp hZF hX,
    (fun i => ⟨disjoint_right.mp hYF (hWi i),disjoint_right.mp hZF (hWi i)⟩),
    hdegY, hdegZ, fun i z hm => (hW i z (hZZ hm)).mono ?_⟩
  unfold load
  nlinarith

end
end Erdos571.CoreBridge
