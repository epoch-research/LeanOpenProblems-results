import Submission.E571.Interfaces

/-! The base marked edge, its star powers, and their linear extremal bound. -/
namespace E571.Construct
open Function SimpleGraph Finset

/-- The old left endpoint is the core and the old right endpoint is free. -/
def base : Rooted where
  P := { V := Bool, E := Unit, a := fun _ => false, b := fun _ => true, side := id,
         side_a := fun _ => rfl, side_b := fun _ => rfl, edge_inj := fun _ _ _ => rfl }
  core := Bool.not

@[simp] theorem base_a : base.a = 1 := by decide
@[simp] theorem base_b : base.b = 1 := by decide

def center (t : ℕ) : (base.power t).V := ⟨false,⟨0,Nat.zero_lt_one⟩⟩
def leaf (t : ℕ) (i : Fin t) : (base.power t).V := ⟨true,i⟩

@[simp] lemma center_adj_leaf (t : ℕ) (i : Fin t) : (base.power t).graph.Adj (center t) (leaf t i) :=
  ⟨⟨(),i⟩,Or.inl ⟨rfl,rfl⟩⟩

@[simp] lemma not_leaf_adj_leaf (t : ℕ) (i j : Fin t) : ¬(base.power t).graph.Adj (leaf t i) (leaf t j) := by
  rintro ⟨e,h|h⟩ <;> exact Bool.noConfusion (congrArg Sigma.fst h.1)

private def starVertices (t : ℕ) : Unit ⊕ Fin t ≃ (base.power t).V where
  toFun := Sum.elim (fun _ => center t) (leaf t)
  invFun
    | ⟨false,_⟩ => .inl ()
    | ⟨true,i⟩ => .inr i
  left_inv := by rintro (⟨⟩|i) <;> rfl
  right_inv := by
    rintro ⟨b,i⟩; cases b
    · have h : i = (⟨0,Nat.zero_lt_one⟩ : Fin 1) := @Subsingleton.elim (Fin 1) _ i _
      cases h; rfl
    · rfl

/-- This is exactly the star, including in the degenerate zero-slice case. -/
def baseStarIso (t : ℕ) : (base.power t).graph ≃g completeBipartiteGraph Unit (Fin t) :=
  RelIso.symm {
    toEquiv := starVertices t
    map_rel_iff' := by
      rintro (⟨⟩|i) (⟨⟩|j) <;> simp [starVertices,completeBipartiteGraph_adj,
        (center_adj_leaf t _).symm] }

theorem base_power_connected (t : ℕ) : (base.power t).graph.Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨center t,fun w => ?_⟩
  obtain ⟨u,rfl⟩ := (starVertices t).surjective w
  rcases u with _|j
  · exact .rfl
  · exact (center_adj_leaf t j).reachable

theorem base_power_edge {t : ℕ} (ht : 0 < t) : Nonempty (base.power t).E := ⟨⟨(),⟨0,ht⟩⟩⟩

/-- Degree at least t realizes a full copy, without controlling edges among the leaves. -/
lemma base_contained_of_degree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (v : V) (hdeg : t ≤ G.degree v) : (base.power t).graph ⊑ G := by
  classical
  apply (baseStarIso t).isContained.trans
  obtain ⟨N,hN,hc⟩ := exists_subset_card_eq
    (show t ≤ (G.neighborFinset v).card by rwa [card_neighborFinset_eq_degree])
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{v},N,by simp,by simpa using hc,?_⟩
  intro x hx y hy
  obtain rfl : x = v := by simpa using hx
  exact (G.mem_neighborFinset ..).mp (hN hy)

lemma base_extremal_le (t n : ℕ) : extremalNumber n (base.power t).graph ≤ n * t := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hFree
  have hd (v : Fin n) : G.degree v ≤ t :=
    (lt_of_not_ge (fun h => hFree (base_contained_of_degree G v h))).le
  have hs := Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun v _ => hd v)
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  simp only [sum_const,card_univ,smul_eq_mul] at hs
  omega

theorem base_power_upper (t : ℕ) : (base.power t).Upper 0 := by
  refine ⟨(t : ℝ) + 1,by positivity,fun n => ?_⟩
  simp only [add_zero,Real.rpow_one]
  calc
    _ ≤ ((n*t : ℕ) : ℝ) := by exact_mod_cast base_extremal_le t n
    _ ≤ ((t : ℝ)+1) * n := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

end E571.Construct
