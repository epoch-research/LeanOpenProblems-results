import FormalConjecturesUtil

/-! Exact walk layers for the dense heavy path argument (no path simplification needed). -/

namespace Erdos571.CK

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Vertices attainable by a walk of length exactly `k` from `x`. -/
noncomputable def layer (G : SimpleGraph V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | k+1 => (layer G x k).biUnion (G.neighborFinset ·)

@[simp] lemma layer_zero (G : SimpleGraph V) (x : V) : layer G x 0 = {x} := rfl

lemma mem_layer_succ {G : SimpleGraph V} {k : ℕ} {x y : V} :
    y ∈ layer G x (k+1) ↔ ∃ z ∈ layer G x k, G.Adj z y := by
  classical
  simp [layer]

/-- Bound valid also when the graph is empty or `D=0`. -/
theorem card_layer_le {G : SimpleGraph V} {D : ℕ} (hD : ∀ z, G.degree z ≤ D) (x : V) (k : ℕ) :
    #(layer G x k) ≤ D^k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [layer, pow_succ]
    apply (Finset.card_biUnion_le).trans
    calc
      ∑ z ∈ layer G x k, #(G.neighborFinset z) ≤ ∑ _ ∈ layer G x k, D :=
        Finset.sum_le_sum fun z _ ↦ (G.card_neighborFinset_eq_degree z).le.trans (hD z)
      _ = #(layer G x k) * D := by simp
      _ ≤ D ^ k * D := Nat.mul_le_mul_right _ ih

/-- Any ordered sequence with adjacent consecutive entries ends in the exact walk layer. -/
theorem mem_layer_of_steps {G : SimpleGraph V} {k : ℕ} (f : Fin (k+1) → V)
    (hf : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) :
    f (Fin.last k) ∈ layer G (f 0) k := by
  induction k with
  | zero => simp [layer]
  | succ k ih =>
    let g (i : Fin (k+1)) := f i.castSucc
    have hg : ∀ i : Fin k, G.Adj (g i.castSucc) (g i.succ) := fun i ↦ hf i.castSucc
    exact mem_layer_succ.mpr ⟨g (Fin.last k), ih g hg, hf (Fin.last k)⟩

/-- The penultimate vertex lies in the previous layer. -/
theorem penultimate_mem_layer {G : SimpleGraph V} {k : ℕ} (f : Fin (k+1+1) → V)
    (hf : ∀ i : Fin (k+1), G.Adj (f i.castSucc) (f i.succ)) :
    f (Fin.last k).castSucc ∈ layer G (f 0) k ∧ G.Adj (f (Fin.last k).castSucc) (f (Fin.last (k+1))) :=
  ⟨mem_layer_of_steps (fun i : Fin (k+1) ↦ f i.castSucc) (fun i ↦ hf i.castSucc), hf (Fin.last k)⟩

private lemma diff_of_diff {a b c d : Fin 2} (h : a ≠ b) (h₁ : a ≠ c) (h₂ : b ≠ d) : c ≠ d := by
  omega

/-- Under any proper two-coloring, equal-length layers from opposite colors have
opposite colors (hence do not intersect, even if the layers contain repeated-walk endpoints). -/
lemma colors_ne_of_mem_layers {G : SimpleGraph V} (c : G.Coloring (Fin 2)) {x y : V}
    (hxy : c x ≠ c y) (k : ℕ) {u v : V} (hu : u ∈ layer G x k) (hv : v ∈ layer G y k) : c u ≠ c v := by
  classical
  induction k generalizing u v with
  | zero => simp_all
  | succ k ih =>
    obtain ⟨s,hs,hsu⟩ := mem_layer_succ.mp hu
    obtain ⟨t,ht,htv⟩ := mem_layer_succ.mp hv
    exact diff_of_diff (ih hs ht) (c.valid hsu) (c.valid htv)

lemma layer_disjoint_of_adj {G : SimpleGraph V} (hb : G.IsBipartite) {x y : V}
    (hxy : G.Adj x y) (k : ℕ) : Disjoint (layer G x k) (layer G y k) := by
  classical
  obtain ⟨c⟩ := hb
  exact Finset.disjoint_left.mpr fun z hx hy ↦ (colors_ne_of_mem_layers c (c.valid hxy) k hx hy) rfl

end Erdos571.CK
