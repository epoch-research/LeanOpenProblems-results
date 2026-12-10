import Submission.Erdos713.BareBound
import Submission.Erdos713.CoarseClean
import Submission.Erdos713.DegTrim
import Submission.Erdos713.HubHigh
/-! # Uniform-in-multiplicity ear-link and degree cleanup for the forbidden pattern -/
open SimpleGraph Finset E713 E713.Pattern
open scoped Classical
namespace Erdos713.BoolNet
universe u
set_option backward.isDefEq.respectTransparency.types false

theorem hasManyEars_antitone {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {a b : ℕ}
    (hab : a ≤ b) (h : HasManyEars G x y b) : HasManyEars G x y a :=
  ⟨h.choose,h.choose_spec.1,hab.trans h.choose_spec.2.1,h.choose_spec.2.2⟩

private theorem bare_adj_of_arc {F : Pattern} {k t : ℕ} {x y : Core F k}
    (h : Arc F k t (.core x) (.core y)) : (F.bareGraph k).Adj x y := by
  cases h with
  | book b => exact (CoreArc.book b).adj
  | oldWing e j s => exact (CoreArc.oldWing e j s).adj
  | newWing e j s => exact (CoreArc.newWing e j s).adj
  | cross e => exact (CoreArc.cross e).adj

theorem heavy_free {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Pattern) (k t K : ℕ)
    (hK : Fintype.card (Vertex F k t) ≤ K+1) (hG : (F.graph k t).Free G) :
    (F.bareGraph k).Free (heavyEarGraph G K) := by
  rintro ⟨f⟩
  exact hG (isContained_graph_of_high_core G hK f f.injective
    (fun {u v} h => (f.toHom.map_adj (bare_adj_of_arc h)).1)
    (fun b => (f.toHom.map_adj (CoreArc.book b).adj).2))

/-- All constants are chosen before the multiplicity `t`. Removing `C*n*sqrt n` edges
leaves a graph of second moment `A*t*n²` in which every surviving edge has only `A*t`
mutually disjoint ears even in the *original* graph. -/
theorem coarse_preclean (F : Pattern) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 0 < A ∧ ∀ (t : ℕ), 0 < t →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), (F.graph k t).Free G →
      ∃ I : SimpleGraph V, I ≤ G ∧
        (G.edgeFinset.card:ℝ) ≤ I.edgeFinset.card + C*(Fintype.card V)*Real.sqrt (Fintype.card V) ∧
        (∀ x y, I.Adj x y → ¬ HasManyEars G x y (A*t+1)) ∧
        (∑ v, I.degree v ^ 2) ≤ A*t*(Fintype.card V)^2 := by
  classical
  obtain ⟨C,hC,h⟩ := bare_free_bound.{u} F k hk
  let a := Fintype.card (Core F k) + 4*Fintype.card (Book F k)
  let A := 8*a + 2
  refine ⟨C,hC,A,by dsimp [A]; omega,?_⟩
  intro t ht V _ G hG
  let K := Fintype.card (Vertex F k t)
  have hK : K ≤ a*(t+1) := vertex_card_linear F k t
  have hK' : 4*K+2 ≤ A*t := by dsimp [A]; nlinarith [Nat.mul_le_mul_left a (show 1≤t by omega)]
  obtain ⟨I,hIG,hI,hlo,hm⟩ := remove_heavy_ear_graph G K
  have hb := h (heavyEarGraph G K) (heavy_free G F k t K (by dsimp [K]; omega) hG)
  refine ⟨I,hIG,?_,fun x y xy he => hlo _ _ xy (hasManyEars_antitone (by omega) he),
    hm.trans (Nat.mul_le_mul_right _ hK')⟩
  exact (show (G.edgeFinset.card:ℝ) ≤ (I.edgeFinset.card:ℝ) + (heavyEarGraph G K).edgeFinset.card by exact_mod_cast hI.le).trans (add_le_add_right hb _)

/-- High-maximum-degree trimming at cost proportional to `1/M` after the high-ear
cleanup. The bound on ear links in `G` remains valid on every edge of `J`. -/
theorem coarse_preclean_trim (F : Pattern) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ A : ℕ, 0 < A ∧ ∀ {n t : ℕ}, 0 < n → 0 < t →
      ∀ (M : ℝ), 0 < M → ∀ G : SimpleGraph (Fin n), (F.graph k t).Free G →
      ∃ J : SimpleGraph (Fin n), J ≤ G ∧
        (G.edgeFinset.card:ℝ) ≤ J.edgeFinset.card + C*n*Real.sqrt n + ((A:ℝ)/M)*Real.sqrt t*n*Real.sqrt n ∧
        (∀ x y, J.Adj x y → ¬ HasManyEars G x y (A*t+1)) ∧
        (∀ v, (J.degree v:ℝ) ≤ M*Real.sqrt ((t:ℝ)*n)) := by
  classical
  obtain ⟨C,hC,A,hA,h⟩ := coarse_preclean.{0} F k hk
  refine ⟨C,hC,A,hA,?_⟩
  intro n t hn ht M hM G hfree
  obtain ⟨I,hIG,he,hlow,hm⟩ := h t ht G hfree
  simp only [Fintype.card_fin] at he hm
  obtain ⟨J,hJI,hJG,hdeg,hc⟩ := exists_scaled_degreeTrim_after hIG hn (by exact_mod_cast ht : (0:ℝ)<t) hM he
    (show (∑ v, (I.degree v:ℝ)^2) ≤ (A:ℝ)*t*(n:ℝ)^2 by exact_mod_cast hm)
  exact ⟨J,hJG,hc,fun x y xy => hlow x y (hJI xy),hdeg⟩

end Erdos713.BoolNet
