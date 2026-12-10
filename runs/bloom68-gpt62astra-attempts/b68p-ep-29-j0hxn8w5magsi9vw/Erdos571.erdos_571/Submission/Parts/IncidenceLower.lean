import Submission.Parts.IncidenceGraph
import Submission.Parts.IncidenceChart

/-! Generic polynomial incidence graphs over an infinite field exclude a fixed clean power. -/
noncomputable section
namespace ET.LowerBound
open MvPolynomial

abbrev Extra (P : Pat) := Fin (Fintype.card P.E - Fintype.card P.A)

theorem card_space (P : Pat) (hab : Fintype.card P.A ≤ Fintype.card P.E) :
    Fintype.card (Space (Extra P) P.A) = Fintype.card P.E := by
  simp [Space, Extra, Nat.sub_add_cancel hab]

/-- The fixed infinite-field construction. The dimension saving is the cancellation
 `|A| · s · |E|` between the vertex parameters and the solved coefficients. -/
theorem free_polynomial_host (K : Type) [Field K] [Infinite K] (P : Pat)
    (ha : 0 < Fintype.card P.A) (hab : Fintype.card P.A ≤ Fintype.card P.E) :
    ∃ t : ℕ, 0 < t ∧ ∃ f : P.A → MvPolynomial (Input (Extra P) P.A) K,
      (P.graph t).Free (hostGraph fun x a => eval x (f a)) := by
  classical
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp ha
  let B := Space (Extra P) P.A
  let s := Fintype.card P.E * Fintype.card P.R + 2
  let V := P.PV s × B
  let E := Fin s × P.E
  let m := Fintype.card E
  let en := (Fintype.equivFin E).symm
  let T := (E → Bool) × B
  let left (k : T) (i : Fin m) := PtEnd P (en i) (k.1 (en i))
  let right (k : T) (i : Fin m) := PtEnd P (en i) (!(k.1 (en i)))
  let inp (k : T) (i : Fin m) : Input (Extra P) P.A → V :=
    Sum.elim (fun b => (left k i, b)) (fun u => (right k i, .inl u))
  let out (k : T) (i : Fin m) (a : P.A) : V := (right k i, .inr a)
  let obs (k : T) (i : Fin s) : V := (.inr (a₀,i), k.2)
  have hdim : Fintype.card V + 1 < Fintype.card P.A * m + Fintype.card (Fin s) := by
    simp only [V, m, E, B, Fintype.card_prod, Pat.PV, Fintype.card_sum (α := P.R),
      Fintype.card_fin, card_space P hab]
    dsimp [s]; ring_nf; omega
  obtain ⟨f,q,hq,hrel⟩ := incidence_relation (K := K) inp out obs hdim
  obtain ⟨d, hescape⟩ := grid_escape hq
  let t := 2 * d ^ Fintype.card B + 1
  refine ⟨t, Nat.zero_lt_succ _, f, ?_⟩
  rintro ⟨g⟩
  let v (i : Fin t) := g (.inr (a₀, i))
  have hv : Function.Injective v := by
    intro i j he
    have h : (Sum.inr (a₀,i) : P.PV t) = Sum.inr (a₀,j) := g.injective he
    simpa using h
  obtain ⟨b, hb⟩ := large_coordinate (B := B) (Nat.lt_succ_self _) v hv
  obtain ⟨j,hj⟩ := hescape (fun i => (v i).2 b) hb
  obtain ⟨dir, hr⟩ := oriented_rows P g j
  let k : T := (dir,b)
  let emb := (petals P j).trans g.toEmbedding
  let w : V → K := fun (u,b) => (emb u).2 b
  have hr' (i : Fin m) : Row (fun x a => eval x (f a)) (emb (left k i)) (emb (right k i)) := hr (en i)
  have hin (i : Fin m) : (fun d => w (inp k i d)) = joint (emb (left k i)).2 (emb (right k i)).2 := by
    funext d; cases d <;> rfl
  have hi : Function.Injective (fun i d => w (inp k i d)) := by
    intro i i' he
    change (fun d => w (inp k i d)) = (fun d => w (inp k i' d)) at he
    rw [hin, hin] at he
    obtain ⟨h1,h2⟩ := row_determined (hr' i) (hr' i') he
    exact en.injective (named_inj P (emb.injective h1) (emb.injective h2))
  apply hj
  exact hrel k w hi (fun i a => by rw [hin]; exact (hr' i).2.2 a)

end ET.LowerBound
