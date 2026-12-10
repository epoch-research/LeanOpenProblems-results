import Submission.PortGraph29

/-! # Direct quantitative no-hosted-pattern conclusion for representative clan graphs -/
open SimpleGraph Function Finset Fintype
open scoped Classical symmDiff
namespace Erdos713.PortGraph

variable {P L A V : Type*} [Fintype V] [Fintype L] [Fintype P] {m : ℕ}

/-- No copy of the original (uncompiled) pattern can occur in any representative quotient in
which each edge is witnessed on at least fifteen sixteenths of its point clan.  Uniform constants
allow the host size threshold to depend arbitrarily on the entire finite input pattern. -/
theorem noHosted (Inc : P → L → Prop) (slot : P → L → Fin m) (hm : 4 ≤ m)
    (G : SimpleGraph V) (C : A → Finset V) (cen rep : A → V) (Q : A → A → Prop)
    (r D : ℝ) (free : (graph Inc slot).Free G)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (cenOK : ∀ i, cen i ∈ C i) (repOK : ∀ i, rep i ∈ C i)
    (size : ∀ i, ((3*m : ℕ) : ℝ) ≤ #(C i) ∧ (#(C i) : ℝ) ≤ 8*m)
    (hQ : ∀ i j, Q i j → 15*#(C i) ≤ 16*((C i).filter fun x => G.Adj x (rep j)).card)
    (Ddeg : ∀ i, D*9/10 ≤ (G.degree (cen i) : ℝ))
    (hball : ∀ i, ∀ x ∈ C i, (#(G.neighborFinset (cen i) ∆ G.neighborFinset x) : ℝ) ≤ r)
    (hr : 100*r ≤ D) (hD : 2 * ((Fintype.card P : ℝ)*(8*m)+Fintype.card L+
                            Fintype.card P+(Fintype.card P)*(m*(m*5))) ≤ D)
    (degInc : ∀ p, #(univ.filter (Inc p)) ≤ 3) : ¬ ClanLift.Hosted Inc Q := by
  intro hhost
  have lineCov i j (hij : Q i j) : ClanLift.generous G (C i) (rep j) := by
    dsimp only [ClanLift.generous]
    have hsum := card_sdiff_add_card_inter (C i) (G.neighborFinset (rep j))
    have hh : (C i).filter (fun x => G.Adj x (rep j)) = C i ∩ G.neighborFinset (rep j) := by
      ext x; simp only [mem_filter,mem_inter,mem_neighborFinset]; rw [adj_comm (v := x)]
    have hq := hQ i j hij
    rw [hh] at hq
    omega
  apply free <| (into_super Inc slot).trans <| ClanLift.lift_quotient G C cen rep Q Inc _ _ (8*m) r
    hdis cenOK repOK ?_ ?_ lineCov degInc hball ?_ hhost
  · intro i
    exact_mod_cast (size i).2
  · intro i
    have hc : 3*m ≤ #(C i) := by exact_mod_cast (size i).1
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  · intro i
    simp only [Fintype.card_prod,Fintype.card_fin]
    push_cast
    nlinarith [Ddeg i]

omit [Fintype P] in
/-- More convenient degree assumption: it suffices to have slots in `Fin 3`,
which need only distinguish the incident lines (as in WPattern.slot). -/
lemma at_most_three {inc : P → L → Prop} (f : P → L → Fin 3)
    (hf : ∀ p l j, inc p l → inc p j → f p l = f p j → l = j) (p : P) :
    #(univ.filter (inc p)) ≤ 3 := by
  let S := univ.filter (inc p)
  have hi : Injective (fun x : S => f p x.val) := fun x y hh => Subtype.ext (hf p _ _
       (mem_filter.mp x.prop).2 (mem_filter.mp y.prop).2 hh)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hi

end Erdos713.PortGraph
#print axioms Erdos713.PortGraph.noHosted
