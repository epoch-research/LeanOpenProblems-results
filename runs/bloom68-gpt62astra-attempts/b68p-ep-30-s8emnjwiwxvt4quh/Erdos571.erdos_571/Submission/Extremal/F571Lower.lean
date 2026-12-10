import Submission.Extremal.F571Pages
import Submission.Algebraic.BCFullFiber

/-! # Transferring BC's full anchored-fiber bound to the finite family

A lower bound for avoiding just the disjoint power would not suffice. Instead
we exclude *all* exact unions at once using `BC.rooted_fiber_bound`.
-/
namespace Family571
open BC SimpleGraph Finset Fintype Filter Asymptotics
noncomputable section
open Classical

/-- The same coefficients, prime cutoff and page threshold work for all
levels, all ordered root lists, and every member of the whole union family. -/
theorem all_levels_family_free {r a b : ℕ} (T : SimpleGraph (Vertex r a))
    (he : T.edgeFinset.card = b) (hbal : Balanced T b) :
    let s := b*r+a+2
    ∃ c : Fin a × Mons b s → ℤ, ∃ L N : ℕ, ∀ t > L, ∀ p > N, [Fact p.Prime] → ∀ w,
      FamilyFree (powerFamily T t) (levelGraph (fun j ↦ (c j : ZMod p)) w) := by
  obtain ⟨c,L,N,hc⟩ := rooted_fiber_bound r a b T he hbal
  refine ⟨c,L,N,?_⟩
  intro t ht p hp _ w H hH hcopy
  obtain ⟨m⟩ := hcopy
  obtain ⟨P,_⟩ := mem_powerFamily.mp hH
  let Q := P.post m
  have h := hc p hp w Q.root (Fin t) (fun i ↦ (Q.page i).toEmbedding)
    (fun _ _ hh ↦ Q.inj (Copy.ext fun x ↦ congrArg (fun e : Vertex r a ↪ Host b (ZMod p) ↦ e x) hh)) Q.agree
    (fun i _ _ hh ↦ (Q.page i).toHom.map_adj hh)
  exact ht.not_ge (by simpa using h)

/-- An exact union of pages with no isolated vertices also has none. This
side condition is essential when padding the host with isolated vertices. -/
lemma union_no_isolates {r a t : ℕ} {T : SimpleGraph (Vertex r a)}
    (hT : ∀ x, ∃ y, T.Adj x y) {H : LGraph} (hH : H ∈ powerFamily T t) :
    ∀ u, ∃ v, H.2.Adj u v := by
  obtain ⟨P,hcov,_⟩ := mem_powerFamily.mp hH
  intro u
  obtain ⟨i,x,rfl⟩ := hcov u
  obtain ⟨y,hy⟩ := hT x
  exact ⟨_,(P.page i).toHom.map_adj hy⟩

lemma family_padded_edges {V : Type} [Fintype V] {F : Family} {G : SimpleGraph V}
    (hF : ∀ H ∈ F, ∀ u, ∃ v, H.2.Adj u v) (hf : FamilyFree F G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumberForFamily n F := by
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa)
  have hpad : FamilyFree F (G.map e) := fun H hH ↦ free_map_no_isolates (hF H hH) (hf H hH) e
  have he : (G.map e).edgeFinset.card = G.edgeFinset.card := by convert! card_edgeFinset_map e G
  rw [← he]; convert! edges_le_extremal hpad using 1
  apply edgeCard_irrel

/-- Family lower bound on exactly the scale used by `BC.lower_of_prime_levels`:
large prime `p`, `2 p^b` vertices, and at least `p^(b+b-a)` edges. -/
theorem balanced_family_lower {r a b : ℕ} (hb : b ≠ 0) (hab : a ≤ b+b)
    (T : SimpleGraph (Vertex r a)) (he : T.edgeFinset.card = b) (hbal : Balanced T b)
    (hT : ∀ x, ∃ y, T.Adj x y) : ∃ L : ℕ, ∀ t > L,
    (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b)) =O[atTop]
      (fun n ↦ (extremalNumberForFamily n (powerFamily T t) : ℝ)) := by
  obtain ⟨c,L,N,hfree⟩ := all_levels_family_free T he hbal
  refine ⟨L,?_⟩; intro t ht
  apply lower_of_prime_levels (N := N) hb hab
  intro p hp hpN n hn
  let : Fact p.Prime := ⟨hp⟩
  let C := fun j ↦ (c j : ZMod p)
  obtain ⟨w,hw⟩ := exists_dense_level hab (fun e ↦ edgeValue C e.1 e.2)
  let G := levelGraph C w
  have hedges : p^(b+b-a) ≤ G.edgeFinset.card := by
    rw [ZMod.card] at hw
    apply hw.trans
    apply le_trans ?_ (relationGraph_edges (fun x y ↦ edgeValue C x y = w))
    apply card_le_card
    intro e hh; simpa only [mem_filter] using hh
  apply hedges.trans (family_padded_edges (fun _ h ↦ union_no_isolates hT h) (hfree t ht p hpN w) ?_)
  simpa [Host,Point,two_mul] using hn

end
end Family571
