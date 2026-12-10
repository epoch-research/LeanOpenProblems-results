import Submission.Interfaces

/-! Bounded edge pools. The caps are on unordered label pairs, and the degree
budget is shared by all label pairs incident to a vertex. -/
namespace EG184.PoolProof
open Finset
noncomputable section
open scoped Classical

/-- All pool edges incident to `v`. -/
def incident (G : Edges) (v : ℕ) : Edges := G.filter (fun e => v ∈ e)

def inc (G : Edges) (v : ℕ) : ℕ := (incident G v).card

/-- The part of `G` with a prescribed unordered pair of labels. -/
def fiber (f : ℕ → ℕ) (G : Edges) (p : Edge) : Edges := G.filter (fun e => e.map f = p)

/-- Available inter-label edges with both endpoints in `S`. -/
def allowed (E : Edges) (S : Finset ℕ) (f : ℕ → ℕ) : Edges :=
  E.filter (fun e => e ∈ S.sym2 ∧ ¬(e.map f).IsDiag)

lemma mem_allowed {E S f x y} : s(x,y) ∈ allowed E S f ↔
    s(x,y) ∈ E ∧ x ∈ S ∧ y ∈ S ∧ f x ≠ f y := by
  simp only [allowed, mem_filter, mk_mem_sym2_iff, Sym2.map_mk, Sym2.mk_isDiag_iff, and_assoc]

lemma inc_mono {F G : Edges} (h : F ⊆ G) (v : ℕ) : inc F v ≤ inc G v :=
  card_le_card (filter_subset_filter _ h)

lemma deg_le_inc (G : Edges) (v : ℕ) : deg G v ≤ inc G v := by
  apply card_le_card_of_injOn (fun w => s(v,w))
  · intro w hw; exact mem_filter.mpr ⟨mem_nb.mp hw, Sym2.mem_mk_left ..⟩
  · intro w₁ _ w₂ _ he; exact Sym2.congr_right.mp he

/-- Each edge makes at most two contributions, also when `T` contains only
some of its endpoints. -/
lemma sum_inc_le (T : Finset ℕ) (F : Edges) : ∑ v ∈ T, inc F v ≤ 2 * F.card := by
  let r (v : ℕ) (e : Edge) := v ∈ e
  calc
    _ = ∑ e ∈ F, (T.bipartiteBelow r e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _e ∈ F, 2 := by
      apply sum_le_sum
      intro e _
      have sub : T.bipartiteBelow r e ⊆ e.toFinset := fun _ hv =>
        Sym2.mem_toFinset.mpr ((mem_bipartiteBelow r).mp hv).2
      refine (card_le_card sub).trans ?_
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Maximum cardinality among feasible subsets makes a pool inclusion-maximal.
If all incident budgets have room, the only possible obstruction to insertion
is a full label fiber. -/
theorem maximal_pool (A : Edges) (f : ℕ → ℕ) (b M : ℕ) :
    ∃ F ⊆ A, (∀ v, inc F v ≤ b) ∧ (∀ p, (fiber f F p).card ≤ M) ∧
      ∀ e ∈ A, (∀ v ∈ e, inc F v < b) → (fiber f F (e.map f)).card < M → e ∈ F := by
  let good (G : Edges) := (∀ v, inc G v ≤ b) ∧ ∀ p, (fiber f G p).card ≤ M
  let C := A.powerset.filter good
  have memC {G : Edges} : G ∈ C ↔ G ⊆ A ∧ good G := by simp only [C,mem_filter,mem_powerset]
  have h0 : (∅ : Edges) ∈ C := memC.mpr ⟨empty_subset _, by simp [good, inc, incident, fiber]⟩
  obtain ⟨F,hF,hm⟩ := exists_max_image C Finset.card ⟨_,h0⟩
  obtain ⟨hFA,hb,hM⟩ := memC.mp hF
  refine ⟨F, hFA, hb, hM, ?_⟩
  intro e he he₁ he₂
  by_contra hn
  have hi : insert e F ∈ C := by
    refine memC.mpr ⟨insert_subset he hFA, ?_, ?_⟩
    · intro v
      unfold inc incident
      rw [filter_insert]
      split
      · next hv => exact (card_insert_le ..).trans (he₁ v hv)
      · exact hb v
    · intro p
      unfold fiber
      rw [filter_insert]
      split
      · next h => subst p; exact (card_insert_le ..).trans he₂
      · exact hM p
  have hh := hm _ hi
  rw [card_insert_of_notMem hn] at hh
  omega

/-- The label catalogue contains all occupied fibers, and has at most `L²` entries. -/
def keys (L : ℕ) : Finset Edge := (range L).sym2

lemma card_keys (L : ℕ) : (keys L).card ≤ L^2 := by
  rw [keys, sym2_eq_image]
  exact card_image_le.trans (by simp [sq])

lemma in_keys {E S f F L} (hF : F ⊆ allowed E S f) (hr : ∀ v ∈ S, f v < L)
    {e : Edge} (he : e ∈ F) : e.map f ∈ keys L := by
  obtain ⟨x, y⟩ := e
  obtain ⟨_, hx, hy, _⟩ := mem_allowed.mp (hF he)
  exact mk_mem_sym2_iff.mpr ⟨mem_range.mpr (hr x hx), mem_range.mpr (hr y hy)⟩

lemma card_pool_le {F : Edges} {f : ℕ → ℕ} {J : Finset Edge} {M : ℕ}
    (hin : ∀ e ∈ F, e.map f ∈ J) (hM : ∀ p, (fiber f F p).card ≤ M) : F.card ≤ J.card * M := calc
  _ = ∑ p ∈ J, (fiber f F p).card := card_eq_sum_card_fiberwise (fun e he => hin e he)
  _ ≤ ∑ _p ∈ J, M := sum_le_sum fun p _ => hM p
  _ = _ := by simp

/-- Vertices with no remaining degree budget. Only demand endpoints must avoid them. -/
def marked (S : Finset ℕ) (F : Edges) (b : ℕ) := S.filter fun v => b ≤ inc F v

lemma marked_cost (S : Finset ℕ) (F : Edges) (b : ℕ) :
    (marked S F b).card * b ≤ 2 * F.card := calc
  _ = ∑ _v ∈ marked S F b, b := by simp
  _ ≤ ∑ v ∈ marked S F b, inc F v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
  _ ≤ _ := sum_inc_le _ _

end
end EG184.PoolProof
