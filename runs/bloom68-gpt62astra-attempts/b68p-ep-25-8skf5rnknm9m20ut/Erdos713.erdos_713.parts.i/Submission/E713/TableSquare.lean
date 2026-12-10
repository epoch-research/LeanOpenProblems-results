import Submission.E713.TableRecords

/-! # Ordered pair-nodes and finite square incidence -/
namespace E713.Table
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev pool (p : V × V) := mates G p.1 p.2
abbrev num (p : V × V) := cn G p.1 p.2
lemma pool_card {p : V × V} (h : p.1 ≠ p.2) : (pool G p).card = num G p := by simp [cn,h,mates]
lemma mem_mates {a b w : V} : w ∈ mates G a b ↔ G.Adj a w ∧ G.Adj b w := by simp [mates]
lemma num_swap (a b : V) : cn G a b = cn G b a := by
  by_cases h : a = b; subst b; rfl
  simp [cn,h,Ne.symm h,inter_comm]

def Opp (p q : V × V) := p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ q.1 ∈ pool G p ∧ q.2 ∈ pool G p
lemma opp_sym {p q : V × V} (h : Opp G p q) : Opp G q p := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨e,f⟩ := (mem_mates G).mp c; obtain ⟨i,j⟩ := (mem_mates G).mp d
  exact ⟨b,a,(mem_mates G).mpr ⟨e.symm,i.symm⟩,(mem_mates G).mpr ⟨f.symm,j.symm⟩⟩

def neighbors (p : V × V) := univ.filter (Opp G p)
lemma neighbors_cap (p : V × V) : (neighbors G p).card ≤ (num G p)^2 := by
  by_cases hn : p.1 ≠ p.2
  · rw [← pool_card G hn,sq,← card_product]; apply card_le_card; intro q h
    exact mem_product.mpr ((mem_filter.mp h).2.2.2)
  · have he (q : V × V) : ¬ Opp G p q := fun hh ↦ hn hh.1
    simp [neighbors,he]

def shadowSet (t : ℝ) := univ.filter fun p ↦ ∃ q, Opp G p q ∧ t ≤ (num G q : ℝ)
lemma shadow_card (t : ℝ) : (shadowSet G t).card = shadow G t := by
  unfold shadowSet shadow; congr 1; ext p; simp only [mem_filter,mem_univ,true_and,Opp,Prod.exists]
  constructor
  · rintro ⟨a,b,⟨hp,hn,ha,hb⟩,ht⟩; exact ⟨hp,a,b,hn,ht,ha,hb⟩
  · rintro ⟨hp,a,b,hn,ht,ha,hb⟩; exact ⟨a,b,⟨hp,hn,ha,hb⟩,ht⟩

def excess := univ.filter fun p ↦ 4 ≤ num G p

def grow (S : Finset (V × V)) := S ∪ S.biUnion (neighbors G)
lemma grows {S : Finset (V × V)} {p q : V × V} (hp : p ∈ S) (h : Opp G p q) : q ∈ grow G S :=
  mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
lemma grow_self (S : Finset (V × V)) : S ⊆ grow G S := subset_union_left

/-- S3: neighbors of high pair-nodes are either in the moving shadow or
are charged with at most the square of the second cutoff per high node. -/
lemma grow_bound (S : Finset (V × V)) (t : ℝ) {K : ℕ} (ht : t ≤ K) :
    (grow G S).card ≤ 10*S.card + (shadow G t + (excess G).card*K^2) := by
  let f (p : V × V) := if num G p < 4 then neighbors G p else ∅
  let g (p : V × V) := if num G p ≤ K then neighbors G p else ∅
  have hsub : grow G S ⊆ (S ∪ S.biUnion f) ∪ (shadowSet G t ∪ (excess G).biUnion g) := by
    intro q hq; rcases mem_union.mp hq with hq|hq
    · exact mem_union_left _ (mem_union_left _ hq)
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hq; have hop := (mem_filter.mp h).2
    by_cases hl : num G p < 4
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,by simpa [f,hl] using h⟩))
    apply mem_union_right; by_cases hk : num G p ≤ K
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,by omega⟩,by simpa [g,hk] using h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,p,opp_sym G hop,ht.trans (by exact_mod_cast (le_of_not_ge hk))⟩)
  have hcap (p) (_ : p ∈ S) : (f p).card ≤ 9 := by
    dsimp [f]; split_ifs with hl
    · have hh : num G p ≤ 3 := by omega
      exact (neighbors_cap G p).trans (Nat.pow_le_pow_left hh 2)
    · simp
  have gcap (p) (_ : p ∈ excess G) : (g p).card ≤ K^2 := by
    dsimp [g]; split_ifs with hk; exact (neighbors_cap G p).trans (Nat.pow_le_pow_left hk 2); simp
  have h1 := card_biUnion_le (s := S) (t := f) |>.trans (sum_le_sum hcap)
  have h2 := card_biUnion_le (s := excess G) (t := g) |>.trans (sum_le_sum gcap)
  have h := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  rw [shadow_card] at h; simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h1 h2; omega

end
end E713.Table
