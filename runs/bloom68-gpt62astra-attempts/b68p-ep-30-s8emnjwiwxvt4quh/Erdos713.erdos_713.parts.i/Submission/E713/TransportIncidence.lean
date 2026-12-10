import Submission.E713.PackCore

/-! # Counting the two spokes of a parent--child incidence -/
namespace E713.Pack.Transport
open SimpleGraph Finset Gadget Fan
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

def holds (G : SimpleGraph V) (q p : V × V) : Prop := G.Adj q.1 p.1 ∧ G.Adj q.2 p.2

theorem pair_cap (win : Window G R K) : Fintype.card (V × V) ≤ R^4 := by
  rw [Fintype.card_prod]; nlinarith only [Nat.mul_le_mul win.card_le win.card_le]

theorem children_cap (win : Window G R K) (E : Bottom G) (q : V × V) :
    (children G E q).card ≤ (K*R)^2 := calc
  _ ≤ ((N G q.1) ×ˢ (N G q.2)).card := card_le_card fun p hp =>
    mem_product.mpr ⟨(G.mem_neighborFinset ..).mpr (mem_filter.mp hp).2.1,(G.mem_neighborFinset ..).mpr (mem_filter.mp hp).2.2⟩
  _ ≤ _ := by simpa [sq] using Nat.mul_le_mul (win.max_deg q.1) (win.max_deg q.2)

private theorem parents_of (p : V × V) : (univ.filter fun q => holds G q p) = N G p.1 ×ˢ N G p.2 := by
  ext q; simp [holds,adj_comm]

/-- Put back both spokes, using the minimum degree only on active endpoints. -/
theorem child_mass (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K) :
    R^6 ≤ K^3 * ∑ q, (children G E q).card := by
  classical
  have ch (q : V × V) : children G E q = E.rel.filter (holds G q) := by
    ext p; simp only [children,mem_filter,holds]
  have flip : (∑ q, (children G E q).card) = ∑ p ∈ E.rel, G.degree p.1 * G.degree p.2 := calc
    _ = ∑ p ∈ E.rel, (univ.filter fun q => holds G q p).card := by
      simp_rw [ch]; exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (holds G)
    _ = _ := sum_congr rfl fun p _ => by simp only [parents_of,card_product,card_neighborFinset_eq_degree]
  have pt (p : V × V) (hp : p ∈ E.rel) : R^2 ≤ K^2 * (G.degree p.1 * G.degree p.2) := by
    let P := E.pin p hp
    have hx := win.min_active p.1 (P.square false false).degree_pos_left
    have hy := win.min_active p.2 (P.square true false).degree_pos_left
    nlinarith only [Nat.mul_le_mul hx hy]
  have low : E.rel.card * R^2 ≤ K^2 * ∑ p ∈ E.rel, G.degree p.1 * G.degree p.2 := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] using sum_le_sum pt
  rw [flip]; nlinarith only [Nat.mul_le_mul_right (R^2) load.many,Nat.mul_le_mul_left K low]

/-- A certificate hit by at least one of its parents. -/
def parentHit (G : SimpleGraph V) (E : Bottom G) (q p : V × V) : Prop :=
  q.1 ∈ E.parts G p ∨ q.2 ∈ E.parts G p

noncomputable def hits (G : SimpleGraph V) (E : Bottom G) (q : V × V) :=
  (children G E q).filter (parentHit G E q)

/-- A parent in the 21-label pin leaves at most one neighborhood's worth
of choices for the other parent. -/
theorem hit_sum (win : Window G R K) (E : Bottom G) : (∑ q, (hits G E q).card) ≤ 42*K*R^5 := by
  classical
  let r := fun q p => holds G q p ∧ parentHit G E q p
  have eqn (q : V × V) : hits G E q = E.rel.filter (r q) := by
    ext p; unfold hits children; rw [mem_filter,mem_filter,mem_filter]; dsimp [r,holds]; tauto
  have pt (p : V × V) (hp : p ∈ E.rel) : (univ.filter fun q => r q p).card ≤ 42*(K*R) := by
    let S := E.parts G p
    have cs : S.card = 21 := by simp only [S,Bottom.parts,dif_pos hp,card_map,card_univ]; decide
    have sub : (univ.filter fun q => r q p) ⊆ S ×ˢ N G p.2 ∪ N G p.1 ×ˢ S := by
      intro q hq; obtain ⟨⟨hu,hv⟩,h|h⟩ := (mem_filter.mp hq).2
      · exact mem_union_left _ (mem_product.mpr ⟨h,(G.mem_neighborFinset ..).mpr hv.symm⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨(G.mem_neighborFinset ..).mpr hu.symm,h⟩)
    apply (card_le_card sub).trans ((card_union_le ..).trans ?_)
    simp only [card_product,card_neighborFinset_eq_degree,cs]; have := win.max_deg p.1; have := win.max_deg p.2; omega
  calc
    _ = ∑ p ∈ E.rel, (univ.filter fun q => r q p).card := by
      simp_rw [eqn]; exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ E.rel.card * (42*(K*R)) := by simpa using sum_le_sum pt
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (42*(K*R)) ((card_le_univ E.rel).trans (pair_cap win))]

/-- Incidences using a given label among the children. -/
noncomputable def users (G : SimpleGraph V) (E : Bottom G) (z : V) (q : V × V) :=
  (children G E q).filter fun p => z ∈ E.parts G p

def coord {α : Type*} (e : Bool) (p : α × α) := pick p.1 p.2 e

/-- With one parent pinned, at most `K R` parent pairs per child.
This single bound works for either conditional orientation. -/
theorem fixed_users (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K)
    (e : Bool) (d z : V) (A : Finset (V × V)) (fixd : ∀ q ∈ A, coord e q = d) :
    (∑ q ∈ A, (users G E z q).card) ≤ K^2*R^3 := by
  classical
  let U := E.rel.filter fun p => z ∈ E.parts G p
  have eqn (q : V × V) : users G E z q = U.filter (holds G q) := by
    ext; simp only [U,users,holds,children,mem_filter]; tauto
  have bound (p : V × V) : (A.filter fun q => holds G q p).card ≤ K*R := by
    cases e
    · have sub : (A.filter fun q => holds G q p) ⊆ {d} ×ˢ N G p.2 := by
        intro q hq; obtain ⟨ha,hu,hv⟩ := mem_filter.mp hq
        exact mem_product.mpr ⟨mem_singleton.mpr (fixd q ha),(G.mem_neighborFinset ..).mpr hv.symm⟩
      exact (card_le_card sub).trans (by simpa using win.max_deg p.2)
    · have sub : (A.filter fun q => holds G q p) ⊆ N G p.1 ×ˢ {d} := by
        intro q hq; obtain ⟨ha,hu,hv⟩ := mem_filter.mp hq
        exact mem_product.mpr ⟨(G.mem_neighborFinset ..).mpr hu.symm,mem_singleton.mpr (fixd q ha)⟩
      exact (card_le_card sub).trans (by simpa using win.max_deg p.1)
  calc
    _ = ∑ p ∈ U, (A.filter fun q => holds G q p).card := by
      simp_rw [eqn]; exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (holds G)
    _ ≤ U.card*(K*R) := by simpa using sum_le_sum (s := U) (fun p _ => bound p)
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (K*R) (show U.card ≤ K*R^2 from load.global z)]

end E713.Pack.Transport
