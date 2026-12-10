import Submission.EG.DenseDefs

/-! # The reserved stars and the three main graphs -/
namespace EG.Interior

/-- Edges from each hub to its prescribed receiver set. -/
def spokeEdges (H : Finset ℕ) (r : ℕ → Finset ℕ) : Edges ℕ :=
  H.biUnion fun z => (r z).image fun x => s(z,x)

theorem mem_spokeEdges {H : Finset ℕ} {r : ℕ → Finset ℕ} {e : Sym2 ℕ} :
    e ∈ spokeEdges H r ↔ ∃ z ∈ H, ∃ x ∈ r z, s(z,x) = e := by
  simp [spokeEdges, Finset.mem_biUnion, Finset.mem_image]

theorem spokeEdges_mono {H : Finset ℕ} {r t : ℕ → Finset ℕ} (h : ∀ z ∈ H, r z ⊆ t z) :
    spokeEdges H r ⊆ spokeEdges H t := by
  intro e he; obtain ⟨z,hz,x,hx,rfl⟩ := mem_spokeEdges.mp he
  exact mem_spokeEdges.mpr ⟨z,hz,x,h z hz hx,rfl⟩

theorem card_spokeEdges {H : Finset ℕ} {r : ℕ → Finset ℕ} (h : ∀ z ∈ H, (r z).card = 4) :
    (spokeEdges H r).card ≤ 4 * H.card := calc
  _ ≤ ∑ z ∈ H, ((r z).image fun x => s(z,x)).card := Finset.card_biUnion_le
  _ ≤ ∑ _ ∈ H, 4 := Finset.sum_le_sum fun z hz => Finset.card_image_le.trans_eq (h z hz)
  _ = _ := by simp [Nat.mul_comm]

/-- Ordered witnesses for the unordered edges are unique because the sides are disjoint. -/
theorem spokeEdges_disjoint {H U : Finset ℕ} {r t : ℕ → Finset ℕ} (hd : Disjoint U H)
    (hs : ∀ z ∈ H, r z ⊆ U) (hdj : ∀ z ∈ H, Disjoint (r z) (t z)) :
    Disjoint (spokeEdges H r) (spokeEdges H t) := by
  apply Finset.disjoint_left.mpr; intro e he hf
  obtain ⟨z,hz,x,hx,rfl⟩ := mem_spokeEdges.mp he
  obtain ⟨w,hw,y,hy,heq⟩ := mem_spokeEdges.mp hf
  rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Finset.disjoint_left.mp (hdj _ hz) hx hy
  · exact Finset.disjoint_left.mp hd (hs _ hz hx) hw

private lemma exists_grade (col : ℕ → Fin 3) (e : Sym2 ℕ) : ∃ i, ∀ x ∈ e, col x ≠ i := by
  let C := e.toFinset.image col
  have hc : C.card ≤ 2 := Finset.card_image_le.trans (by rw [Sym2.card_toFinset]; split <;> decide)
  have hex : ∃ i : Fin 3, i ∉ C := by
    by_contra! hall
    have he : C = Finset.univ := Finset.eq_univ_of_forall hall
    simp [he] at hc
  obtain ⟨i,hi⟩ := hex
  exact ⟨i, fun x hx he => hi (he ▸ Finset.mem_image_of_mem col (Sym2.mem_toFinset.mpr hx))⟩

/-- Assign an edge a colour missed by both of its endpoints (even at hubs). -/
noncomputable def grade (col : ℕ → Fin 3) (e : Sym2 ℕ) : Fin 3 := (exists_grade col e).choose

def verts (U H : Finset ℕ) (col : ℕ → Fin 3) (i : Fin 3) :=
  (U ∪ H).filter fun x => col x ≠ i

noncomputable def main (A : Edges ℕ) (col : ℕ → Fin 3) (i : Fin 3) :=
  A.filter fun e => grade col e = i

theorem on_main {U H : Finset ℕ} {A : Edges ℕ} {col : ℕ → Fin 3} (ha : On A (U ∪ H)) (i : Fin 3) :
    On (main A col i) (verts U H col i) := by
  intro x y h; obtain ⟨he,hi⟩ := Finset.mem_filter.mp h
  obtain ⟨hx,hy,hn⟩ := ha x y he
  have hm := (exists_grade col s(x,y)).choose_spec
  change grade col s(x,y) = i at hi
  subst i
  exact ⟨Finset.mem_filter.mpr ⟨hx,hm x (by simp)⟩, Finset.mem_filter.mpr ⟨hy,hm y (by simp)⟩,hn⟩

theorem main_pairwise (A : Edges ℕ) (col : ℕ → Fin 3) {i j} (hij : i ≠ j) :
    Disjoint (main A col i) (main A col j) := Finset.disjoint_left.mpr fun _ he hf =>
  hij ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)

end EG.Interior
