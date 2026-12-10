import Submission.ThickAPI

/-! # Private books of monochromatic reserve edges

For each reserve and color, embed the path indices in the available edges. Keeping
only the prescribed color of each path still gives an injection: a common edge
would force the two colors to agree at an endpoint. At a vertex, each incident
book is charged to one of the reserves and hence to one of its neighbors.
-/

namespace E184.Thick

open scoped Classical in
/-- In one reserve, use the rank of `j` in an embedding for its prescribed color. -/
private theorem exists_color_pick {J : Type*} [Fintype J] (T : Edges) (χ : ℕ → Fin 3)
    (c : J → Fin 3) (hsize : ∀ colr, Fintype.card J ≤
      (T.filter (fun q => ∀ z ∈ q, χ z = colr)).card) :
    ∃ p : J ↪ Edge, ∀ j, p j ∈ T ∧ ∀ z ∈ p j, χ z = c j := by
  choose emb hem using fun colr => Function.Embedding.exists_of_card_le_finset (hsize colr)
  let p (j : J) : Edge := emb (c j) j
  have hp (j : J) : p j ∈ T ∧ ∀ z ∈ p j, χ z = c j :=
    Finset.mem_filter.mp (hem (c j) ⟨j, rfl⟩)
  refine ⟨⟨p, ?_⟩, hp⟩
  intro i j hij
  obtain ⟨z, hz⟩ : ∃ z, z ∈ p i := ⟨_, Sym2.out_fst_mem (p i)⟩
  have hc : c i = c j := ((hp i).2 z hz).symm.trans ((hp j).2 z (hij ▸ hz))
  apply (emb (c j)).injective
  simpa only [p, hc] using hij

/-- The indices whose selected edge meets `z` inject into edges of the form
`s(z,y)` with `y` a neighbor in the reserve. -/
private theorem incident_picks_le {J : Type*} [Fintype J] {W : Nodes} {T : Edges}
    (hg : IsGraph W T) (p : J ↪ Edge) (hp : ∀ j, p j ∈ T) (z : ℕ) :
    (Finset.univ.filter (fun j => z ∈ p j)).card ≤ (nbrs W T z).card := by
  classical
  calc
    _ ≤ ((nbrs W T z).image (fun y => s(z,y))).card := by
      apply Finset.card_le_card_of_injOn p _ p.injective.injOn
      intro j hj
      obtain ⟨y, heq⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hj).2
      have he : s(z,y) ∈ T := heq ▸ hp j
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨(hg he).2.1, he⟩, heq.symm⟩
    _ ≤ _ := Finset.card_image_le

open scoped Classical in
/-- From every reserve `U a`, offer each path `j` a private edge of color `c j`.
At most `H` books per reserve can meet any given vertex of `W`. -/
theorem exists_books {τ J : Type*} [Fintype τ] [Fintype J] [DecidableEq τ] [DecidableEq J]
    {W : Nodes} {R : Edges} (U : τ → Edges) (χ : ℕ → Fin 3) (c : J → Fin 3) {H : ℕ}
    (hg : IsGraph W R) (hsub : ∀ a, U a ⊆ R) (hdisj : Pairwise fun a b => Disjoint (U a) (U b))
    (hdeg : ∀ a z, z ∈ W → (nbrs W (U a) z).card ≤ H)
    (hsize : ∀ a colr, Fintype.card J ≤ ((U a).filter (fun q => ∀ z ∈ q, χ z = colr)).card) :
    ∃ V : Books W R χ c (Fintype.card τ * H), ∀ (j : J) (a : τ), ∃ q ∈ V.B j, q ∈ U a := by
  choose pick hp using fun a => exists_color_pick (U a) χ c (hsize a)
  let B (j : J) : Edges := Finset.univ.image (fun a => pick a j)
  refine ⟨{ B := B, sub := ?_, separate := ?_, color := ?_, load := ?_ }, ?_⟩
  · intro j q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    exact hsub a (hp a j).1
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro q hqi hqj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hqi
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hqj
    by_cases hab : a = b
    · subst b
      exact hij ((pick a).injective heq.symm)
    · exact Finset.disjoint_left.mp (hdisj hab) (hp a i).1 (heq ▸ (hp b j).1)
  · intro j q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hp a j).2
  · intro z hz
    let S (a : τ) := Finset.univ.filter (fun j => z ∈ pick a j)
    have hS (a : τ) : (S a).card ≤ H :=
      (incident_picks_le (fun _ _ h => hg (hsub a h)) (pick a) (fun j => (hp a j).1) z).trans
        (hdeg a z hz)
    calc
      _ ≤ (Finset.univ.biUnion S).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨q, hq, hzq⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzq⟩⟩
      _ ≤ ∑ a, (S a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : τ, H := Finset.sum_le_sum fun a _ => hS a
      _ = _ := by simp
  · intro j a
    exact ⟨pick a j, Finset.mem_image_of_mem _ (Finset.mem_univ a), (hp a j).1⟩

end E184.Thick
