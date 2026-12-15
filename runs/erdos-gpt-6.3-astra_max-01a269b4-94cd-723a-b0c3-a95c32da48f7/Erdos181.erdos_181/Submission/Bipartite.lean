import FormalConjecturesUtil

/-!
# Bipartite formulation of the cube embedding problem

Here the two copies of the vertex set of the cube are mapped to different parts of
an arbitrary bipartite graph.  Retaining just one parity class in each copy gives a
single cube.  We use the full double cover to avoid special cases about sizes of
parity classes in dimension zero.
-/

namespace Erdos181

open Finset SimpleGraph Function


abbrev Vertex (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- Neighbours indexed by the coordinate to change. -/
def star (v : Vertex n) : Fin n ↪ Vertex n where
  toFun i j := if j = i then !v j else v j
  inj' := by
    intro i j he
    by_contra hij
    simpa [hij] using congrFun he i

lemma star_apply (v : Vertex n) (i j : Fin n) :
    star v i j = if j = i then !v j else v j := rfl

lemma adj_iff_star {u v : Vertex n} : (hypercube n).Adj u v ↔ ∃ i, u = star v i := by
  rw [hypercube_adj, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, funext fun j ↦ ?_⟩
    have h : u j ≠ v j ↔ j = i := by
      simpa using (show j ∈ univ.filter (fun k ↦ u k ≠ v k) ↔ j ∈ ({i} : Finset _) by rw [hi])
    rw [star_apply]
    by_cases e : j = i
    · have hn := h.mpr e
      simp [e] at *
      cases hu : u i <;> cases hv : v i <;> simp_all
    · rw [if_neg e]
      exact not_ne_iff.mp (mt h.mp e)
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases h : j = i <;> simp [star_apply, h]

/-- An integer sign for the bipartition. -/
def sign (v : Vertex n) : ℤ := ∏ i, if v i then (-1 : ℤ) else 1

lemma sign_ne (v : Vertex n) : sign v ≠ 0 := by
  simp only [sign, prod_ne_zero_iff]
  intro i _
  split <;> norm_num

lemma sign_star (v : Vertex n) (i : Fin n) : sign (star v i) = -sign v := by
  let f : Vertex n → Fin n → ℤ := fun w j ↦ if w j then -1 else 1
  change (∏ j, f (star v i) j) = -(∏ j, f v j)
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (f v) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, f (star v i) j = ∏ j ∈ univ.erase i, f v j := by
    refine prod_congr rfl (fun j hj ↦ ?_)
    simp only [f, star_apply, if_neg (mem_erase.mp hj).1]
  rw [he]
  cases hv : v i <;> simp [f, star_apply, hv]

lemma sign_adj {v w : Vertex n} (h : (hypercube n).Adj v w) :
    sign v = -sign w := by
  obtain ⟨i, rfl⟩ := adj_iff_star.mp h
  exact sign_star _ _

@[simp] lemma card_vertex (n : ℕ) : Fintype.card (Vertex n) = 2 ^ n := by
  simp [Vertex]

/-- Embedding of the two bipartite copies. -/
def HasDouble {X Y : Type*} (n : ℕ) (R : X → Y → Prop) : Prop :=
  ∃ (a : Vertex n ↪ X) (b : Vertex n ↪ Y),
    ∀ (v : Vertex n) (i : Fin n), R (a (star v i)) (b v)

lemma HasDouble.copy {M : ℕ} (G : SimpleGraph (Fin (M + M)))
    (h : HasDouble n (fun x y : Fin M ↦
      G.Adj (finSumFinEquiv (.inl x)) (finSumFinEquiv (.inr y)))) :
    (hypercube n).IsContained G := by
  obtain ⟨a,b,hab⟩ := h
  let f (v : Vertex n) : Fin M ⊕ Fin M := if sign v > 0 then .inl (a v) else .inr (b v)
  have hf : Injective f := by
    intro u v h
    unfold f at h
    split_ifs at h <;> simp_all only [Sum.inl.injEq, Sum.inr.injEq,
      EmbeddingLike.apply_eq_iff_eq]
  have hg : ∀ {u v : Vertex n}, (hypercube n).Adj u v →
      G.Adj (finSumFinEquiv (f u)) (finSumFinEquiv (f v)) := by
    intro u v huv
    have hz := sign_adj huv
    have hn := sign_ne u
    by_cases hu : sign u > 0
    · have hv : ¬sign v > 0 := by omega
      simp only [f, if_pos hu, if_neg hv]
      obtain ⟨i, rfl⟩ := adj_iff_star.mp huv
      exact hab v i
    · have hv : sign v > 0 := by omega
      simp only [f, if_pos hv, if_neg hu]
      obtain ⟨i, rfl⟩ := adj_iff_star.mp huv.symm
      exact (hab u i).symm
  exact ⟨⟨⟨finSumFinEquiv ∘ f, hg⟩, finSumFinEquiv.injective.comp hf⟩⟩

open Classical in
/-- At least half of the rows have at least half of the columns as neighbours. -/
def Favored {M : ℕ} (R : Fin (2*M) → Fin (2*M) → Prop) : Prop :=
  M ≤ #{x | M ≤ #{y | R x y}}

lemma favored_or_not {M : ℕ} (R : Fin (2*M) → Fin (2*M) → Prop) :
    Favored R ∨ Favored (fun x y ↦ ¬R x y) := by
  classical
  unfold Favored
  have hc := card_filter_add_card_filter_not (s := univ) (fun x ↦ M ≤ #{y | R x y})
  have hle : #{x | ¬M ≤ #{y | R x y}} ≤ #{x | M ≤ #{y | ¬R x y}} := by
    refine card_le_card (fun x hx ↦ ?_)
    have hy := card_filter_add_card_filter_not (s := univ) (R x)
    simp only [card_univ, Fintype.card_fin] at hy
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_contra h
    exact (Nat.ne_of_lt (show #{y | R x y} + #{y | ¬R x y} < 2 * M by omega)) hy
  simp only [card_univ, Fintype.card_fin] at hc
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  convert (show M ≤ #{x | M ≤ #{y | ¬R x y}} by omega) using 1
  congr 1
  ext x
  simp only [mem_filter]

lemma property_of_bipartite {n M : ℕ}
    (h : ∀ R : Fin (2*M) → Fin (2*M) → Prop, Favored R → HasDouble n R) :
    ∀ G : SimpleGraph (Fin (4 * M)), (hypercube n).IsContained G ∨ (hypercube n).IsContained Gᶜ := by
  rw [show 4 * M = 2 * M + 2 * M by omega]
  intro G
  let R := fun x y : Fin (2*M) ↦ G.Adj (finSumFinEquiv (.inl x)) (finSumFinEquiv (.inr y))
  rcases favored_or_not R with h₁ | h₂
  · exact Or.inl ((h R h₁).copy G)
  · right
    apply HasDouble.copy Gᶜ
    obtain ⟨a, b, hab⟩ := h _ h₂
    refine ⟨a, b, fun v i ↦ (compl_adj G _ _).mpr ⟨?_, hab v i⟩⟩
    exact fun he ↦ Sum.inl_ne_inr (finSumFinEquiv.injective he)

lemma ramsey_of_bipartite {n M : ℕ}
    (h : ∀ R : Fin (2*M) → Fin (2*M) → Prop, Favored R → HasDouble n R) :
    diagonalGraphRamsey (hypercube n) ≤ 4 * M := by
  exact Nat.sInf_le (property_of_bipartite h)

end Erdos181
