import Submission.Assignments

/-!
# Sampling and cliques

A pattern forced in every sample of `t` vertices must occur frequently.
We allow repeated sample vertices, but bound the number of samples with collisions.
-/

namespace Erdos61

open SimpleGraph Finset Function

variable {I V : Type*} [Fintype V]

/-- A polynomial Ramsey bound when one of the two target sizes is fixed. -/
lemma ramsey_clique (G : SimpleGraph V) (h : ℕ) (s : Finset V)
    (hs : (G.indepNum + 2) ^ h ≤ #s) : ∃ a ⊆ s, G.IsNClique h a := by
  classical
  induction h generalizing s with
  | zero => exact ⟨∅,empty_subset _,by simp [isNClique_iff]⟩
  | succ h ih =>
    let d := (G.indepNum + 2) ^ h
    have hd : 0 < d := by unfold d; positivity
    let T : Finset (Finset V) := {a ∈ s.powerset | Gᶜ.IsClique (↑a : Set V)}
    have hT : T.Nonempty := ⟨∅, by simp [T]⟩
    obtain ⟨a,ha,hmax⟩ := T.exists_max_image Finset.card hT
    have has : a ⊆ s := mem_powerset.mp (mem_filter.mp ha).1
    have hac : Gᶜ.IsClique a := (mem_filter.mp ha).2
    have hak : #a ≤ G.indepNum := (by simpa using hac : G.IsIndepSet a).card_le_indepNum
    let N (x : V) := {y ∈ s | G.Adj x y}
    have cover : s ⊆ a.biUnion (fun x => insert x (N x)) := by
      intro x hx
      by_cases hxa : x ∈ a
      · exact mem_biUnion.mpr ⟨x,hxa,mem_insert_self _ _⟩
      by_contra hn
      have hx' : insert x a ∈ T := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx has), ?_⟩
        rw [coe_insert, isClique_insert]
        refine ⟨hac,?_⟩
        intro y hy hxy
        exact ⟨hxy, fun e => hn (mem_biUnion.mpr ⟨y,hy,mem_insert_of_mem
          (mem_filter.mpr ⟨hx,e.symm⟩)⟩)⟩
      simpa [card_insert_of_notMem hxa] using hmax _ hx'
    have ex : ∃ x ∈ a, d ≤ #(N x) := by
      by_contra! hne
      have small : #s ≤ G.indepNum * d := calc
        #s ≤ ∑ x ∈ a, #(insert x (N x)) := (card_le_card cover).trans card_biUnion_le
        _ ≤ ∑ _x ∈ a, d := by
          apply sum_le_sum
          intro x hx
          exact (card_insert_le x _).trans (hne x hx)
        _ = #a * d := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hak
      rw [pow_succ, mul_comm] at hs
      have := hs.trans small
      exact (not_lt_of_ge this) (Nat.mul_lt_mul_of_pos_right (by omega) hd)
    obtain ⟨x,hx,hx'⟩ := ex
    obtain ⟨b,hb,hbc⟩ := ih (N x) hx'
    have hb' (y : V) (hy : y ∈ b) : y ∈ s ∧ G.Adj x y := mem_filter.mp (hb hy)
    have hxb : x ∉ b := fun h => (hb' _ h).2.ne rfl
    refine ⟨insert x b, insert_subset (has hx) (fun _ h => (hb' _ h).1),?_⟩
    rw [isNClique_iff, coe_insert, isClique_insert, card_insert_of_notMem hxb, hbc.card_eq]
    exact ⟨⟨hbc.isClique,fun y hy _ => (hb' y hy).2⟩,rfl⟩

variable [Fintype I] [DecidableEq I]

lemma tally_cover_add {X : Type*} [Fintype X] {p q : X → Prop}
    (h : ∀ x, p x ∨ q x) : Fintype.card X ≤ tally p + tally q := by
  classical
  rw [← Finset.card_univ, tally_card, tally_card]
  refine le_trans (card_le_card (t := univ.filter p ∪ univ.filter q) ?_) (card_union_le _ _)
  intro x _
  simpa using h x

/-- Supersaturation from a fixed-size hitting property. -/
lemma tally_of_samples (hn : 0 < Fintype.card V) (t : ℕ) (p : (I → V) → Prop)
    (h : ∀ f : Fin t ↪ V, ∃ g : I ↪ Fin t, p (f ∘ g)) :
    Fintype.card V * (Fintype.card V ^ Fintype.card I) ≤
      t ^ 2 * (Fintype.card V ^ Fintype.card I) +
      t ^ Fintype.card I * (Fintype.card V * tally p) := by
  classical
  let q := fun (f : Fin t → V) (g : I → Fin t) => Injective g ∧ p (f ∘ g)
  let m := Fintype.card I
  let n := Fintype.card V
  have hcov : ∀ f : Fin t → V, (¬Injective f) ∨ ∃ g, q f g := by
    intro f
    by_cases hf : Injective f
    · obtain ⟨g,hg⟩ := h ⟨f,hf⟩
      exact Or.inr ⟨g,g.injective,hg⟩
    · exact Or.inl hf
  have htot := (tally_cover_add hcov).trans (Nat.add_le_add_left
    (tally_union q (p := fun f => ∃ g, q f g) (fun _ e => e)) _)
  rw [Fintype.card_fun, Fintype.card_fin] at htot
  have hbad : n * tally (fun f : Fin t → V => ¬Injective f) ≤ t^2 * n^t := by
    simpa [n] using tally_noninj (p := fun f : Fin t → V => ¬Injective f) (fun _ e => e)
  have hgood : n ^ m * (∑ g, tally (fun f => q f g)) ≤ t ^ m * (n ^ t * tally p) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _g : I → Fin t, n ^ t * tally p := by
        apply sum_le_sum
        intro g _
        by_cases hg : Injective g
        · have e := tally_restrict (⟨g,hg⟩ : I ↪ Fin t) p
          simpa [q,hg,m,n] using e.le
        · simp [q,hg,tally_card]
      _ = _ := by simp [m]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n ^ t by exact pow_pos hn _)
  change n ^ t * (n * n ^ m) ≤ n ^ t * (t ^ 2 * n ^ m + t ^ m * (n * tally p))
  calc
    _ ≤ (tally (fun f : Fin t → V => ¬Injective f) + ∑ g, tally (fun f => q f g)) *
        (n * n ^ m) := Nat.mul_le_mul_right _ htot
    _ = n ^ m * (n * tally (fun f : Fin t → V => ¬Injective f)) +
        n * (n ^ m * ∑ g, tally (fun f => q f g)) := by ring
    _ ≤ n ^ m * (t ^ 2 * n ^ t) + n * (t ^ m * (n ^ t * tally p)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hbad) (Nat.mul_le_mul_left _ hgood)
    _ = _ := by ring

/-- Many (not necessarily induced) homomorphisms from an arbitrary small graph. -/
lemma red_supersaturation (hn : 0 < Fintype.card V) (H : SimpleGraph I) (G : SimpleGraph V) :
    let t := (G.indepNum + 2) ^ Fintype.card I
    Fintype.card V * (Fintype.card V ^ Fintype.card I) ≤
      t ^ 2 * (Fintype.card V ^ Fintype.card I) +
      t ^ Fintype.card I * (Fintype.card V *
        tally (fun f : I → V => ∀ i j, H.Adj i j → G.Adj (f i) (f j))) := by
  classical
  intro t
  apply tally_of_samples hn
  intro f
  have hcard : (G.indepNum + 2) ^ Fintype.card I ≤ #(univ.map f) := by
    simp [t]
  obtain ⟨b,hb,hbc⟩ := ramsey_clique G (Fintype.card I) _ hcard
  let e : I ≃ b := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hbc.card_eq])
  have helpers (i : I) : ∃ a, f a = (e i).val := by
    obtain ⟨a,_,he⟩ := mem_map.mp (hb (e i).property)
    exact ⟨a,he⟩
  choose g hg using helpers
  have hginj : Injective g := by
    intro i j hij
    apply e.injective
    exact Subtype.ext ((hg i).symm.trans ((congrArg f hij).trans (hg j)))
  refine ⟨⟨g,hginj⟩,?_⟩
  intro i j hij
  change G.Adj (f (g i)) (f (g j))
  rw [hg,hg]
  exact hbc.isClique (e i).property (e j).property
    (fun he => hij.ne (e.injective (Subtype.ext he)))

end Erdos61
