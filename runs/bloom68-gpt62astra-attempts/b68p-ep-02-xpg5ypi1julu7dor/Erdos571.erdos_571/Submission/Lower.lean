import Submission.LowerStrands

/-! The finite-field lower construction for disjoint private strands. -/
namespace E571
open Finset SimpleGraph
namespace Lower

/-- A scalar width bound on each coordinate gives a bound on the total number
of distinct tagged vertices, allowing for both sides of the host. -/
theorem tag_count {B R : Type} [Fintype B] [DecidableEq R] {t D : ℕ}
    (f : Fin t ↪ Bool × (B → R))
    (h : ∀ m, (univ.image (fun i ↦ (f i).2 m)).card ≤ D) : t ≤ 2 * D^(Fintype.card B) := by
  classical
  let U m := univ.image (fun i ↦ (f i).2 m)
  calc
    t = (univ : Finset (Fin t)).card := by simp
    _ ≤ ((univ : Finset Bool) ×ˢ Fintype.piFinset U).card := by
      apply card_le_card_of_injOn f _ f.injective.injOn
      exact fun i _ ↦ mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr
        (fun _ ↦ mem_image_of_mem _ (mem_univ i))⟩
    _ = 2 * ∏ m, (U m).card := by simp
    _ ≤ 2 * ∏ _ : B, D := Nat.mul_le_mul_left _ (prod_le_prod' fun i _ ↦ h i)
    _ = _ := by simp

end Lower
open Lower

open scoped Classical in
/-- For fixed strand counts, the same integer coefficient vector works at
every sufficiently large prime and simultaneously excludes every diagram with
sufficiently many private strands. -/
theorem lower_host (r a b : ℕ) (ha : 0<a) (hab : a ≤ b) :
    ∃ t P : ℕ, 0<t ∧ ∀ p : ℕ, P ≤ p → Nat.Prime p →
      ∃ G : SimpleGraph (Fin (2*p^b)), G.edgeFinset.card = p^(2*b-a) ∧
        ∀ F : Pattern, Nonempty (Strands F t r a b) → ¬ Models F G := by
  classical
  let q := b-a
  have hqa : q+a = b := Nat.sub_add_cancel hab
  let s := r*b+2
  let H := Fintype.card (Input q a) * (s*b)^2
  have hlt : Fintype.card (Vars (Nodes r s a) q a H (s*b)) < Fintype.card (Coef a H (s*b)) + s := calc
    _ = Fintype.card (Coef a H (s*b)) + r*b + 1 := by
      simp only [Vars, Nodes, Slot, Coef, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hqa]
      ring
    _ < _ := by dsimp [s]; omega
  obtain ⟨u,D,P,hu⟩ := uniform_width (Nodes r s a) q a H (s*b) s hlt (le_refl _)
  refine ⟨2*D^b+1,P,Nat.zero_lt_succ _,?_⟩
  intro p hp hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  let c (j : Coef a H (s*b)) := (u j : ZMod p)
  let G := fieldGraph q c
  have hc : Fintype.card (Vertex q a (ZMod p)) = 2*p^b := by simp [Vertex, Slot, hqa, ZMod.card]
  let v := Fintype.equivFinOfCardEq hc
  let iso := SimpleGraph.Iso.map v G
  refine ⟨G.map v, ?_, ?_⟩
  · trans (fieldGraph q c).edgeFinset.card
    · convert! iso.card_edgeFinset_eq.symm using 3
    · rw [card_fieldGraph, ZMod.card]
      congr 1
      dsimp [q]
      omega
  · intro F ⟨S⟩ ⟨f,hf⟩
    let g := f.trans iso.symm.toEquiv.toEmbedding
    have hg : ∀ i, (fieldGraph q c).Adj (g (F.src i)) (g (F.dst i)) :=
      fun i ↦ iso.symm.toHom.map_adj (hf i)
    let priv : Fin a := ⟨0,ha⟩
    have ht := tag_count (tagVertex S g priv) (D := D) (fun m ↦
      hu p hp _ (image_feasible c S g hg priv m))
    simp only [Slot, Fintype.card_sum, Fintype.card_fin, hqa] at ht
    omega

end E571
