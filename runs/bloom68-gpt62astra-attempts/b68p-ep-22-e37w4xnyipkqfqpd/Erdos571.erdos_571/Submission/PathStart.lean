import Submission.PathCount
/-! Greedy path generation and position color-coding. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W : Type} [Fintype W]

def simplePaths (G : SimpleGraph W) (j : ℕ) : Finset (Seq W j) := by
  classical exact univ.filter fun p => Walk G p ∧ Injective p
@[simp] theorem mem_simple {G : SimpleGraph W} {j : ℕ} {p : Seq W j} :
    p ∈ simplePaths G j ↔ Walk G p ∧ Injective p := by classical simp [simplePaths]

lemma count_simple (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ)
    (hd : ∀ w, d ≤ G.degree w) (l : ℕ) : Fintype.card W * (d-l)^l ≤ (simplePaths G l).card := by
  classical
  induction l with
  | zero =>
    simp only [pow_zero, mul_one, ← card_univ (α := W)]
    apply card_le_card_of_injOn (fun v (_ : Fin 1) => v)
    · intro v _; apply mem_simple.mpr; exact ⟨fun _ h => False.elim (by omega), fun _ _ _ => Fin.ext (by omega)⟩
    · intro v _ w _ h; exact congrFun h 0
  | succ l ih =>
    let s := simplePaths G l
    let t := simplePaths G (l+1)
    let R (p : Seq W l) (q : Seq W (l+1)) := cut 0 l q = p
    have h := card_mul_le_card_mul (s := s) (t := t) (m := d-(l+1)) (n := 1) R (by
      intro p hp
      let U := G.neighborFinset (get p l) \ univ.image p
      have hU : d-(l+1) ≤ U.card := by
        have hcard : (univ.image p).card ≤ l+1 := card_image_le.trans (by simp)
        have := card_le_card_sdiff_add_card (s := G.neighborFinset (get p l)) (t := univ.image p)
        simp only [card_neighborFinset_eq_degree] at this
        dsimp [U]; have := hd (get p l); omega
      apply hU.trans
      let f (v : W) : Seq W (l+1) := fun i => if i.val ≤ l then get p i.val else v
      have hf (v : W) {i : ℕ} (hi : i ≤ l+1) : get (f v) i = if i ≤ l then get p i else v := by simp [Seq.get, f, Nat.min_eq_left hi]
      apply card_le_card_of_injOn f
      · intro v hv; obtain ⟨had,hn⟩ := mem_sdiff.mp hv
        have hmiss (i : Fin (l+1)) : p i ≠ v := by intro he; exact hn (mem_image.mpr ⟨_,mem_univ _,he⟩)
        apply (mem_bipartiteAbove R).mpr; constructor
        · apply mem_simple.mpr; constructor
          · intro i hi; rw [hf _ (by omega), hf _ (by omega), if_pos (by omega)]
            by_cases hz : i < l
            · rw [if_pos (by omega)]; exact (mem_simple.mp hp).1 i hz
            · have : i = l := by omega
              simpa [this] using (show G.Adj (get p l) v by simpa using had)
          · intro i j he; apply Fin.ext
            by_cases hi : i.val ≤ l <;> by_cases hj : j.val ≤ l <;> simp [f,hi,hj,Seq.get] at he
            · exact congrArg (fun k : Fin (l+1) => k.val) ((mem_simple.mp hp).2 he)
            · exact (hmiss _ he).elim
            · exact (hmiss _ he.symm).elim
            · omega
        · funext i; simp [cut, hf _ (show i.val ≤ l+1 by omega), show i.val ≤ l by omega]
      · intro v _ w _ he; simpa [f] using congrFun he (Fin.last (l+1))) (by
      intro q _; apply card_le_one.mpr; intro p hp z hz
      exact ((mem_bipartiteBelow R).mp hp).2.symm.trans ((mem_bipartiteBelow R).mp hz).2)
    rw [mul_one] at h
    calc Fintype.card W * (d-(l+1))^(l+1) = (Fintype.card W * (d-(l+1))^l) * (d-(l+1)) := by ring
         _ ≤ _ := (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : d-(l+1) ≤ d-l) _)).trans ih)).trans h

lemma colored_paths (l : ℕ) (s : Finset (Seq W l)) (hs : ∀ p ∈ s, Injective p) :
    ∃ (χ : W → Fin (l+1)) (P : Finset (Seq W l)), P ⊆ s ∧ (∀ p ∈ P, ∀ i, χ (p i) = i) ∧
      s.card ≤ (l+1)^(l+1) * P.card := by
  classical
  let t : Finset (W → Fin (l+1)) := univ
  let R (p : Seq W l) (χ : W → Fin (l+1)) := ∀ i, χ (p i) = i
  obtain ⟨χ,hχ,hmax⟩ := t.exists_max_image (fun χ => (s.bipartiteBelow R χ).card) univ_nonempty
  refine ⟨χ,s.bipartiteBelow R χ, fun _ h => ((mem_bipartiteBelow R).mp h).1, fun _ h => ((mem_bipartiteBelow R).mp h).2,?_⟩
  have hcount (p) (hp : p ∈ s) : t.card ≤ (l+1)^(l+1) * (t.bipartiteAbove R p).card := by
    have hh : t.card ≤ ((t.bipartiteAbove R p) ×ˢ (univ : Finset (Fin (l+1) → Fin (l+1)))).card := by
      apply card_le_card_of_injOn (fun f => (Function.extend p id f, f ∘ p))
      · intro f _; exact mem_product.mpr ⟨(mem_bipartiteAbove R).mpr ⟨mem_univ _,(hs p hp).extend_apply id f⟩,mem_univ _⟩
      · intro f _ g _ hh; funext w
        by_cases he : ∃ i, p i = w
        · obtain ⟨i,rfl⟩ := he; exact congrFun (congrArg Prod.snd hh) i
        · simpa [extend_apply' _ _ _ he] using congrFun (congrArg Prod.fst hh) w
    simpa [card_product, Nat.mul_comm] using hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t.card from card_pos.mpr univ_nonempty)
  calc t.card * s.card = ∑ _p ∈ s, t.card := by simp [Nat.mul_comm]
       _ ≤ ∑ p ∈ s, (l+1)^(l+1) * (t.bipartiteAbove R p).card := sum_le_sum hcount
       _ = (l+1)^(l+1) * ∑ z ∈ t, (s.bipartiteBelow R z).card := by rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
       _ ≤ (l+1)^(l+1) * (t.card * (s.bipartiteBelow R χ).card) := by gcongr; simpa using sum_le_sum hmax
       _ = _ := by ring
end
end E571.Route
