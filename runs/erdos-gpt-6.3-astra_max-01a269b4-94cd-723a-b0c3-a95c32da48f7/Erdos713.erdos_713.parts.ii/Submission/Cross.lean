import Submission.Tile

/-!
## Asymmetric parts on a cut

Place two oppositely oriented copies of a biclique in a single auxiliary graph.
Only its middle edge needs to be reversible. The star exponent depends on the
smaller class alone, even when the larger class must be used on both sides.
-/

open SimpleGraph Finset

namespace Erdos713

namespace Cross

abbrev L (s t : ℕ) := Fin s ⊕ Fin t
variable {s t : ℕ}

def high : L s t → Prop
  | .inl _ => True
  | .inr _ => False

def opposite : L s t ⊕ L s t → L s t ⊕ L s t → Prop
  | .inl a, .inr b => high a ∨ high b
  | .inr b, .inl a => high a ∨ high b
  | _, _ => False

def graph (s t : ℕ) : SimpleGraph (L s t ⊕ L s t) where
  Adj := opposite
  symm := by constructor; rintro (a|a) (b|b) h <;> exact h
  loopless := by constructor; rintro (a|a) <;> exact id

lemma reverse (i : Fin s) : ∃ f : (graph s t).Copy (graph s t),
    f (.inl (.inl i)) = .inr (.inl i) ∧ f (.inr (.inl i)) = .inl (.inl i) := by
  refine ⟨⟨⟨Sum.swap,?_⟩,(Equiv.sumComm _ _).injective⟩,rfl,rfl⟩
  rintro (a|a) (b|b) h <;> simp [graph,opposite,or_comm] at h ⊢ <;> exact h

lemma send (i : Fin s) (j : Fin t) :
    ∃ f : (completeBipartiteGraph (Fin s) (Fin t)).Copy (graph s t),
    f (.inl i) = .inl (.inl i) ∧ f (.inr j) = .inr (.inl i) := by
  let e := Equiv.swap (.inr j : L s t) (.inl i)
  let g : L s t → L s t ⊕ L s t := Sum.elim (fun x => .inl (.inl x))
    (fun y => .inr (e (.inr y)))
  have hg : Function.Injective g := by
    rintro (a|a) (b|b) h <;> simp [g] at h ⊢ <;> exact h
  refine ⟨⟨⟨g,?_⟩,hg⟩,rfl,by change Sum.inr (e (.inr j)) = (Sum.inr (.inl i) : L s t ⊕ L s t); simp [e]⟩
  rintro (a|a) (b|b) h <;> simp [g,graph,opposite,high] at h ⊢

lemma pointed {p q : L s t} (h : (completeBipartiteGraph (Fin s) (Fin t)).Adj p q) :
    ∃ f : (completeBipartiteGraph (Fin s) (Fin t)).Copy (graph s t),
    ∃ g : (graph s t).Copy (graph s t), g (f p) = f q ∧ g (f q) = f p := by
  rcases p with i|j <;> rcases q with k|l
  · simp at h
  · obtain ⟨f,hi,hl⟩ := send i l
    refine ⟨f,?_⟩
    rw [hi,hl]; exact reverse _
  · obtain ⟨f,hk,hj⟩ := send k j
    obtain ⟨g,a,b⟩ := reverse (t := t) k
    refine ⟨f,g,?_⟩
    rw [hj,hk]; exact ⟨b,a⟩
  · simp at h

lemma embed {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : Rich G s (2*(s+t))) : graph s t ⊑ G := by
  classical
  obtain ⟨U,W,hU,hW,hw,hr⟩ := h
  obtain ⟨a⟩ : Nonempty (L s t ↪ ↥W) :=
    Function.Embedding.nonempty_of_card_le (by simp [L]; omega)
  obtain ⟨b⟩ : Nonempty (Fin s ↪ ↥U) :=
    Function.Embedding.nonempty_of_card_le (by simp [hU])
  let l : L s t → V := fun i => a i
  have hl : Function.Injective l := Subtype.val_injective.comp a.injective
  have lw (i) : l i ∈ W := (a i).property
  have lu (i) : l i ∉ U := fun hi => (mem_cn.mp (hW (lw i)) _ hi).ne rfl
  let S := univ.image (fun i : Fin s => l (.inl i))
  have hs : (2*(s+t)) ≤ (cn G S).card := by
    refine hr S ?_ (card_image_le.trans (by simp))
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact lw _
  let D := univ.image l ∪ U
  have hd : D.card ≤ s+t+s := (card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans (by simp [L])) hU.le)
  obtain ⟨c⟩ : Nonempty (Fin t ↪ ↥(cn G S \ D)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,Fintype.card_coe]
    exact le_trans (by omega) (le_card_sdiff _ _)
  have hc (i) := mem_sdiff.mp (c i).property
  have lb (i j) : l i ≠ (b j).val := fun e => lu i (e.symm ▸ (b j).property)
  have lc (i j) : l i ≠ (c j).val := fun e => (hc j).2
    (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,e⟩))
  have bc (i j) : (b i).val ≠ (c j).val := fun e => (hc j).2
    (mem_union_right _ (e ▸ (b i).property))
  let r : L s t → V := Sum.elim (fun i => b i) (fun j => c j)
  have hr' : Function.Injective r := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (b.injective (Subtype.ext e))
    · exact (bc i j e).elim
    · exact (bc j i e.symm).elim
    · exact congrArg Sum.inr (c.injective (Subtype.ext e))
  have lr (i j) : l i ≠ r j := by cases j; exact lb i _; exact lc i _
  have hf : Function.Injective (Sum.elim l r) := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (hl e)
    · exact (lr i j e).elim
    · exact (lr j i e.symm).elim
    · exact congrArg Sum.inr (hr' e)
  have adj (i j) (he : high i ∨ high j) : G.Adj (l i) (r j) := by
    rcases j with j|j
    · exact mem_cn.mp (hW (lw i)) _ (b j).property
    rcases i with i|i
    · exact (mem_cn.mp (hc j).1 _ (mem_image_of_mem _ (mem_univ i))).symm
    · simp [high] at he
  refine ⟨⟨⟨_,?_⟩,hf⟩⟩
  rintro (i|i) (j|j) he
  · exact False.elim he
  · exact adj i j he
  · exact (adj j i he).symm
  · exact False.elim he

private lemma power_bound {q : ℕ} {U : Type} (P : SimpleGraph U) (hs : 0 < s)
    (hh : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Rich G s q → P ⊑ G) (n : ℕ) :
    extremalNumber n P ^ s ≤ ((2*s)^s + 2^s*s.factorial*(q+s+s*q^s)) * n^(s-1+s) := by
  rcases Nat.eq_zero_or_pos (extremalNumber n P) with hk|hk
  · rw [hk, zero_pow hs.ne']; exact Nat.zero_le _
  have hlt : extremalNumber n P - 1 <
      extremalNumber (Fintype.card (Fin n)) P := by rw [Fintype.card_fin]; omega
  obtain ⟨G, _, hG, hsize⟩ := (lt_extremalNumber_iff _ _).mp hlt
  have hbound := star_power_of_count G hs (stars_of_not_rich (q := q) G fun hr => hG (hh G hr))
  rw [Fintype.card_fin] at hbound
  exact (Nat.pow_le_pow_left (show extremalNumber n P ≤ G.edgeFinset.card by omega) s).trans hbound

private lemma contradiction_exp {α : ℝ} (hs : 0 < s) (ha : 2*(s:ℝ)-1 < α*s)
    (hu : α*s ≤ ((s-1+s : ℕ) : ℝ)) : False := by
  rw [Nat.cast_add,Nat.cast_sub hs,Nat.cast_one] at hu
  linarith

private lemma thin_mono {U : Type} {P : SimpleGraph U} {α : ℝ} {C : ℕ}
    (hs : 0 < s) (ha : 2*(s:ℝ)-1 < α*s)
    (hu : ∀ n : ℕ, extremalNumber n P ^ s ≤ C * n^(s-1+s)) : Thin P α := by
  by_contra h
  exact contradiction_exp hs ha (exponent_of_thick h hs (fun n _ => hu n))

private lemma aux {U : Type} {P : SimpleGraph U} {α : ℝ} {q : ℕ}
    (hh : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Rich G s q → P ⊑ G)
    (hs : 0 < s) (ha : 2*(s:ℝ)-1 < α*s) : Thin P α := by
  exact thin_mono hs ha (power_bound P hs hh)

lemma thin {α : ℝ} (hs : 0 < s) (ha : 2*(s:ℝ)-1 < α*s) : Thin (graph s t) α :=
  aux (q := 2*(s+t)) (fun _ => embed) hs ha

end Cross

/-- An arm fitting in a (possibly very unbalanced) biclique imposes a
rational upper bound on the exponent of a critical graph. -/
theorem Critical.arm_exponent {W : Type*} [Fintype W] {H : SimpleGraph W}
    {x y : W} {A : Set W} {α : ℝ} {s t : ℕ}
    (hH : Critical H α) (hα : 1 < α) (hA : Arm H x y A)
    (hxy : H.Adj x y ∨ x = y) (hs : 0 < s) (ht : 0 < t)
    (h : tile H A x y ⊑ completeBipartiteGraph (Fin s) (Fin t)) : α*s ≤ 2*(s:ℝ)-1 := by
  classical
  by_contra! ha
  let K := completeBipartiteGraph (Fin s) (Fin t)
  obtain ⟨f⟩ := h
  let X : ↥(A ∪ {x,y}) := ⟨x,by simp⟩
  let Y : ↥(A ∪ {x,y}) := ⟨y,by simp⟩
  obtain ⟨q,he,hq⟩ : ∃ q, K.Adj (f X) q ∧ (x ≠ y → f Y = q) := by
    by_cases e : x = y
    · cases f X with
      | inl _ => exact ⟨.inr ⟨0,ht⟩,by simp [K],fun g => (g e).elim⟩
      | inr _ => exact ⟨.inl ⟨0,hs⟩,by simp [K],fun g => (g e).elim⟩
    · exact ⟨f Y,f.toHom.map_adj (induce_adj.mpr (hxy.resolve_right e)),fun _ => rfl⟩
  obtain ⟨g,hg⟩ := Cross.pointed he
  refine hH.no_tile_at hα hA hxy (Cross.thin hs ha) (g.comp f) ?_ ?_ (g.toHom.map_adj he) hg
  · exact fun _ e => congrArg (fun i => g (f i)) (Subtype.ext e)
  · exact fun h _ e => congrArg g ((congrArg f (show _ = Y from Subtype.ext e)).trans (hq h))

end Erdos713
