import Submission.BranchHeavyPack

/-! # Reserving the two stars and the internal joints -/

noncomputable section
namespace Erdos571.Branch.HeavyAux

open Finset Function

variable {P Q E V : Type} {G : SimpleGraph V} {n a b w h M s : ℕ}

/-- With `d` jumps still to go, the terminal side is used exactly for even `d`. -/
private def bank (S U : Finset V) (d : ℕ) := if d % 2 = 0 then U else S

private def fanKeys (r : E → Q) (iq : Q ↪ Fin n) (ie : E ↪ Fin n) : FanNodes Q E w ↪ FV n w where
  toFun
    | none => .apex
    | some (.inl q) => .child (iq q)
    | some (.inr (e,z)) => .arm (iq (r e)) (ie e) z
  inj' := by
    rintro (_ | q | ⟨e,z⟩) (_ | q' | ⟨e',z'⟩) <;> simp +contextual

private structure RightStar (G : SimpleGraph V) (r : E → Q) (w : ℕ) (U : Finset V) where
  emb : FanNodes Q E w ↪ V
  spoke : ∀ q, G.Adj (emb none) (emb (some (.inl q)))
  tail : ∀ e (z : Fin w), G.Adj (emb (fanPt r e z.castSucc)) (emb (fanPt r e z.succ))
  tip : ∀ e, emb (fanPt r e (Fin.last w)) ∈ U

private theorem trimFan (r : E → Q) (iq : Q ↪ Fin n) (ie : E ↪ Fin n) {U Z : Finset V}
    (hf : HasFan G n w U Z) : ∃ R : RightStar G r w U, ∀ u, R.emb u ∉ Z := by
  obtain ⟨F,hoff,hq,ht,hu⟩ := hf
  let f := (fanKeys (w := w) r iq ie).trans F
  have he (e : E) (i : Fin (w+1)) : f (fanPt r e i) = F (tailRoute (iq (r e)) (ie e) i) := by
    cases i using Fin.cases <;> rfl
  exact ⟨⟨f, fun q => hq (iq q), fun e z => by rw [he, he]; exact ht _ _ _,
    fun e => by rw [he]; exact hu _ _⟩, fun u => hoff _⟩

private def starKeys (ip : P ↪ Fin n) : Option P ↪ FV n 0 where
  toFun
    | none => .apex
    | some p => .child (ip p)
  inj' := by rintro (_ | p) (_ | q) <;> simp

private theorem trimStar (ip : P ↪ Fin n) {U Z : Finset V} (hf : HasFan G n 0 U Z) :
    ∃ L : Option P ↪ V, (∀ x, L x ∉ Z) ∧ (∀ p, G.Adj (L none) (L (some p))) ∧ ∀ p, L (some p) ∈ U := by
  obtain ⟨F,hoff,hp,_,hu⟩ := hf
  exact ⟨(starKeys ip).trans F, fun x => hoff _, fun p => hp (ip p), fun p => hu (ip p) (ip p)⟩

variable [Fintype P] [Fintype Q] [Fintype E] [Fintype V] {S U : Finset V}

/-- Choose all joints, using disjoint pools of `S`- and `U`-vertices, both
clear of the stars and all tail vertices. The parity test is measured from
the terminal so the last joint of the coarse word is always in `U`. -/
private theorem assemble (l : E → P) (r : E → Q) (len : (a+1)*(b+1)+w = h+1)
    (R : RightStar G r w U) (L : Option P ↪ V) (Lspoke : ∀ p, G.Adj (L none) (L (some p)))
    (Lmem : ∀ p, L (some p) ∈ bank S U (a+1)) (LR : ∀ x y, L x ≠ R.emb y)
    (sj : Joint E a ↪ V) (smem : ∀ t, sj t ∈ S)
    (Ls : ∀ x t, L x ≠ sj t) (Rs : ∀ y t, R.emb y ≠ sj t)
    (su : Disjoint S U) (hU : Fintype.card (Base P Q E w) + Fintype.card (Joint E a) ≤ U.card)
    (cap : Fintype.card (Frame P Q E a w) + Fintype.card (Jump E a)*b ≤ M)
    (hr : ∀ x ∈ S, ∀ y ∈ U, Rich G (b+1) M x y) : Anchored G l r h := by
  classical
  let B : Base P Q E w ↪ V := merge L R.emb LR
  have hfree : Fintype.card (Joint E a) ≤ (U \ used B).card := by
    have H := le_card_sdiff (used B) U
    rw [card_used] at H
    change U.card - Fintype.card (Base P Q E w) ≤ _ at H
    omega
  obtain ⟨uj,hu⟩ := Embedding.exists_of_card_le_finset hfree
  have huv (t) := mem_sdiff.mp (hu (Set.mem_range_self t) : uj t ∈ U \ used B)
  have hne (t t' : Joint E a) : sj t ≠ uj t' :=
    fun he => disjoint_left.mp su (smem t) (he ▸ (huv t').1)
  let pick (t : Joint E a) := if (a-t.2.val)%2 = 0 then uj t else sj t
  have hinj : Injective pick := by
    intro t t' he
    dsimp [pick] at he
    split at he <;> split at he
    · exact uj.injective he
    · exact (hne _ _ he.symm).elim
    · exact (hne _ _ he).elim
    · exact sj.injective he
  let J : Joint E a ↪ V := ⟨pick, hinj⟩
  have BJ (x : Base P Q E w) (t : Joint E a) : B x ≠ J t := by
    change B x ≠ pick t
    dsimp [pick]; split
    · exact fun he => (huv t).2 (he ▸ mem_used B x)
    · cases x with
      | inl x => exact Ls x t
      | inr y => exact Rs y t
  let F : Frame P Q E a w ↪ V := merge B J BJ
  have side (e : E) (i : Fin (a+2)) : F (joints l r e i) ∈ bank S U (a+1-i.val) := by
    cases i using Fin.cases with
    | zero =>
      simp only [joints, segment_zero, Fin.val_zero, Nat.sub_zero]
      exact Lmem (l e)
    | succ i =>
      cases i using Fin.lastCases with
      | last =>
        change F (joints l r e (Fin.last (a+1))) ∈ bank S U (a+1-(a+1))
        simp only [joints, segment_last, Nat.sub_self, bank, Nat.zero_mod, if_true]
        exact R.tip e
      | cast t =>
        simp only [joints, segment_inside, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_add_right]
        change pick (e,t) ∈ bank S U (a-t.val)
        by_cases hp : (a-t.val)%2 = 0
        · simpa [pick, bank, hp] using (huv (e,t)).1
        · simpa [pick, bank, hp] using smem (e,t)
  apply anchoredOfFrame l r len F Lspoke R.spoke R.tail cap
  intro e t
  have hx := side e t.castSucc
  have hy := side e t.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hx hy
  have := t.isLt
  by_cases hp : (a+1-t.val)%2 = 0
  · have hp' : (a+1-(t.val+1))%2 ≠ 0 := by omega
    rw [bank, if_neg hp'] at hy
    rw [bank, if_pos hp] at hx
    exact Or.inr (hr _ hy _ hx)
  · have hp' : (a+1-(t.val+1))%2 = 0 := by omega
    rw [bank, if_pos hp'] at hy
    rw [bank, if_neg hp] at hx
    exact Or.inl (hr _ hx _ hy)

/-- Use the seed only to obtain fans. `first` may use the seed as its apex;
`second` is a proper suffix and can avoid a set containing the seed. -/
theorem fromFans (l : E → P) (r : E → Q) (len : (a+1)*(b+1)+w = h+1)
    (hnq : Fintype.card Q ≤ n) (hne : Fintype.card E ≤ n) (v : V)
    (hs : s ≤ S.card) (hv : ∀ x ∈ S, G.Adj v x) (su : Disjoint S U)
    (space : Fintype.card (Option (P ⊕ Joint E a)) ≤ s)
    (hU : Fintype.card (Base P Q E w) + Fintype.card (Joint E a) ≤ U.card)
    (cap : Fintype.card (Frame P Q E a w) + Fintype.card (Jump E a)*b ≤ M)
    (hr : ∀ x ∈ S, ∀ y ∈ U, Rich G (b+1) M x y)
    (first : ∀ p ∈ S, ∀ Z : Finset V, p ∉ Z → Z.card ≤ s+1 → HasFan G n w U Z)
    (second : ∀ p ∈ S, ∀ Z : Finset V, Z.card ≤ Fintype.card (FanNodes Q E w)+s+3 →
      HasFan G (Fintype.card P) 0 U Z) : Anchored G l r h := by
  classical
  obtain ⟨pool,hpool⟩ := Embedding.exists_of_card_le_finset (space.trans hs)
  let p := pool none
  have hp : p ∈ S := hpool (Set.mem_range_self _)
  let g : P ⊕ Joint E a ↪ V := Embedding.some.trans pool
  have hg (t) : g t ∈ S := hpool (Set.mem_range_self _)
  let sj : Joint E a ↪ V := Embedding.inr.trans g
  let Z := insert v (used g)
  have hZ : Z.card ≤ s+1 := calc
    _ ≤ (used g).card + 1 := card_insert_le ..
    _ ≤ _ := by rw [card_used]; simp only [Fintype.card_option] at space; omega
  have pZ : p ∉ Z := by
    intro hz
    rcases mem_insert.mp hz with he | hh
    · exact (hv _ hp).ne he.symm
    · obtain ⟨t,_,he⟩ := mem_map.mp hh
      have hh : some t = none := pool.injective he
      cases hh
  obtain ⟨iq : Q ↪ Fin n⟩ := Embedding.nonempty_of_card_le (α := Q) (β := Fin n) (by simpa using hnq)
  obtain ⟨ie : E ↪ Fin n⟩ := Embedding.nonempty_of_card_le (α := E) (β := Fin n) (by simpa using hne)
  obtain ⟨R,hR⟩ := trimFan r iq ie (first p hp Z pZ hZ)
  have sjZ (t : Joint E a) : sj t ∈ Z := mem_insert_of_mem (mem_used g (.inr t))
  have Rs (y t) : R.emb y ≠ sj t := fun he => hR y (he ▸ sjZ t)
  have finish (L : Option P ↪ V) (ha : ∀ x, G.Adj (L none) (L (some x)))
      (hb : ∀ x, L (some x) ∈ bank S U (a+1)) (hLR : ∀ x y, L x ≠ R.emb y)
      (hLs : ∀ x t, L x ≠ sj t) : Anchored G l r h :=
    assemble l r len R L ha hb hLR sj (fun t => hg (.inr t)) hLs Rs su hU cap hr
  by_cases even : (a+1)%2 = 0
  · -- Keep the whole trimmed terminal gadget disjoint from this second star.
    have hZ' : (Z ∪ used R.emb).card ≤ Fintype.card (FanNodes Q E w)+s+3 :=
      (card_union_le ..).trans (by rw [card_used]; omega)
    obtain ⟨L,off,spoke,tips⟩ := trimStar (Fintype.equivFin P).toEmbedding (second p hp _ hZ')
    apply finish L spoke (fun x => by simpa only [bank, if_pos even] using tips x)
    · exact fun x y he => (notMem_union.mp (off x)).2 (he ▸ mem_used R.emb y)
    · exact fun x t he => (notMem_union.mp (off x)).1 (he ▸ sjZ t)
  · -- Odd parity: `v` is the left apex; branches and S-joints have distinct labels.
    let gP : P ↪ V := Embedding.inl.trans g
    have hv' : v ∉ Set.range gP := by
      rintro ⟨x,hx⟩
      exact (hv _ (hg (.inl x))).ne hx.symm
    let L := gP.optionElim v hv'
    have LZ : ∀ x, L x ∈ Z := by
      rintro (_ | x)
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_used g (.inl x))
    apply finish L (fun x => hv _ (hg (.inl x)))
    · intro x
      rw [bank, if_neg even]
      exact hg (.inl x)
    · exact fun x y he => hR y (he ▸ LZ x)
    · rintro (_ | x) t he
      · exact (hv _ (hg (.inr t))).ne he
      · have eq : Sum.inl x = Sum.inr t := g.injective he
        cases eq

end Erdos571.Branch.HeavyAux
