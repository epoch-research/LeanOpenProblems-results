import Submission.WedgeEmbed

/-! The cap test. A bounded old set has only a bounded number of crowded labels, because
any complete bipartite incidence between the two sides of the gate already gives a copy. -/
namespace E713.Wedge
open Gate Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X} {k : ℕ}

def sees (G : SimpleGraph X) (S : Finset X) := univ.filter fun z => ∀ x ∈ S, G.Adj x z

private theorem sees_le (free : (graph k).Free G) {S : Finset X} (hs : s k ≤ S.card) : (sees G S).card ≤ h k := by
  by_contra! big
  obtain ⟨e⟩ := (Function.Embedding.nonempty_iff_card_le (α := Small k) (β := S)).mpr (by simpa only [s,Fintype.card_coe] using hs)
  have hh : Fintype.card (Big k) ≤ h k := Fintype.card_le_of_injective (Sum.inr : Big k → Vertex k) Sum.inr_injective
  obtain ⟨f⟩ := (Function.Embedding.nonempty_iff_card_le (α := Big k) (β := sees G S)).mpr (by simpa only [Fintype.card_coe] using hh.trans big.le)
  let v : Vertex k → X := Sum.elim (fun x => (e x).val) (fun y => (f y).val)
  have adj (x y) : G.Adj (e x).val (f y).val := (mem_filter.mp (f y).prop).2 _ (e x).prop
  apply free; refine haveCopy ⟨v,?_⟩ (fun x y _ => adj x y)
  rintro (x|y) (x'|y') eq
  · exact congrArg Sum.inl (e.injective (Subtype.ext eq))
  · exact False.elim ((adj x y').ne eq)
  · exact False.elim ((adj x' y).ne eq.symm)
  · exact congrArg Sum.inr (f.injective (Subtype.ext eq))

def crowded (G : SimpleGraph X) (k : ℕ) (W : Finset X) := univ.filter (fun z => s k ≤ (nb G z ∩ W).card)

/-- A crude constant suffices; it must not depend on the size of the subdivision. -/
theorem crowded_le (free : (graph k).Free G) (W : Finset X) : (crowded G k W).card ≤ 2^W.card * h k := by
  let T := W.powersetCard (s k)
  have cov : crowded G k W ⊆ T.biUnion (sees G) := by
    intro z hz; obtain ⟨S,hs,he⟩ := exists_subset_card_eq ((mem_filter.mp hz).2)
    exact mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hs.trans inter_subset_right,he⟩,
      mem_filter.mpr ⟨mem_univ _,fun x hx => (mem_nb.mp (mem_inter.mp (hs hx)).1).symm⟩⟩
  have hT : T.card ≤ 2^W.card := (card_le_card (show T ⊆ W.powerset from fun x hx => mem_powerset.mpr (mem_powersetCard.mp hx).1)).trans_eq (card_powerset W)
  calc _ ≤ _ := (card_le_card cov).trans card_biUnion_le
       _ ≤ ∑ _ ∈ T, h k := sum_le_sum fun S hs => sees_le free (mem_powersetCard.mp hs).2.ge
       _ = _ := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ hT

private theorem cap_remain {f : Edge X} {z : X} {W : Finset X} (hz : high G (cap k) f z) (n : z ∉ crowded G k W) :
    extra k ≤ (remain G f z W).card := by
  have h₁ : ¬s k ≤ (nb G z ∩ W).card := fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩)
  have h₂ : ((nb G f.1 ∩ nb G z) ∩ W).card ≤ (nb G z ∩ W).card := card_le_card (inter_subset_inter inter_subset_right Subset.rfl)
  change s k + extra k ≤ (nb G f.1 ∩ nb G z).card at hz
  rw [remain,card_sdiff,inter_comm W]; omega

def capRows (k : ℕ) := 2*reserve k + 2^(reserve k)*h k+1

theorem cap_contradiction {a m} (free : (graph k).Free G) (A : Pool G (high G (cap k)) a m)
    (H : Rect A.F (shared G (high G (cap k))) 8 (capRows k)) : False := by
  apply free; apply embed A H.root H.inside; intro W hw
  let B := hits A.F ends W
  let E := univ.filter fun j => H.cand j ∈ B
  have he : E.card ≤ reserve k := (card_le_card_of_injOn H.cand (fun j hj => (mem_filter.mp hj).2) H.cand.injective.injOn).trans ((A.endsHit W).trans hw)
  let S (j : Fin (capRows k)) := univ.image (fun i => H.port (j,i))
  let V := W ∪ crowded G k W
  have hv : V.card ≤ reserve k + 2^(reserve k)*h k := by
    apply (card_union_le ..).trans (Nat.add_le_add hw ((crowded_le free W).trans _)); exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)
  have hm (x : X) : (univ.filter (fun j => x ∈ S j)).card ≤ 1 := by
    apply card_le_one_iff.mpr; intro i j hi hj
    obtain ⟨l,_,hl⟩ := mem_image.mp (mem_filter.mp hi).2
    obtain ⟨l',_,hl'⟩ := mem_image.mp (mem_filter.mp hj).2
    exact congrArg Prod.fst (H.port.injective (hl.trans hl'.symm))
  have hp : (hits univ S V).card ≤ V.card := (card_hits fun x _ => hm x).trans (by simp)
  obtain ⟨j,_,hj⟩ := outside (A := univ) (B := E ∪ hits univ S V) (by
    apply (card_union_le ..).trans_lt
    apply (Nat.add_le_add he (hp.trans hv)).trans_lt
    simp only [card_univ,Fintype.card_fin]; unfold capRows; omega)
  have nf : H.cand j ∉ B := fun hb => hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb⟩))
  let z : Fin 8 ↪ X := ⟨fun i => H.port (j,i),fun _ _ e => congrArg Prod.snd (H.port.injective e)⟩
  have nz (i) : z i ∉ V := fun hz => hj (mem_union_right _ (mem_hits.mpr ⟨mem_univ _,_,hz,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩))
  have nc (i) : z i ∉ crowded G k W := fun h => nz i (mem_union_right _ h)
  apply offerOfShared A (H.inside' j) (fun x hx hW => nf (mem_hits.mpr ⟨H.inside' j,x,hW,hx⟩)) z (H.valid j) (fun i hi => nz i (mem_union_left _ hi))
  · intro i; exact cap_remain (mem_ports.mp (shared_spec (H.valid j i)).2.1).2.2 (nc i)
  · intro i; exact cap_remain (mem_ports.mp (shared_spec (H.valid j i)).2.2).2.2 (nc i)

/-- Integer-scale version of the high-cap estimate. No positive lower degree is used. -/
theorem tail_scale (k d C : ℕ) (hC : 0 < C) : ∀ᶠ m : ℕ in atTop,
    ∀ {X : Type} [Fintype X] (G : SimpleGraph X), Fintype.card X ≤ m^2 → (graph k).Free G →
      (∀ x, (nb G x).card ≤ C*m) → d*tail G (cap k) < m^4 := by
  filter_upwards [subdivision (p := 8) (by decide) (capRows k) (packConst d C) C hC,eventually_ge_atTop 1] with m hrect hm X _ G hn free hd
  by_contra! big; rw [← weight_high] at big
  obtain ⟨A⟩ := sample (by omega) hC hn hd big
  obtain ⟨H⟩ := hrect A hn hd
  exact cap_contradiction free A H

end
end E713.Wedge
