import Submission.ThinFramesLedger

/-! # The uniform partition by unordered thin class pairs

`Region.thin` is a union over *ordered* pairs and hence can count a layer
twice. For the price upper bound the union bound is enough. For the edge
ledger, group by `Sym2.map g.part` instead: both orders give the very same
label and each clean thin edge occurs with multiplicity exactly one.
-/

namespace EG184
namespace Region

theorem pairLayer_card_le (g : Region) (U V : Finset ℕ) :
    (g.pairLayer U V).card ≤ g.m^2 / g.p^48 := by
  classical
  unfold pairLayer; split
  · exact ‹_ ∧ _›.2
  · simp

/-- The count is for *all* thin edges, including those meeting the bad set. -/
theorem thin_card_le (g : Region) : g.thin.card ≤ g.m^2 / g.p^34 := by
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  let t := g.m^2 / g.p^48
  have H : g.thin.card ≤ g.us.card * (g.us.card * t) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun U _ =>
      Finset.card_biUnion_le_card_mul _ _ _ fun V _ => g.pairLayer_card_le U V
  apply (Nat.le_div_iff_mul_le (pow_pos hp0 34)).mpr
  calc
    _ ≤ (g.us.card * (g.us.card * t)) * g.p^34 := Nat.mul_le_mul_right _ H
    _ ≤ (g.p^7 * (g.p^7 * t)) * g.p^34 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul g.cls.class_count (Nat.mul_le_mul_right _ g.cls.class_count))
    _ = t * g.p^48 := by ring
    _ ≤ _ := Nat.div_mul_le_self ..

theorem thinClean_card_le (g : Region) : g.thinClean.card ≤ g.m^2 / g.p^34 :=
  (Finset.card_le_card Finset.inter_subset_right).trans g.thin_card_le

end Region
namespace ThinFrames
noncomputable section

variable (g : Region)

abbrev tag (e : Edge) : Sym2 (Finset ℕ) := e.map g.part

def labels := g.thinClean.image (tag g)

def block (z : Sym2 (Finset ℕ)) := g.thinClean.filter fun e => tag g e = z

private theorem crosses_of_between {U V : Finset ℕ} (hd : Disjoint U V) {e : Edge}
    (he : e ∈ between g.F U V) : Crosses U V e := by
  obtain ⟨_, ⟨x,hx,hxe⟩, ⟨y,hy,hye⟩⟩ := Finset.mem_filter.mp he
  exact ⟨x,hx,y,hy,(Sym2.mem_and_mem_iff (Finset.disjoint_iff_ne.mp hd x hx y hy)).mp ⟨hxe,hye⟩⟩

private theorem tag_of_crosses {U V : Finset ℕ} (hu : U ∈ g.us) (hv : V ∈ g.us) {e : Edge}
    (hc : Crosses U V e) : tag g e = s(U,V) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := hc
  change s(g.part x,g.part y) = _; rw [g.part_eq hu hx, g.part_eq hv hy]

private theorem witness {e : Edge} (ht : e ∈ g.thin) :
    ∃ U ∈ g.us, ∃ V ∈ g.us, U ≠ V ∧ (between g.F U V).card ≤ g.m^2 / g.p^48 ∧ Crosses U V e := by
  obtain ⟨U,hu,h⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨V,hv,he⟩ := Finset.mem_biUnion.mp h
  unfold Region.pairLayer at he; split at he
  · rename_i hUV
    exact ⟨U, hu, V, hv, hUV.1, hUV.2, crosses_of_between g (g.cls.pairwiseDisjoint hu hv hUV.1) he⟩
  · simp at he

/-- Every occupied label is a thin pair of distinct classes. -/
theorem label_spec {z : Sym2 (Finset ℕ)} (hz : z ∈ labels g) :
    ∃ U ∈ g.us, ∃ V ∈ g.us, U ≠ V ∧ (between g.F U V).card ≤ g.m^2 / g.p^48 ∧ z = s(U,V) := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨U,hu,V,hv,hn,hc,he⟩ := witness g (Finset.mem_inter.mp he).2
  exact ⟨U,hu,V,hv,hn,hc,tag_of_crosses g hu hv he⟩

theorem block_crosses {U V : Finset ℕ} {e : Edge} (he : e ∈ block g s(U,V)) : Crosses U V e := by
  obtain ⟨ht,htag⟩ := Finset.mem_filter.mp he
  obtain ⟨A,ha,B,hb,_,_,hc⟩ := witness g (Finset.mem_inter.mp ht).2
  have eq := (tag_of_crosses g ha hb hc).symm.trans htag
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hc
  · obtain ⟨x,hx,y,hy,hxy⟩ := hc; exact ⟨y,hy,x,hx,hxy.trans Sym2.eq_swap⟩

/-- The fiber is the *whole* clean graph between the two classes, not a
chosen subgraph. The other orientation produces exactly the same fiber. -/
theorem block_eq {U V : Finset ℕ} (hu : U ∈ g.us) (hv : V ∈ g.us) (hn : U ≠ V)
    (hc : (between g.F U V).card ≤ g.m^2 / g.p^48) :
    block g s(U,V) = g.offBad ∩ between g.F U V := by
  classical
  have layer : g.pairLayer U V = between g.F U V := if_pos ⟨hn,hc⟩
  ext e; constructor
  · intro he
    have hcl := (Finset.mem_inter.mp (Finset.mem_filter.mp he).1).1
    obtain ⟨x,hx,y,hy,rfl⟩ := block_crosses g he
    exact Finset.mem_inter.mpr ⟨hcl, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcl).1,
      ⟨x,hx,Sym2.mem_mk_left ..⟩, ⟨y,hy,Sym2.mem_mk_right ..⟩⟩⟩
  · intro he
    obtain ⟨hcl,hb⟩ := Finset.mem_inter.mp he
    have hthin : e ∈ g.thin := Finset.mem_biUnion.mpr ⟨U,hu,Finset.mem_biUnion.mpr ⟨V,hv,layer ▸ hb⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hcl,hthin⟩,
      tag_of_crosses g hu hv (crosses_of_between g (g.cls.pairwiseDisjoint hu hv hn) hb)⟩

theorem blocks_disjoint : (labels g : Set (Sym2 (Finset ℕ))).PairwiseDisjoint (block g) := by
  intro z _ z' _ hn
  exact Finset.disjoint_left.mpr fun e he he' =>
    hn ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)

theorem block_partition : (∑ z ∈ labels g, (block g z).val) = g.thinClean.val := by
  have hm (e : Edge) (he : e ∈ g.thinClean) : tag g e ∈ labels g := Finset.mem_image_of_mem _ he
  simp only [block, ← Finset.sum_multiset_singleton, Finset.sum_fiberwise_of_maps_to hm]

theorem labels_card_le : (labels g).card ≤ g.us.card^2 := by
  let mk (p : Finset ℕ × Finset ℕ) := s(p.1,p.2)
  have sub : labels g ⊆ (g.us ×ˢ g.us).image mk := by
    intro z hz; obtain ⟨U,hu,V,hv,_,_,rfl⟩ := label_spec g hz
    exact Finset.mem_image.mpr ⟨(U,V),Finset.mem_product.mpr ⟨hu,hv⟩,rfl⟩
  exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans_eq
    ((Finset.card_product ..).trans (pow_two _).symm)

end
end ThinFrames
end EG184
