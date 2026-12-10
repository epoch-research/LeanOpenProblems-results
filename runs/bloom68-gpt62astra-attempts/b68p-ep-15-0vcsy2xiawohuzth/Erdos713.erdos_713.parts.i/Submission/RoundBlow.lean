import Submission.RoundClasses

/-! # Statistics of the full-block subgraph

All missing seats and missing edges are counted on the original label set.
For base excess it suffices to use one fixed clone for each endpoint, but
all four clones for each witness.
-/
namespace E713.Round
open Finset SimpleGraph Capture Normalize Function
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V]

lemma count_arcs (G : SimpleGraph V) : ((arcs G).card : ℝ) = 2 * ec G := by
  simpa using arcs_one G

lemma degree_blow (B : SimpleGraph I) (a : I × Fin 4) : (blow B).degree a = 4 * B.degree a.1 := by
  have sets : N (blow B) a = N B a.1 ×ˢ univ := by ext; simp [blow]
  change (N (blow B) a).card = _
  rw [sets,card_product,card_univ,Fintype.card_fin,card_neighborFinset_eq_degree,Nat.mul_comm]

lemma ec_blow (B : SimpleGraph I) : ec (blow B) = 16*ec B := by
  have cnt := sum_deg (blow B)
  simp only [Fintype.sum_prod_type,degree_blow,Nat.cast_mul,Nat.cast_ofNat] at cnt
  change (∑ i : I, ∑ _k : Fin 4, (4:ℝ)*(B.degree i : ℝ)) = _ at cnt
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat, ← mul_sum,sum_deg] at cnt
  linarith only [cnt]

lemma sum_inj_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (hf : Injective f) (g : β → ℕ) :
    (∑ x, g (f x)) ≤ ∑ y, g y := by
  rw [← sum_image (f := g) (s := univ) hf.injOn]; exact sum_le_sum_of_subset (subset_univ _)

theorem base_excess {B : SimpleGraph I} {G : SimpleGraph V} (f : (I × Fin 4) ↪ V)
    (map : ∀ ⦃a b⦄, (blow B).Adj a b → G.Adj (f a) (f b)) : excess B 1 ≤ tailMass G 4 := by
  let t (i : I) := f (i,0)
  have ti : Injective t := fun i j h => congrArg Prod.fst (f.injective (a₁ := (i,0)) (a₂ := (j,0)) h)
  let cost (x y : V) := if 4 < cg G x y then cg G x y else 0
  have copies (i j : I) : cg B i j * 4 ≤ cg G (t i) (t j) := by
    have sub : ((common B i j ×ˢ (univ : Finset (Fin 4))).image f) ⊆ common G (t i) (t j) := by
      intro v hv; obtain ⟨⟨k,l⟩,h,rfl⟩ := mem_image.mp hv
      obtain ⟨ik,jk⟩ := memCommon.mp (mem_product.mp h).1
      exact memCommon.mpr ⟨map (a := (i,0)) (b := (k,l)) ik,map (a := (j,0)) (b := (k,l)) jk⟩
    simpa only [card_image_of_injective _ f.injective,card_product,card_univ,Fintype.card_fin,common_card]
      using card_le_card sub
  have pay (i j : I) : (if i = j then 0 else cg B i j - 1) ≤ cost (t i) (t j) := by
    have h := copies i j
    dsimp only [cost]; split_ifs <;> omega
  unfold excess tailMass
  calc _ ≤ ∑ i, ∑ j, cost (t i) (t j) := sum_le_sum fun i _ => sum_le_sum fun j _ => pay i j
       _ ≤ ∑ i, ∑ y, cost (t i) y := sum_le_sum fun i _ => sum_inj_le t ti (cost (t i))
       _ ≤ _ := sum_inj_le t ti fun x => ∑ y, cost x y

/-- A copy covers all but `S` directed flags. This controls both the edge
loss and, by the degree deviation, the number of unused labels. -/
theorem copy_stats {B : SimpleGraph I} {G : SimpleGraph V} (f : (I × Fin 4) ↪ V)
    (map : ∀ ⦃a b⦄, (blow B).Adj a b → G.Adj (f a) (f b)) (S : Finset (V × V))
    (cover : arcs G ⊆ S ∪ (arcs (blow B)).image (Prod.map f f)) :
    4 * Fintype.card I ≤ Fintype.card V ∧
    rt V * ((Fintype.card V : ℝ) - 4*(Fintype.card I : ℝ)) ≤ S.card + dev G ∧
    16*ec B ≤ ec G ∧ ec G ≤ 16*ec B + S.card := by
  let U := univ.image f
  have uc : U.card = 4 * Fintype.card I := by
    simp only [U,card_image_of_injective _ f.injective,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]
  have size : 4 * Fintype.card I ≤ Fintype.card V := uc ▸ U.card_le_univ
  let T := (arcs (blow B)).image (Prod.map f f)
  have tc : T.card = (arcs (blow B)).card := card_image_of_injective _ (f.injective.prodMap f.injective)
  have tr : (T.card : ℝ) = 32*ec B := by rw [tc,count_arcs,ec_blow]; ring
  have sub : T ⊆ arcs G := by
    intro a ha; obtain ⟨b,hb,rfl⟩ := mem_image.mp ha; exact mem_arcs.mpr (map (mem_arcs.mp hb))
  have lo : (T.card : ℝ) ≤ (arcs G).card := Nat.cast_le.mpr (card_le_card sub)
  have hi : ((arcs G).card : ℝ) ≤ S.card + (T.card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans (card_union_le S T)
  rw [tr,count_arcs] at lo; rw [tr,count_arcs] at hi
  refine ⟨size,?_,by linarith only [lo],by linarith only [hi,Nat.cast_nonneg (α := ℝ) S.card]⟩
  let M := Uᶜ
  let lost := (arcs G).filter fun a => a.1 ∈ M
  have lost_sub : lost ⊆ S := by
    rintro a ha; obtain ⟨ea,ma⟩ := mem_filter.mp ha
    rcases mem_union.mp (cover ea) with ok | inT
    · exact ok
    obtain ⟨b,_,rfl⟩ := mem_image.mp inT
    exact (mem_compl.mp ma (mem_image_of_mem f (mem_univ b.1))).elim
  have degsum : (∑ v ∈ M, (G.degree v : ℝ)) = (lost.card : ℝ) := by
    have h := arcs_src G (fun v => if v ∈ M then (1:ℝ) else 0)
    rw [sum_boole] at h
    simpa only [lost,mul_ite,mul_one,mul_zero, ← sum_filter,filter_mem_eq_inter,univ_inter] using h.symm
  have ms : (M.card : ℝ) = (Fintype.card V : ℝ) - 4*(Fintype.card I : ℝ) := by
    dsimp only [M]; rw [card_compl,uc,Nat.cast_sub size,Nat.cast_mul,Nat.cast_ofNat]
  rw [← ms]
  calc rt V * (M.card : ℝ) = ∑ _v ∈ M, rt V := by simp [mul_comm]
       _ ≤ ∑ v ∈ M, ((G.degree v : ℝ) + |(G.degree v : ℝ) - 2*rt V|) := by
         apply sum_le_sum; intro v _
         linarith only [neg_le_abs ((G.degree v : ℝ) - 2*rt V),Real.sqrt_nonneg (Fintype.card V : ℝ)]
       _ ≤ _ := by
         rw [sum_add_distrib,degsum]
         exact add_le_add (Nat.cast_le.mpr (card_le_card lost_sub))
           (sum_le_sum_of_subset_of_nonneg (subset_univ M) fun _ _ _ => abs_nonneg _)

/-- Reflect after taking full blocks. Keep all base labels, including any
that become isolated. The linear deletion cost is stated on the host scale. -/
theorem finite_seed {V : Type} [Fintype V] {G : SimpleGraph V} (L : Layout G) (hR : ReflectionBound) (free : H.Free G) :
    ∃ (m : ℕ) (B : SimpleGraph (Fin m)), F.Free B ∧ 4*m ≤ Fintype.card V ∧
      rt V * ((Fintype.card V : ℝ) - 4*(m:ℝ)) ≤ (unsafeFlags L).card + dev G ∧
      16*ec B ≤ ec G ∧ ec G ≤ 16*ec B + (unsafeFlags L).card + 160000*(Fintype.card V : ℝ) ∧
      excess B 1 ≤ tailMass G 4 := by
  obtain ⟨m,A,f,map,cover⟩ := packing L
  obtain ⟨size,miss,lo,hi⟩ := copy_stats (B := A) f map _ cover
  simp only [Fintype.card_fin] at size miss
  let copy : (blow A).Copy G := ⟨⟨f,fun {_ _} h => map h⟩,f.injective⟩
  obtain ⟨B,sub,ff,loss⟩ := hR A (fun ⟨g⟩ => free ⟨copy.comp g⟩)
  simp only [Fintype.card_fin] at loss
  have mono : ec B ≤ ec A := Nat.cast_le.mpr (card_le_card (edgeFinset_mono sub))
  have nm : (m:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (by omega)
  exact ⟨m,B,ff,size,miss,by linarith only [mono,lo],by linarith only [hi,loss,nm],
    base_excess (B := B) f (fun {a b} h => map (a := a) (b := b) (sub h))⟩

end
end E713.Round
