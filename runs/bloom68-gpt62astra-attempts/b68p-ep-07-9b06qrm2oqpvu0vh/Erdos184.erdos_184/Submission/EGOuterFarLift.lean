import Submission.EGOuterFarBlocks
import Submission.EGOuterFarPaths

/-! # Real cycles on disjoint far two-paths

Orient the two-paths as selected by `port_cycle`. Each block is a start,
its center, its finish and its outgoing hub. A terminal spends just one
spoke and is incident to a removed base edge. Distinct blocks remove
distinct base edges, giving a rounding-free lower bound on progress.
-/
namespace EG.Outer.Far
open Thin Finset Function
variable {V : Type*} [DecidableEq V]

theorem lift_paths {P : Finset (Path V)} {F J : Edges V} {X Y S B : Finset V}
    (fam : Family P F X Y) (hX : X ⊆ S) (hY : Y ⊆ S) (hXY : Disjoint X Y) (hd : Disjoint S B)
    {sgn : Path V → Bool} (c : PortCycle P B (fun p e ↦ nbr J B (endpoint p.2 e)) sgn)
    (hne : c.paths ≠ []) : ∃ G ⊆ F, ∃ H ⊆ J, Pack (G∪H) 1 ∧
      (∀ v ∈ S, (nbr H B v).card ≤ (nbr G S v).card) ∧ c.paths.length ≤ G.card := by
  classical
  let n := c.paths.length
  let p := fun i : Fin n ↦ c.paths.get i
  let h := fun i : Fin n ↦ c.hubs[i.val]'(c.length_eq ▸ i.isLt)
  let x := fun i ↦ endpoint (p i).2 (sgn (p i))
  let z := fun i ↦ (p i).1
  let y := fun i ↦ endpoint (p i).2 (!(sgn (p i)))
  let a := finRotate n
  have hpi (i : Fin n) := c.paths_mem (p i) (List.get_mem ..)
  have hxm (i : Fin n) : x i ∈ Y := fam.end_mem _ (hpi i) _
  have hzm (i : Fin n) : z i ∈ X := fam.center_mem _ (hpi i)
  have hym (i : Fin n) : y i ∈ Y := fam.end_mem _ (hpi i) _
  have hhm (i : Fin n) : h i ∈ B := c.hubs_mem _ (List.getElem_mem ..)
  have hj (i : Fin n) : s(y i,h i) ∈ J ∧ s(x (a i),h i) ∈ J := by
    have atHub := c.join_at i.val i.isLt
    simpa only [a,x,y,h,p,List.get_eq_getElem,rot_val] using
      And.intro (mem_nbr.mp atHub.1).2 (mem_nbr.mp atHub.2).2
  have eq (i j : Fin n) (b d : Bool) (hh : endpoint (p i).2 b = endpoint (p j).2 d) : i=j ∧ b=d := by
    obtain ⟨hp,he⟩ := fam.ends _ (hpi i) _ (hpi j) _ _ hh
    exact ⟨c.paths_nodup.get_inj_iff.mp hp,he⟩
  have xinj {i j : Fin n} (hh : x i = x j) : i=j := (eq _ _ _ _ hh).1
  have yinj {i j : Fin n} (hh : y i = y j) : i=j := (eq _ _ _ _ hh).1
  have zinj {i j : Fin n} (hh : z i = z j) : i=j :=
    c.paths_nodup.get_inj_iff.mp (fam.centers _ (hpi i) _ (hpi j) hh)
  have hinj {i j : Fin n} (hh : h i = h j) : i=j := Fin.ext (c.hubs_nodup.getElem_inj_iff.mp hh)
  have xy (i j : Fin n) : x i ≠ y j := by
    intro hh; obtain ⟨rfl,hh⟩ := eq _ _ _ _ hh; cases ho : sgn (p i) <;> simp [ho] at hh
  have zx (i j : Fin n) : z i ≠ x j := fun he ↦ disjoint_left.mp hXY (hzm i) (he ▸ hxm j)
  have zy (i j : Fin n) : z i ≠ y j := fun he ↦ disjoint_left.mp hXY (hzm i) (he ▸ hym j)
  have not_hub {v : V} (hv : v ∈ S) (i : Fin n) : v ≠ h i := fun he ↦ disjoint_left.mp hd hv (he ▸ hhm i)
  have xh (i j : Fin n) := not_hub (hY (hxm i)) j
  have zh (i j : Fin n) := not_hub (hX (hzm i)) j
  have yh (i j : Fin n) := not_hub (hY (hym i)) j
  let f := fun i : Fin n ↦ ![x i,z i,y i,h i]
  have inj (i j : Fin n) (r s : Fin 4) : f i r = f j s → i=j ∧ r=s := by
    fin_cases r <;> fin_cases s <;> simp [f] <;> grind
  let G := (univ.image fun i ↦ s(x i,z i)) ∪ (univ.image fun i ↦ s(z i,y i))
  let H := (univ.image fun i ↦ s(y i,h i)) ∪ (univ.image fun i ↦ s(h i,x (a i)))
  have cycle : Pack (G∪H) 1 := by
    simpa [G,H,f,a] using quad_pack (List.length_pos_iff.mpr hne) f inj
  have gsub : G ⊆ F := by
    intro e he; rcases mem_union.mp he with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he
    · rw [Sym2.eq_swap]; exact fam.edge_mem _ (hpi i) _
    · exact fam.edge_mem _ (hpi i) _
  have hsub : H ⊆ J := by
    intro e he; rcases mem_union.mp he with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he
    · exact (hj i).1
    · rw [Sym2.eq_swap]; exact (hj i).2
  refine ⟨G,gsub,H,hsub,cycle,?_,?_⟩
  · intro v hv
    have classif (w : V) (hw : w ∈ nbr H B v) :
        (∃ i, v=y i ∧ w=h i) ∨ (∃ i, v=x (a i) ∧ w=h i) := by
      have hvs := not_hub hv
      rcases mem_union.mp (mem_nbr.mp hw).2 with k|k <;> obtain ⟨i,_,he⟩ := mem_image.mp k <;>
        rcases Sym2.eq_iff.mp he with he|he <;> grind
    have alone : (nbr H B v).card ≤ 1 := card_le_one.mpr (by
      intro u hu w hw; rcases classif _ hu with ⟨i,hvi,hui⟩|⟨i,hvi,hui⟩ <;>
        rcases classif _ hw with ⟨j,hvj,hwj⟩|⟨j,hvj,hwj⟩
      · exact hui.trans ((congrArg h (yinj (hvi.symm.trans hvj))).trans hwj.symm)
      · exact (xy _ _ (hvj.symm.trans hvi)).elim
      · exact (xy _ _ (hvi.symm.trans hvj)).elim
      · exact hui.trans ((congrArg h (a.injective (xinj (hvi.symm.trans hvj)))).trans hwj.symm))
    by_cases hh : (nbr H B v).Nonempty
    · obtain ⟨w,hw⟩ := hh
      apply alone.trans (card_pos.mpr ?_)
      rcases classif _ hw with ⟨i,rfl,_⟩|⟨i,rfl,_⟩
      · exact ⟨z i,mem_nbr.mpr ⟨hX (hzm i),Sym2.eq_swap ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ i))⟩⟩
      · exact ⟨z (a i),mem_nbr.mpr ⟨hX (hzm _),mem_union_left _ (mem_image_of_mem _ (mem_univ (a i)))⟩⟩
    · simp [not_nonempty_iff_eq_empty.mp hh]
  · have distinct : Injective (fun i ↦ s(x i,z i)) := by
      intro i j hh; rcases Sym2.eq_iff.mp hh with hh|hh
      · exact xinj hh.1
      · exact ((zx j i) hh.1.symm).elim
    calc c.paths.length = (univ.image fun i ↦ s(x i,z i)).card := by
           rw [card_image_of_injective _ distinct]; simp [n]
         _ ≤ G.card := card_le_card subset_union_left

/-- A large two-path family can trade `1` packing piece for at least
`d/(32*K)` residual base edges, with every actual spoke paid for locally. -/
theorem take_cycle {P : Finset (Path V)} {F J : Edges V} {X Y S B : Finset V} {d K : ℕ}
    (fam : Family P F X Y) (hX : X ⊆ S) (hY : Y ⊆ S) (hXY : Disjoint X Y) (hd : Disjoint S B)
    (hpos : 0 < d) (hK : 1 ≤ K) (hscale : 4096*K^2 ≤ d) (large : B.card < K*P.card)
    (spare : ∀ y ∈ Y, d ≤ (nbr J B y).card) :
    ∃ G ⊆ F, ∃ H ⊆ J, Pack (G∪H) 1 ∧
      (∀ v ∈ S, (nbr H B v).card ≤ (nbr G S v).card) ∧ d ≤ 32*K*G.card := by
  let U := fun (p : Path V) e ↦ nbr J B (endpoint p.2 e)
  have lists (p : Path V) (hp : p ∈ P) (e : Bool) : U p e ⊆ B ∧ d ≤ (U p e).card :=
    ⟨filter_subset ..,spare _ (fam.end_mem p hp e)⟩
  have hB : B.Nonempty := by
    obtain ⟨p,hp⟩ : P.Nonempty := nonempty_of_ne_empty (by rintro rfl; simp at large)
    obtain ⟨hs,hn⟩ := lists p hp false
    exact card_pos.mp (hpos.trans_le (hn.trans (card_le_card hs)))
  obtain ⟨sgn,c,_,progress⟩ := port_cycle P B U d K hB hK hscale large.le lists
  have hne : c.paths ≠ [] := by intro he; simp [he] at progress; omega
  obtain ⟨G,hG,H,hH,cycle,paid,count⟩ := lift_paths fam hX hY hXY hd c hne
  exact ⟨G,hG,H,hH,cycle,paid,progress.trans (Nat.mul_le_mul_left _ count)⟩

end EG.Outer.Far
