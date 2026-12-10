import Submission.E713.FanBlocks

/-! # Complete rectangles on the block family

At a member `y` of a block `D`, every incomplete rectangle pointing into `y`
uses a different neighbor outside the common kernel of `D`.
-/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {h k : ℕ}

private theorem spec (C : Base G h k) : Block G h k C.val := (mem_blocks G).mp C.property

/-- All edges of the full rectangle, not merely one representative edge. -/
def baseGraph (h k : ℕ) : SimpleGraph (Base G h k) where
  Adj C D := ∀ x ∈ C.val, ∀ y ∈ D.val, G.Adj x y
  symm := ⟨fun _ _ e _ hy _ hx => (e _ hx _ hy).symm⟩
  loopless := ⟨fun C e => by obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.val.card by rw [(spec G C).five]; decide); exact G.irrefl (e x hx x hx)⟩

/-- Slot coordinates on the five-element blocks. -/
noncomputable def enumBlock (C : Base G h k) : Fin 5 ≃ ↥C.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,(spec G C).five])).symm

noncomputable def blockCopy (cap : ∀ x, G.degree x ≤ h) : Copy (blow (baseGraph G h k) 5) G where
  toHom := ⟨fun p => enumBlock G p.1 p.2,by rintro ⟨C,i⟩ ⟨D,j⟩ e; exact e _ (enumBlock G C i).property _ (enumBlock G D j).property⟩
  injective' := by
    rintro ⟨C,i⟩ ⟨D,j⟩ he
    change (enumBlock G C i).val = (enumBlock G D j).val at he
    have eq : C = D := Subtype.ext (block_eq G cap (spec G C) (spec G D) (enumBlock G C i).property (by rw [he]; exact (enumBlock G D j).property))
    subst D; exact Prod.ext rfl ((enumBlock G C).injective (Subtype.ext he))

private noncomputable def rows (y : V) : Finset (Base G h k) := univ.filter fun C => y ∈ kernel G C.val

/-- Disjoint blocks meeting a given set can be charged injectively to it. -/
private theorem charge (cap : ∀ x, G.degree x ≤ h) (S : Finset (Base G h k)) (Y : Finset V)
    (hit : ∀ C ∈ S, ∃ x ∈ C.val, x ∈ Y) : S.card ≤ Y.card := by
  choose f hf hg using fun C : ↥S => hit C.val C.property
  have inj : Function.Injective (fun C : ↥S => (⟨f C,hg C⟩ : ↥Y)) := by
    intro C D he; apply Subtype.ext; apply Subtype.ext
    exact block_eq G cap (spec G C.val) (spec G D.val) (hf C) (by rw [show f C = f D from congrArg Subtype.val he]; exact hf D)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

private theorem row_bound (cap : ∀ x, G.degree x ≤ h) (D : Base G h k) {y : V} (hy : y ∈ D.val) :
    (rows G (h:=h) (k:=k) y).card ≤ (baseGraph G h k).degree D + 2*k := by
  let J := (baseGraph G h k).neighborFinset D
  let S := rows G (h:=h) (k:=k) y
  have c := charge G cap (S \ J) (N G y \ kernel G D.val) (by
    intro C hC
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hC
    have nfull : ¬ (∀ x ∈ C.val, ∀ z ∈ D.val, G.Adj x z) := fun e => hn ((mem_neighborFinset ..).mpr ((baseGraph G h k).adj_symm e))
    push Not at nfull; obtain ⟨x,hx,z,hz,nxz⟩ := nfull
    exact ⟨x,hx,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((mem_kernel.mp (mem_filter.mp hr).2 x hx).symm),fun he => nxz ((mem_kernel.mp he _ hz).symm)⟩⟩)
  have c' := card_le_card_sdiff_add_card (s := S) (t := J)
  have d := card_sdiff_add_card_eq_card (kernel_sub G hy)
  have := cap y; have := (spec G D).large
  change S.card ≤ J.card+2*k
  change _ + _ = G.degree y at d; omega

private theorem row_cap (cap : ∀ x, G.degree x ≤ h) (y : V) : (rows G (h:=h) (k:=k) y).card ≤ h := by
  refine (charge G cap _ (N G y) ?_).trans (cap y)
  intro C hC; obtain ⟨x,hx,_⟩ := (spec G C).witness
  exact ⟨x,hx,(G.mem_neighborFinset _ _).mpr ((mem_kernel.mp (mem_filter.mp hC).2 x hx).symm)⟩

/-- The total ordered-edge loss, in the convenient `n*h` normalization. -/
theorem rectangle_lower (cap : ∀ x, G.degree x ≤ h) :
    Fintype.card V * h ≤ 25 * volume (baseGraph G h k) + 12*k*Fintype.card V + 6*(uncovered G h k).card*h := by
  let m := Fintype.card (Base G h k)
  let U := (uncovered G h k).card
  let row (y : V) := (rows G (h:=h) (k:=k) y).card
  have size : 5*m+U = Fintype.card V := coverage_size G cap
  have tr : ∑ C : Base G h k, (kernel G C.val).card = ∑ y, row y := by
    simpa only [row,rows,bipartiteAbove,bipartiteBelow,filter_mem_eq_inter,univ_inter] using
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=univ) (t:=univ) (fun C : Base G h k => fun y => y ∈ kernel G C.val)
  have lo : m*h ≤ (∑ y, row y) + m*(2*k) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,tr,m] using sum_le_sum (s := (univ : Finset (Base G h k))) (fun C _ => (spec G C).large)
  have cov (C : Base G h k) : ∑ y ∈ C.val, row y ≤ 5*((baseGraph G h k).degree C+2*k) := by
    simpa only [row,sum_const,nsmul_eq_mul,Nat.cast_id,(spec G C).five] using sum_le_sum (s := C.val) (fun _ hy => row_bound G cap C hy)
  have cov' : ∑ y ∈ covered G h k, row y ≤ 5*volume (baseGraph G h k) + 5*(m*(2*k)) := by
    rw [covered,sum_biUnion (blocks_disjoint G cap)]; simp only [id_eq]; rw [← sum_coe_sort (blocks G h k) (fun C => ∑ y ∈ C, row y)]
    simpa only [id_eq,Nat.cast_id,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,m,mul_add,volume,mul_left_comm (Fintype.card _) 2] using sum_le_sum (s := univ) (fun C _ => cov C)
  have unc : ∑ y ∈ uncovered G h k, row y ≤ U*h := by
    simpa only [row,U,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := uncovered G h k) (fun y _ => row_cap (k:=k) G cap y)
  have split := sum_sdiff (f := row) (subset_univ (covered G h k))
  change (∑ y ∈ uncovered G h k, row y) + _ = _ at split
  change _ ≤ _ + _ + 6*U*h
  rw [← size]; nlinarith only [lo,cov',unc,split,Nat.zero_le (12*k*U)]

/-- Each neighbor in the quotient uses five distinct neighbor labels. -/
theorem rectangle_upper (cap : ∀ x, G.degree x ≤ h) : 25 * volume (baseGraph G h k) ≤ Fintype.card V*h := by
  let B := baseGraph G h k
  have loc (C : Base G h k) : 5 * B.degree C ≤ h := by
    obtain ⟨x,hx,_⟩ := (spec G C).witness
    let g (p : ↥(B.neighborFinset C) × Fin 5) : ↥(N G x) :=
      ⟨enumBlock G p.1.val p.2,(G.mem_neighborFinset _ _).mpr (((B.mem_neighborFinset _ _).mp p.1.property) x hx _ (enumBlock G p.1.val p.2).property)⟩
    have inj : Function.Injective g := by
      intro p r he
      have he' : (p.1.val,p.2) = (r.1.val,r.2) := (blockCopy (k:=k) G cap).injective (congrArg Subtype.val he)
      exact Prod.ext (Subtype.ext (Prod.mk.inj he').1) (Prod.mk.inj he').2
    have bnd := Fintype.card_le_of_injective g inj
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,card_neighborFinset_eq_degree] at bnd
    have := cap x; omega
  have bnd := sum_le_sum (s := univ) fun C _ => loc C
  simp only [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at bnd
  have size := coverage_size (k:=k) G cap
  change 25 * (∑ C, B.degree C) ≤ _; rw [← size]; nlinarith only [bnd,Nat.zero_le ((uncovered G h k).card*h)]
end E713.Fan
