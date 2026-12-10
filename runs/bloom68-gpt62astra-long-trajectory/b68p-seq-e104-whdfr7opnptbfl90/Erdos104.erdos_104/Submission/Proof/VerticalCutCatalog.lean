import Submission.Proof.FiberPacketMeso

/-! Two different index sets: a fine cell has a mark cap and pays graph visits;
only its coarse parent is allowed to buy a physical catalog. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack Audit104.FiberPacket
open scoped Classical

/-- Physical graph pins, without the third (vertical) role. -/
def ends (T : Table) (z : ℂ) : Finset ℂ := {T.w z 0,T.w z 1}

def visitors (T : Table) (S : Finset ℂ) := used (ends T) S

private theorem ends_sparse (T : Table) : PairSparse (ends T) T.sites := by
  refine ⟨fun z hz ↦ one_lt_card.mpr ⟨_,mem_insert_self ..,_,mem_insert_of_mem (mem_singleton_self _),
    (T.distinct z hz).ne (by decide : (0:Fin 3)≠1)⟩,?_⟩
  have sub (z : ℂ) : ends T z ⊆ T.key z := by
    intro x hx; rcases mem_insert.mp hx with rfl|h
    · exact mem_image_of_mem _ (mem_univ 0)
    · obtain rfl := mem_singleton.mp h; exact mem_image_of_mem _ (mem_univ 1)
  intro p q hn; apply (card_le_card ?_).trans (T.sparse.pair p q hn)
  intro z hz; obtain ⟨h,a,b⟩ := mem_filter.mp hz; exact mem_filter.mpr ⟨h,sub _ a,sub _ b⟩

theorem visitors_square (T : Table) (S : Finset ℂ) (hs : S⊆T.sites) : S.card ≤ (visitors T S).card^2 := ((ends_sparse T).mono hs).square

/-- The cut interface does not cap the number of fine bins. Even empty bins
may be present. `coarse` assigns *one physical list* before its children. -/
structure Bins (T : Table) (I J : Type*) where
  part : I → Finset ℂ
  coarse : I → J
  pool : J → Finset ℂ
  sub : ∀ i, part i ⊆ T.sites
  disj : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  fixed : ∀ i z, z ∈ part i → T.w z 2 ∈ pool (coarse i)

variable {T : Table} {I J : Type*} [Fintype I] [Fintype J]

/-- Finite form of the two rejection bills. With cut constants `A,K,U`,
choose integer `H` before `t`. A sparse/wide bin costs at most `t/H` per
actual graph visit. The other bins are charged to the SAME catalog for all
fine bins over a coarse index. `U*t` permits a constant width multiplier. -/
theorem Bins.bill (F : Bins T I J) {t A H U : ℕ} (ht : 0<t) (hH : 0<H) (hU : 0<U)
    (cap : ∀ i, (F.part i).card ≤ A*t^2) (width : ∀ j, (F.pool j).card ≤ U*t)
    (large : cutoff (childDensity (((1/((H:ℝ)*U)^2))/8) (A*H+1)) ≤ U*t) :
    (∑ i, ((F.part i).card : ℝ)) ≤ (t:ℝ)/H * ∑ i, ((visitors T (F.part i)).card : ℝ) +
      (16*A*(H:ℝ)^2)*(Fintype.card J)*catalogPrice ((A*H+1)*(U*t)) (U*t) := by
  let b : ℝ := 1/((H:ℝ)*U)^2
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have up : (0:ℝ)<U := by exact_mod_cast hU
  have bp : 0 < b := by dsimp [b]; positivity
  choose Z sz hit using fun j : J ↦ Meso.physical_catalog
    (Nat.succ_pos (A*H)) bp large 2 (F.pool j) (width j)
  let m (i : I) : ℝ := (F.part i).card
  let v (i : I) : ℝ := (visitors T (F.part i)).card
  let z (i : I) : ℝ := ((F.part i) ∩ Z (F.coarse i)).card
  have cat (i : I) : m i ≤ (t:ℝ)/H*v i + (16*A*H^2:ℝ)*z i := by
    have cv : m i ≤ (A:ℝ)*t^2 := by dsimp only [m]; exact_mod_cast cap i
    have sqc : m i ≤ v i^2 := by dsimp only [m,v,visitors]; exact_mod_cast ((ends_sparse T).mono (F.sub i)).square
    have vpos : 0 ≤ v i := by dsimp [v]; positivity
    have zpos : 0 ≤ (16*A*H^2:ℝ)*z i := by dsimp [z]; positivity
    have tpos : 0 ≤ (t:ℝ)/H := by positivity
    by_cases wide : (A:ℝ)*H*t < v i
    · have := mul_le_mul_of_nonneg_left wide.le tpos
      have eq : (t:ℝ)/H*(A*H*t) = A*t^2 := by field_simp
      linarith only [this,cv,eq,zpos]
    by_cases small : m i < ((t:ℝ)/H)^2
    · rcases le_total (v i) ((t:ℝ)/H) with hv|hv
      · nlinarith only [sqc,mul_le_mul_of_nonneg_right hv vpos,zpos]
      · nlinarith only [small,mul_le_mul_of_nonneg_left hv tpos,zpos]
    let C := T.restrict (F.part i) (F.sub i)
    have ins : C.pins ⊆ visitors T (F.part i) ∪ F.pool (F.coarse i) := by
      intro p h; obtain ⟨x,hx,h⟩ := mem_biUnion.mp h; obtain ⟨k,_,rfl⟩ := mem_image.mp h
      fin_cases k
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_insert_self ..⟩)
      · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem (mem_singleton_self _)⟩)
      · exact mem_union_right _ (F.fixed i x hx)
    have vi : (visitors T (F.part i)).card ≤ A*H*t := by dsimp only [v] at wide; exact_mod_cast le_of_not_gt wide
    have wu : A*H*t ≤ A*H*(U*t) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hU)
    have ci : C.pins.card ≤ (A*H+1)*(U*t) := (card_le_card ins).trans ((card_union_le ..).trans (by
      rw [Nat.add_mul,one_mul]; exact Nat.add_le_add (vi.trans wu) (width _)))
    have eq : b*(U*t:ℝ)^2 = ((t:ℝ)/H)^2 := by dsimp [b]; field_simp
    have h := hit (F.coarse i) C (F.part i) Subset.rfl ci
      (by rw [Nat.cast_mul,eq]; exact le_of_not_gt small) (F.fixed i)
    change b/16*((U*t:ℕ):ℝ)^2 ≤ z i at h
    rw [Nat.cast_mul] at h
    have pay : 16*(A:ℝ)*H^2*(b/16*(U*t:ℝ)^2) = A*t^2 := by dsimp [b]; field_simp
    linarith only [cv,mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤16*A*H^2),pay,mul_nonneg tpos vpos]
  have bound : ∑ i, z i ≤ (Fintype.card J:ℝ)*catalogPrice ((A*H+1)*(U*t)) (U*t) := by
    rw [←sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := F.coarse) (fun _ _ ↦ mem_univ _) z]
    apply (sum_le_sum (g := fun _ : J ↦ (catalogPrice ((A*H+1)*(U*t)) (U*t):ℝ)) ?_).trans_eq (by simp)
    intro j _; let S := univ.filter (fun i ↦ F.coarse i = j)
    have hd : (S : Set I).PairwiseDisjoint (fun i ↦ (F.part i) ∩ Z j) := fun i _ k _ ne ↦ (F.disj i k ne).mono inter_subset_left inter_subset_left
    have le : S.biUnion (fun i ↦ (F.part i) ∩ Z j) ⊆ Z j := by
      intro x hx; obtain ⟨i,_,h⟩ := mem_biUnion.mp hx; exact (mem_inter.mp h).2
    have e := (card_le_card le).trans (sz j); rw [card_biUnion hd] at e
    calc
      _ = ∑ i ∈ S, (((F.part i ∩ Z j).card):ℝ) := sum_congr rfl fun i hi ↦ by simp only [z,(mem_filter.mp hi).2]
      _ ≤ _ := by exact_mod_cast e
  have h := sum_le_sum (s := (univ : Finset I)) fun i _ ↦ cat i
  simp only [sum_add_distrib,←mul_sum] at h
  change (∑ i, m i) ≤ _
  nlinarith only [h,mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ)≤16*A*H^2)]

end
end Research104.VerticalCut
