import Submission.Proof.StaticPayoffGraph

/-! # Seven amplification when several auxiliary labels decode to one pin

The three alphabets are independently priced at `n`. Take the seven-match
on *physical* endpoints, but synchronize by local numbers on *auxiliary*
labels. Applying a decoder cannot enlarge the image of a tuple list. This
uses the nonsimple numerical cap, so no inverse physical assignment and no
injectivity of the auxiliary chart points across sites are needed.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack MateGate PacketBlock PacketStrata.Physical
open PacketBlock.Seven (two_sites greedy local_numbers)
open scoped Classical
variable {T : Table} {S : Finset ℂ} {M : Layout T} {κ : Type}

/-- All positions still refer to the same physical table. In this interface
*labels* determine pins, not necessarily vice versa. `c` keys the choice of
relation and may also distinguish copies of a physical pivot. -/
structure PoolReading (M : Layout T) (S : Finset ℂ) (κ : Type) where
  x : ℂ → Plane
  y : ℂ → Plane
  c : ℂ → κ
  px : Plane → ℂ
  py : Plane → ℂ
  pc : κ → ℂ
  decode : ∀ z ∈ S, px (x z)=M.left z ∧ py (y z)=M.right z ∧ pc (c z)=M.pivot z

private theorem image_bound {I α β : Type} [Nonempty α] [DecidableEq α] [DecidableEq β] (A : Finset I) (f : I → α) (g : I → β)
    (B : Finset α) (hb : ∀ i ∈ A, f i ∈ B) (same : ∀ i ∈ A, ∀ j ∈ A, f i=f j → g i=g j) : (A.image g).card ≤ B.card := by
  let get (b : β) (h : b ∈ A.image g) := (mem_image.mp h).choose
  let key (b : β) := if h : b ∈ A.image g then f (get b h) else Classical.arbitrary α
  have take (b : β) (h : b ∈ A.image g) : key b=f (get b h) := dif_pos h
  apply card_le_card_of_injOn key
  · intro b h; rw [take b h]; exact hb _ (mem_image.mp h).choose_spec.1
  · intro b u b' v eq; rw [take b u,take b' v] at eq
    exact (mem_image.mp u).choose_spec.2.symm.trans ((same _ (mem_image.mp u).choose_spec.1 _ (mem_image.mp v).choose_spec.1 eq).trans (mem_image.mp v).choose_spec.2)

private theorem packed_proper {I : Type} (t : I → Fin 7 → ℂ) (sites : ∀ i j, t i j ∈ T.sites)
    (piv : ∀ i j, M.pivot (t i j)=M.pivot (t i 0)) (left : ∀ i, Function.Injective (M.left ∘ t i))
    (right : ∀ i, Function.Injective (M.right ∘ t i)) (i : I) :
    Proper (pack (M.left ∘ t i) (M.right ∘ t i) (M.pivot (t i 0)) (t i)) := by
  simp only [Proper,pin_pack,hub_pack]; refine ⟨?_,?_,fun _ _ he ↦ left i (congrArg M.left he),left i,right i⟩
  · intro a j; rw [←piv i j,dist_eq_norm]; obtain ⟨pc,x,y⟩ := M.units _ (sites i j)
    fin_cases a <;> first | exact pc | exact x | exact y
  · intro j; rw [←piv i j]; obtain ⟨cx,cy,xy⟩ := M.distinct _ (sites i j)
    intro a b e; fin_cases a <;> fin_cases b <;> first | rfl | exact (cx e).elim | exact (cy e).elim | exact (xy e).elim | exact (cx e.symm).elim | exact (cy e.symm).elim | exact (xy e.symm).elim

/-- The block bill, with physical codegrees but capacities on the two auxiliary lists. -/
theorem pool_amplify {α β : Type} (A : PoolReading M S κ) (hs : S ⊆ T.sites)
    {L N J n : ℕ} (hL : 0<L) (cap : NumericalCap n N) (lx : (S.image A.x).card ≤ n) (ly : (S.image A.y).card ≤ n)
    (lc : (S.image A.c).card ≤ n) (l : Plane → α) (r : Plane → β)
    (cl : ∀ j, ((S.image A.x).filter (fun p ↦ l p=j)).card ≤ L) (cr : ∀ j, ((S.image A.y).filter (fun p ↦ r p=j)).card ≤ L)
    (vis : ∀ c, ((S.filter (fun z ↦ A.c z=c)).image (fun z ↦ (l (A.x z),r (A.y z)))).card ≤ J) :
    S.card ≤ 28*n*J+4*L^15*N := by
  let key z := ((l (A.x z),r (A.y z)),A.c z)
  let K := S.image key; let row (k : (α × β) × κ) := S.filter (fun z ↦ key z=k)
  let heavy := K.filter (fun k ↦ 28 ≤ (row k).card)
  have rowm {k z} (hz : z ∈ row k) := mem_filter.mp hz
  have piv {k z} (hz : z ∈ row k) : A.pc k.2=M.pivot z := by
    have e : A.c z=k.2 := congrArg Prod.snd (rowm hz).2; rw [← e]; exact (A.decode z (rowm hz).1).2.2
  have left (k) (p : ℂ) : ((row k).filter (fun z ↦ M.left z=p)).card ≤ 2 := by
    apply two_sites _ (A.pc k.2) p; intro z h; obtain ⟨hz,e⟩ := mem_filter.mp h; rw [piv hz,←e]
    have s := hs (rowm hz).1; exact ⟨(M.distinct z s).1,(M.units z s).1,(M.units z s).2.1⟩
  have right (k) (p : ℂ) : ((row k).filter (fun z ↦ M.right z=p)).card ≤ 2 := by
    apply two_sites _ (A.pc k.2) p; intro z h; obtain ⟨hz,e⟩ := mem_filter.mp h; rw [piv hz,←e]
    have s := hs (rowm hz).1; exact ⟨(M.distinct z s).2.1,(M.units z s).1,(M.units z s).2.2⟩
  have rowcap (k) : (row k).card ≤ 2*L := by
    let B := ((S.image A.x).filter (fun p ↦ l p=k.1.1)).image A.px
    apply (card_le_mul_card_image_of_maps_to (f := M.left) (t := B) ?_ 2 (fun p _ ↦ left k p)).trans (Nat.mul_le_mul_left 2 (card_image_le.trans (cl _)))
    intro z hz; refine mem_image.mpr ⟨A.x z,mem_filter.mpr ⟨mem_image_of_mem _ (rowm hz).1,?_⟩,(A.decode _ (rowm hz).1).1⟩
    exact congrArg (fun t ↦ t.1.1) (rowm hz).2
  have nk : K.card ≤ J*n := by
    apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := S.image A.c) ?_ J ?_).trans (Nat.mul_le_mul_left _ lc)
    · intro k hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk; exact mem_image_of_mem _ hz
    · intro c _; apply le_trans _ (vis c); apply card_le_card_of_injOn Prod.fst
      · intro k h; obtain ⟨hk,hc⟩ := mem_filter.mp h; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hc⟩,rfl⟩
      · intro i hi j hj e; exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  obtain ⟨ix,numx⟩ := local_numbers _ l hL cl; obtain ⟨iy,numy⟩ := local_numbers _ r hL cr
  choose t ht tx ty using fun k : heavy ↦ greedy M.left M.right 7 (row k) (left k) (right k) (mem_filter.mp k.property).2
  let col (k : heavy) := (ix ∘ A.x ∘ t k,iy ∘ A.y ∘ t k)
  have hsize : heavy.card ≤ N*L^14 := by
    have b : (univ : Finset heavy).card ≤ N*(univ : Finset ((Fin 7 → Fin L) × (Fin 7 → Fin L))).card := by
      apply card_le_mul_card_image_of_maps_to (f := col) (fun _ _ ↦ mem_univ _); intro d _
      let C := univ.filter fun k : heavy ↦ col k=d
      let w (k : C) := t k.val
      have add (k : C) (i) : key (w k i)=k.val.val := (rowm (ht k.val i)).2
      have used (k : C) (i) : w k i ∈ S := (rowm (ht k.val i)).1
      have eq (k : C) : col k.val=d := (mem_filter.mp k.property).2
      let p (k : C) := M.pivot (w k 0)
      have sync (k : C) (i) : M.pivot (w k i)=p k := (piv (ht k.val i)).symm.trans (piv (ht k.val 0))
      have smaller {γ : Type} (x : ℂ → Plane) (px : Plane → ℂ) (phys : ℂ → ℂ) (a : Plane → γ) (i : Plane → Fin L)
          (num : ∀ p ∈ S.image x, ∀ q ∈ S.image x, a p=a q → i p=i q → p=q) (size : (S.image x).card ≤ n)
          (dec : ∀ z ∈ S, px (x z)=phys z) (one : ∀ k : C, ∀ j, a (x (w k j))=a (x (w k 0)))
          (color : ∀ k k' : C, ∀ j, i (x (w k j))=i (x (w k' j))) : (univ.image (fun k : C ↦ phys ∘ w k)).card ≤ n := by
        apply (image_bound univ (fun k : C ↦ x (w k 0)) _ _ (fun k _ ↦ mem_image_of_mem x (used k 0)) ?_).trans size
        intro k _ k' _ he; funext j; change phys (w k j) = phys (w k' j); rw [←dec _ (used k j),←dec _ (used k' j)]
        exact congrArg px (num _ (mem_image_of_mem _ (used k j)) _ (mem_image_of_mem _ (used k' j))
          ((one k j).trans ((congrArg a he).trans (one k' j).symm)) (color k k' j))
      have cp : univ.image p ⊆ (S.image A.c).image A.pc := by
        intro u hu; obtain ⟨k,_,rfl⟩ := mem_image.mp hu; exact mem_image.mpr ⟨_,mem_image_of_mem _ (used k 0),(A.decode _ (used k 0)).2.2⟩
      have res := cap univ (fun k : C ↦ M.left ∘ w k) (fun k : C ↦ M.right ∘ w k) p w
        (smaller A.x A.px M.left l ix numx lx (fun z hz ↦ (A.decode z hz).1)
          (fun k j ↦ congrArg (fun t ↦ t.1.1) ((add k j).trans (add k 0).symm))
          (fun k k' j ↦ congrArg (fun t ↦ t.1 j) ((eq k).trans (eq k').symm)))
        (smaller A.y A.py M.right r iy numy ly (fun z hz ↦ (A.decode z hz).2.1)
          (fun k j ↦ congrArg (fun t ↦ t.1.2) ((add k j).trans (add k 0).symm))
          (fun k k' j ↦ congrArg (fun t ↦ t.2 j) ((eq k).trans (eq k').symm)))
        ((card_le_card cp).trans (card_image_le.trans lc))
        (fun k _ ↦ packed_proper w (fun k j ↦ hs (used k j)) sync (fun k ↦ tx k.val) (fun k ↦ ty k.val) k)
        (fun j k _ k' _ he ↦ Subtype.ext (Subtype.ext ((add k j).symm.trans ((congrArg key he).trans (add k' j)))))
      simpa only [card_univ,Fintype.card_coe] using res
    simpa [Fintype.card_fun,show L^14=L^7*L^7 by ring] using b
  have count := card_eq_sum_card_image key S
  change S.card = ∑ k ∈ K, (row k).card at count
  have split := sum_filter_add_sum_filter_not K (fun k ↦ 28 ≤ (row k).card) (fun k ↦ (row k).card)
  have bh : (∑ k ∈ heavy,(row k).card) ≤ heavy.card*(2*L) := by simpa using sum_le_sum (s := heavy) (fun k _ ↦ rowcap k)
  have bl : (∑ k ∈ K.filter (fun k ↦ ¬28 ≤ (row k).card),(row k).card) ≤ K.card*28 := by
    apply le_trans (sum_le_sum (fun k hk ↦ (lt_of_not_ge (mem_filter.mp hk).2).le : ∀ k ∈ K.filter (fun k ↦ ¬28 ≤ (row k).card), (row k).card ≤ 28))
    simpa using Nat.mul_le_mul_right 28 (card_filter_le ..)
  change (∑ k ∈ heavy,(row k).card)+_= _ at split
  nlinarith only [count,split,bh,bl,Nat.mul_le_mul_right 28 nk,Nat.mul_le_mul_right (2*L) hsize,Nat.zero_le (L^15*N)]

/-- Static power with a freely assigned physical realization of **all three**
label alphabets. `n` may be a padded common upper bound on their sizes. -/
theorem pool_power {v : Type*} [Fintype v] (vd : Fintype.card v ≤ 12) (A : PoolReading M S κ) (hs : S ⊆ T.sites)
    {n B : ℕ} (hn : 0<n) (lx : (S.image A.x).card ≤ n) (ly : (S.image A.y).card ≤ n) (lc : (S.image A.c).card ≤ n)
    (R : κ → Plane → Plane → Prop) (rep : ∀ c, Presentation v (R c)) (cost : ∀ c, TestCost (rep c).atoms ≤ B)
    (fin : ∀ c, BothFinite (R c)) (ok : ∀ z ∈ S, R (A.c z) (A.x z) (A.y z)) :
    S.card^H ≤ (graphPrice B)^H*n^(2*H-14) := by
  obtain ⟨N,cap,rate⟩ := numerical_seven n
  apply bill_power k0_pos hn rate; intro r hr sz
  obtain ⟨l,g,_,hl,hg,vis⟩ := blocking (v := v) (S.image A.x) (S.image A.y) (Nat.pow_pos hr) hr _ (lx.trans sz) (ly.trans sz)
  apply pool_amplify A hs (Nat.pow_pos hr) cap lx ly lc l g hl hg
  intro c; apply le_trans _ ((vis _ (rep c) (fin c)).trans ?_)
  · apply card_le_card; intro k hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk; obtain ⟨hz,hc⟩ := mem_filter.mp hz
    exact mem_image.mpr ⟨(A.x z,A.y z),mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,hc ▸ ok z hz⟩,rfl⟩
  · exact (visits_mono_dim vd ..).trans (by unfold visits price; gcongr <;> exact cost _)

end
end StaticPayoff
