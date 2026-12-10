import Submission.HeavyAPI

/-!
# Padding rich paths to produce a double hub

All the branching constructions use actual globally fresh vertices; the two
parts supporting the alternating walks need not be disjoint.
-/

namespace Erdos571.Heavy
open SimpleGraph Finset Function

namespace Pad

/-- Greedily allocate blocks of the same finite shape. The object chosen for a block
can carry more data than just its allocated vertices (in particular, its endpoints). -/
theorem blocks {I C V W : Type*} [Fintype I] [Fintype C] [Nonempty W]
    (base : Finset V) (vertex : I → W → C → V) (ok : I → W → Prop)
    (step : ∀ i (S : Finset V), base ⊆ S → S.card ≤ base.card + Fintype.card I * Fintype.card C →
      ∃ w, ok i w ∧ Injective (vertex i w) ∧ ∀ c, vertex i w c ∉ S) :
    ∃ f : I → W, (∀ i, ok i (f i)) ∧
      Injective (fun p : I × C ↦ vertex p.1 (f p.1) p.2) ∧
      ∀ i c, vertex i (f i) c ∉ base := by
  classical
  have alloc (T : Finset I) : ∃ f : I → W, (∀ i ∈ T, ok i (f i)) ∧
      (∀ i ∈ T, ∀ j ∈ T, ∀ a b, vertex i (f i) a = vertex j (f j) b → i = j ∧ a = b) ∧
      ∀ i ∈ T, ∀ a, vertex i (f i) a ∉ base := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ Classical.ofNonempty, by simp⟩
    | @insert i T hi ih =>
      obtain ⟨f, hf, hj, hb⟩ := ih
      let old := (T ×ˢ (univ : Finset C)).image (fun p ↦ vertex p.1 (f p.1) p.2)
      have memOld {j} (h : j ∈ T) (a : C) : vertex j (f j) a ∈ old :=
        mem_image_of_mem (a := (j,a)) _ (mem_product.mpr ⟨h, mem_univ _⟩)
      have bound : (base ∪ old).card ≤ base.card + Fintype.card I * Fintype.card C := by
        apply (card_union_le ..).trans
        apply Nat.add_le_add_left
        apply card_image_le.trans
        rw [card_product, card_univ]
        gcongr; exact card_le_univ _
      obtain ⟨w, hw, hwj, hwb⟩ := step i _ subset_union_left bound
      let f' := Function.update f i w
      have new_eq : f' i = w := by simp [f']
      have old_eq {j} (h : j ∈ T) : f' j = f j := by
        have hne : j ≠ i := fun e ↦ hi (e ▸ h)
        simp [f', hne]
      refine ⟨f', ?_, ?_, ?_⟩
      · intro j h; rcases mem_insert.mp h with rfl | h
        · simpa only [new_eq] using hw
        · simpa only [old_eq h] using hf _ h
      · intro j h₁ k h₂ a b he
        rcases mem_insert.mp h₁ with rfl | hjt <;> rcases mem_insert.mp h₂ with rfl | hkt
        · exact ⟨rfl, hwj (by simpa only [new_eq] using he)⟩
        · rw [new_eq, old_eq hkt] at he
          exact (hwb a (he ▸ mem_union_right _ (memOld hkt b))).elim
        · rw [new_eq, old_eq hjt] at he
          exact (hwb b (he.symm ▸ mem_union_right _ (memOld hjt a))).elim
        · exact hj _ hjt _ hkt a b (by simpa only [old_eq hjt, old_eq hkt] using he)
      · intro j h a; rcases mem_insert.mp h with rfl | h
        · rw [new_eq]; exact fun hm ↦ hwb a (mem_union_left _ hm)
        · rw [old_eq h]; exact hb _ h _
  obtain ⟨f, hf, hj, hb⟩ := alloc univ
  exact ⟨f, fun i ↦ hf i (mem_univ _), fun ⟨i,a⟩ ⟨j,b⟩ h ↦
    Prod.ext (hj i (mem_univ _) j (mem_univ _) a b h).1
      (hj i (mem_univ _) j (mem_univ _) a b h).2, fun i ↦ hb i (mem_univ _)⟩

/-- Vertices at distance `d` from the terminal level must lie in this part. -/
def side {V : Type*} (P Y : Finset V) (d : ℕ) := if d % 2 = 0 then Y else P

open scoped Classical in
private theorem degree_side {V : Type*} {G : SimpleGraph V} {P Y : Finset V} {B : ℕ}
    (hP : ∀ p ∈ P, B ≤ (Y.filter (G.Adj p)).card)
    (hY : ∀ y ∈ Y, B ≤ (P.filter (G.Adj y)).card) (d : ℕ) {v : V}
    (hv : v ∈ side P Y (d+1)) : B ≤ ((side P Y d).filter (G.Adj v)).card := by
  by_cases h : d % 2 = 0
  · have h' : (d+1) % 2 ≠ 0 := by omega
    simpa only [side, if_pos h] using hP v (by simpa [side, h'] using hv)
  · have h' : (d+1) % 2 = 0 := by omega
    simpa only [side, if_neg h] using hY v (by simpa [side, h'] using hv)

open scoped Classical in
/-- One alternating arm, grown from its center, reserving all previous vertices. -/
private theorem arm_exists {V : Type*} {G : SimpleGraph V} {P Y : Finset V} {B : ℕ}
    (hP : ∀ p ∈ P, B ≤ (Y.filter (G.Adj p)).card)
    (hY : ∀ y ∈ Y, B ≤ (P.filter (G.Adj y)).card) (d : ℕ) (v : V)
    (hv : v ∈ side P Y d) (S : Finset V) (hS : S.card + d ≤ B) (hvS : v ∈ S) :
    ∃ p : Seq V d, Follows G p ∧ p 0 = v ∧ p (Fin.last d) ∈ Y ∧ Injective p ∧
      ∀ a : Fin d, p a.succ ∉ S := by
  classical
  induction d generalizing v S with
  | zero => exact ⟨fun _ ↦ v, Fin.elim0, rfl, by simpa [side] using hv,
                   fun i j _ ↦ Fin.ext (by omega), Fin.elim0⟩
  | succ d ih =>
    obtain ⟨w, hw, hwS⟩ := exists_mem_notMem_of_card_lt_card
      ((show S.card < B by omega).trans_le (degree_side hP hY d hv))
    obtain ⟨hw, hvw⟩ := mem_filter.mp hw
    have hi := card_insert_le w S
    obtain ⟨q, hq, hq0, hqY, hqi, hqa⟩ := ih w hw (insert w S) (by omega) (mem_insert_self ..)
    have avoid (a : Fin (d+1)) : q a ∉ S := by
      refine Fin.cases ?_ (fun b h ↦ hqa b (mem_insert_of_mem h)) a
      simpa [hq0] using hwS
    refine ⟨Fin.cons v q, ?_, Fin.cons_zero .., ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [hq0] using hvw
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hq j
    · simpa only [Fin.cons_last] using hqY
    · apply Fin.cons_injective_iff.mpr ⟨?_, hqi⟩
      rintro ⟨a, ha⟩; exact avoid a (ha ▸ hvS)
    · intro a; simpa using avoid a

open scoped Classical in
noncomputable def baseSet {I V : Type*} [Fintype I] (h r : V) (c : I → V) :=
  ({h,r} : Finset V) ∪ univ.image c

open scoped Classical in
/-- An injectively labelled tree, except that zero-length arms have no vertices of their own. -/
structure Tree {V : Type*} (G : SimpleGraph V) (h : V) (Y : Finset V) (u m : ℕ) where
  root : V
  center : Fin m → V
  arm : Fin m × Fin m → Seq V u
  root_ne : root ≠ h
  center_inj : Injective center
  center_avoid : ∀ i, center i ∉ ({h,root} : Finset V)
  adjacent : ∀ i, G.Adj root (center i)
  follows : ∀ p, Follows G (arm p)
  start : ∀ p, arm p 0 = center p.1
  ends : ∀ p, arm p (Fin.last u) ∈ Y
  arm_inj : Injective (fun a : (Fin m × Fin m) × Fin u ↦ arm a.1 a.2.succ)
  arm_avoid : ∀ p (a : Fin u), arm p a.succ ∉ baseSet h root center

open scoped Classical in
/-- The vertices reserved by the tree, together with the first hub. -/
noncomputable def Tree.used {V : Type*} {G : SimpleGraph V} {h : V} {Y : Finset V} {u m : ℕ}
    (T : Tree G h Y u m) : Finset V :=
  baseSet h T.root T.center ∪ univ.image (fun a : (Fin m × Fin m) × Fin u ↦ T.arm a.1 a.2.succ)

private theorem baseSet_card {V : Type*} {m : ℕ} (h r : V) (c : Fin m → V) :
    (baseSet h r c).card ≤ 2 + m := by
  classical
  apply (card_union_le ..).trans
  apply Nat.add_le_add (card_le_two ..)
  exact card_image_le.trans (by simp)

theorem Tree.used_card {V : Type*} {G : SimpleGraph V} {h : V} {Y : Finset V} {u m : ℕ}
    (T : Tree G h Y u m) : T.used.card ≤ 2 + m + m * m * u := by
  classical
  apply (card_union_le ..).trans
  apply Nat.add_le_add (baseSet_card ..)
  exact card_image_le.trans (by simp)

private theorem choose_vertices {V : Type*} {s : ℕ} {A : Finset V} (h : s ≤ A.card) :
    ∃ f : Fin s → V, Injective f ∧ ∀ i, f i ∈ A := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card A by simpa using h)
  exact ⟨fun i ↦ e i, Subtype.val_injective.comp e.injective, fun i ↦ (e i).prop⟩

open scoped Classical in
/-- Embed all the padding arms before choosing the first branch class. -/
theorem tree_exists {V : Type*} {G : SimpleGraph V} {P Y : Finset V} {B : ℕ}
    (h : V) (u m : ℕ) (hB : 2 + m + m * m * u + u + 1 ≤ B)
    (hPn : P.Nonempty) (hYn : Y.Nonempty)
    (hP : ∀ p ∈ P, B ≤ (Y.filter (G.Adj p)).card)
    (hY : ∀ y ∈ Y, B ≤ (P.filter (G.Adj y)).card) : Nonempty (Tree G h Y u m) := by
  classical
  have side_size : B ≤ (side P Y (u+1)).card := by
    unfold side
    split
    · obtain ⟨p,hp⟩ := hPn; exact (hP p hp).trans (card_filter_le ..)
    · obtain ⟨y,hy⟩ := hYn; exact (hY y hy).trans (card_filter_le ..)
  obtain ⟨r, hr, hrh⟩ := exists_mem_notMem_of_card_lt_card
    ((show ({h} : Finset V).card < B by simp; omega).trans_le side_size)
  have deg := degree_side hP hY u hr
  let H : Finset V := {h,r}
  let A := (side P Y u).filter (G.Adj r)
  have hAH : m ≤ (A \ H).card := by
    have h1 := card_le_card_sdiff_add_card (s := A) (t := H)
    have h2 : H.card ≤ 2 := card_le_two ..
    change B ≤ A.card at deg
    omega
  obtain ⟨c, hc, hcA⟩ := choose_vertices hAH
  have hic i := mem_sdiff.mp (hcA i)
  have hic' i := mem_filter.mp (hic i).1
  let Z := baseSet h r c
  let ev (_ : Fin m × Fin m) (p : Seq V u) (a : Fin u) := p a.succ
  let ok (i : Fin m × Fin m) (p : Seq V u) := Follows G p ∧ p 0 = c i.1 ∧ p (Fin.last u) ∈ Y
  let : Nonempty (Seq V u) := ⟨fun _ ↦ h⟩
  obtain ⟨arm, ha, hij, havo⟩ := blocks Z ev ok (by
    intro i S hZS hSc
    have hZ := baseSet_card h r c
    change Z.card ≤ 2 + m at hZ
    simp only [Fintype.card_prod, Fintype.card_fin] at hSc
    have hci : c i.1 ∈ Z := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    obtain ⟨p, hp, hp0, hpY, hpi, hpS⟩ := arm_exists hP hY u (c i.1) (hic' i.1).1 S
      (by omega) (hZS hci)
    exact ⟨p, ⟨hp, hp0, hpY⟩, hpi.comp (Fin.succ_injective _), hpS⟩)
  exact ⟨⟨r, c, arm, by simpa using hrh, hc, fun i ↦ (hic i).2,
    fun i ↦ (hic' i).2, fun i ↦ (ha i).1, fun i ↦ (ha i).2.1,
    fun i ↦ (ha i).2.2, hij, havo⟩⟩

open scoped Classical in
/-- One incidence-averaging step. For some partner, at least `d` labels survive. -/
private theorem average {V I : Type*} (X : Finset V) (A : Finset I) (R : V → I → Prop)
    (K d : ℕ) (hK : 0 < K) (hX : X.Nonempty) (hA : K * d ≤ A.card)
    (hd : ∀ i ∈ A, X.card ≤ K * (X.filter (fun x ↦ R x i)).card) :
    ∃ x ∈ X, d ≤ (A.filter (R x)).card := by
  classical
  have doubleCount : (∑ i ∈ A, (X.filter fun x ↦ R x i).card) =
      ∑ x ∈ X, (A.filter (R x)).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R).symm
  apply exists_le_of_sum_le (f := fun _ ↦ d) (g := fun x ↦ (A.filter (R x)).card) hX
  simp only [sum_const, nsmul_eq_mul]
  apply Nat.le_of_mul_le_mul_left _ hK
  calc
    K * (X.card * d) = K * d * X.card := by ring
    _ ≤ A.card * X.card := Nat.mul_le_mul_right _ hA
    _ = ∑ _ ∈ A, X.card := by simp
    _ ≤ ∑ i ∈ A, K * (X.filter fun x ↦ R x i).card := sum_le_sum hd
    _ = _ := by rw [← mul_sum, doubleCount]

open scoped Classical in
/-- Choose distinct partners outside a prescribed finite set, retaining a positive fraction
of the labels at every step. Labels need not correspond to distinct vertices. -/
theorem partners {V I : Type*} (X : Finset V) (R : V → I → Prop) (e : ℕ) (he : 0 < e)
    (hd : ∀ i, X.card ≤ e * (X.filter (fun x ↦ R x i)).card)
    (n target : ℕ) (Z : Finset V) (A : Finset I)
    (hSpare : 2 * e * (Z.card + n + 1) ≤ X.card)
    (hA : (2 * e)^n * target ≤ A.card) :
    ∃ f : Fin n → V, Injective f ∧ (∀ i, f i ∈ X ∧ f i ∉ Z) ∧
      ∃ L : Finset I, L ⊆ A ∧ target ≤ L.card ∧ ∀ i ∈ L, ∀ j, R (f j) i := by
  classical
  induction n generalizing Z A with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, A, Subset.rfl,
                   by simpa using hA, fun _ _ j ↦ j.elim0⟩
  | succ n ih =>
    let K := 2 * e
    have hK : 0 < K := by dsimp [K]; positivity
    have hZ0 : Z.card < X.card := by
      have := (Nat.le_mul_of_pos_left _ hK).trans hSpare
      omega
    have hZ1 : K * Z.card ≤ X.card :=
      (Nat.mul_le_mul_left K (show Z.card ≤ Z.card + (n+1) + 1 by omega)).trans hSpare
    have hX' : (X \ Z).Nonempty := by
      obtain ⟨x,hx,hxz⟩ := exists_mem_notMem_of_card_lt_card hZ0
      exact ⟨x, mem_sdiff.mpr ⟨hx,hxz⟩⟩
    have hd' (i : I) : (X \ Z).card ≤ K * ((X \ Z).filter (fun x ↦ R x i)).card := by
      apply (card_le_card sdiff_subset).trans
      have eqf : ((X.filter fun x ↦ R x i) \ Z) = ((X \ Z).filter fun x ↦ R x i) := by
        ext x; simp only [mem_sdiff, mem_filter]; tauto
      have hdiff := card_le_card_sdiff_add_card (s := X.filter fun x ↦ R x i) (t := Z)
      rw [eqf] at hdiff
      have hh := (hd i).trans (Nat.mul_le_mul_left e hdiff)
      dsimp only [K] at hZ1 ⊢
      nlinarith only [hh, hZ1]
    have hA' : K * (K^n * target) ≤ A.card := by
      simpa only [K, pow_succ', mul_assoc] using hA
    obtain ⟨x,hx,hcnt⟩ := average (X \ Z) A R K (K^n * target) hK hX' hA' (fun i _ ↦ hd' i)
    have hSpare' : K * ((insert x Z).card + n + 1) ≤ X.card := by
      apply le_trans _ hSpare; apply Nat.mul_le_mul_left
      have := card_insert_le x Z; omega
    obtain ⟨f,hfi,hf,L,hLA,hL,hrel⟩ := ih (insert x Z) (A.filter (R x)) hSpare' hcnt
    refine ⟨Fin.cons x f, Fin.cons_injective_iff.mpr ⟨?_, hfi⟩, ?_, L,
      hLA.trans (filter_subset ..), hL, ?_⟩
    · rintro ⟨j,hj⟩; exact (hf j).2 (hj ▸ mem_insert_self ..)
    · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.cons_zero] using mem_sdiff.mp hx
      · simpa only [Fin.cons_succ] using ⟨(hf j).1, fun h ↦ (hf j).2 (mem_insert_of_mem h)⟩
    · intro i hi j; refine Fin.cases ?_ (fun t ↦ ?_) j
      · simpa only [Fin.cons_zero] using (mem_filter.mp (hLA hi)).2
      · simpa only [Fin.cons_succ] using hrel i hi t

/-- If more than `2*s*m` labels survive in an `m` by `m` grid, we can keep `s`
rows and select `s` distinct surviving labels in each such row. -/
theorem rows {m s : ℕ} (L : Finset (Fin m × Fin m)) (hL : 2*s*m < L.card) :
    ∃ r : Fin s → Fin m, Injective r ∧ ∃ c : Fin s → Fin s → Fin m,
      (∀ j, Injective (c j)) ∧ ∀ j i, (r j, c j i) ∈ L := by
  classical
  let row (r : Fin m) := univ.filter (fun c : Fin m ↦ (r,c) ∈ L)
  let A := univ.filter (fun r : Fin m ↦ s ≤ (row r).card)
  have hsum : L.card = ∑ r, (row r).card := by
    calc
      L.card = ∑ p : Fin m × Fin m, if p ∈ L then 1 else 0 := by simp
      _ = ∑ r, ∑ c, if (r,c) ∈ L then 1 else 0 := Fintype.sum_prod_type _
      _ = _ := by simp [row, sum_boole]
  have hcount : s ≤ A.card := by
    by_contra! h
    have hle : L.card ≤ A.card * m + m * s := by
      calc
        L.card = _ := hsum
        _ ≤ ∑ r : Fin m, ((if r ∈ A then m else 0) + s) := by
          apply sum_le_sum; intro r _
          by_cases hr : r ∈ A
          · rw [if_pos hr]
            have hrm : (row r).card ≤ m := (card_filter_le ..).trans (by simp)
            omega
          · rw [if_neg hr]
            have hrs : ¬ s ≤ (row r).card := fun h ↦ hr (mem_filter.mpr ⟨mem_univ _,h⟩)
            omega
        _ = _ := by rw [sum_add_distrib, sum_ite_mem_eq]; simp
    nlinarith only [hle, hL, Nat.mul_le_mul_right m h.le]
  obtain ⟨r,hri,hr⟩ := choose_vertices hcount
  have hc (j : Fin s) := choose_vertices ((mem_filter.mp (hr j)).2 : s ≤ (row (r j)).card)
  choose c hci hcm using hc
  exact ⟨r,hri,c,hci, fun j i ↦ (mem_filter.mp (hcm j i)).2⟩

/-- Interior positions, as indexed in `DoubleHub.inj`. -/
def mid {V : Type*} {d : ℕ} (p : Seq V d) (i : Fin (d-1)) : V :=
  p ⟨i.val+1, by have := i.isLt; omega⟩

/-- Follow a rich path to its endpoint, then follow a padding arm in reverse. -/
def join {V : Type*} {l u : ℕ} (p : Seq V l) (q : Seq V u) : Seq V (l+u) :=
  fun i ↦ if h : i.val < l then p ⟨i.val, by omega⟩ else q ⟨l+u-i.val, by omega⟩

private theorem join_left {V : Type*} {l u : ℕ} {p : Seq V l} {q : Seq V u}
    (end_eq : p (Fin.last l) = q (Fin.last u)) (i : Fin (l+u+1)) (hi : i.val ≤ l) :
    join p q i = p ⟨i.val, by omega⟩ := by
  unfold join
  split
  · rfl
  · rename_i h
    have he : i.val = l := by omega
    simp only [he, Nat.add_sub_cancel_left]
    exact end_eq.symm

private theorem join_right {V : Type*} {l u : ℕ} (p : Seq V l) (q : Seq V u)
    (i : Fin (l+u+1)) (hi : l ≤ i.val) : join p q i = q ⟨l+u-i.val, by omega⟩ :=
  dif_neg (Nat.not_lt.mpr hi)

private theorem join_follows {V : Type*} {G : SimpleGraph V} {l u : ℕ} {p : Seq V l} {q : Seq V u}
    (hp : Follows G p) (hq : Follows G q) (he : p (Fin.last l) = q (Fin.last u)) :
    Follows G (join p q) := by
  intro i
  by_cases h : i.val < l
  · rw [join_left he _ (by simpa using h.le), join_left he _ (by simpa using h)]
    exact hp ⟨i.val,h⟩
  · rw [join_right _ _ _ (by simpa using Nat.le_of_not_lt h),
        join_right _ _ _ (by simp only [Fin.val_succ]; omega)]
    let j : Fin u := ⟨l+u-(i.val+1), by have := i.isLt; omega⟩
    have eqj : (⟨l+u-i.castSucc.val, by simp; omega⟩ : Fin (u+1)) = j.succ := by
      apply Fin.ext; simp [j]; have := i.isLt; omega
    rw [eqj]
    exact (hq j).symm

/-- Dispatch each interior position of a joined path to its original allocated block. -/
private def slot {A : Type*} (l u : ℕ) (a : A × Fin (l+u-1)) :
    (A × Fin (l-1)) ⊕ (A × Fin u) :=
  if h : a.2.val+1 < l then .inl (a.1, ⟨a.2.val, by omega⟩)
  else .inr (a.1, ⟨l+u-(a.2.val+1)-1, by have := a.2.isLt; omega⟩)

private theorem slot_inj {A : Type*} (l u : ℕ) : Injective (slot (A := A) l u) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  by_cases hi : i.val + 1 < l <;> by_cases hj : j.val + 1 < l <;>
    simp [slot, hi, hj] at he
  · exact Prod.ext he.1 (Fin.ext he.2)
  · exact Prod.ext he.1 (Fin.ext (by change i.val = j.val; have := i.isLt; have := j.isLt; omega))

private theorem mid_join {V A : Type*} {l u : ℕ} (p : A → Seq V l) (q : A → Seq V u)
    (a : A × Fin (l+u-1)) : mid (join (p a.1) (q a.1)) a.2 =
      Sum.elim (fun z : A × Fin (l-1) ↦ mid (p z.1) z.2)
        (fun z : A × Fin u ↦ q z.1 z.2.succ) (slot l u a) := by
  by_cases h : a.2.val+1 < l
  · simp [mid, join, slot, h]
  · simp only [mid, join, slot, dif_neg h, Sum.elim_inr]
    congr 1
    apply Fin.ext; simp only [Fin.val_succ]; have := a.2.isLt; omega

/-- Route each edge through its assigned arm, reserving all old vertices and all earlier
rich path interiors. The slot map certifies injectivity after concatenation. -/
theorem finish {V : Type*} {G : SimpleGraph V} {h : V} {Y : Finset V} {u m l s B : ℕ}
    (T : Tree G h Y u m) (hl : 1 ≤ l) (x : Fin s → V) (hxi : Injective x)
    (hxh : ∀ i, G.Adj h (x i)) (hxt : ∀ i, x i ∉ T.used)
    (r : Fin s → Fin m) (hri : Injective r) (c : Fin s → Fin s → Fin m)
    (hci : ∀ j, Injective (c j))
    (hrich : ∀ i j, Rich G l B (x i) (T.arm (r j,c j i) (Fin.last u)))
    (hB : T.used.card + s + s*s*(l-1) ≤ B) : Nonempty (DoubleHub G (l+u) s) := by
  classical
  let label (a : Fin s × Fin s) := (r a.2, c a.2 a.1)
  have label_inj : Injective label := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hj : j = j' := hri (congrArg Prod.fst he)
    subst j'
    exact Prod.ext (hci _ (congrArg Prod.snd he)) rfl
  let q (a : Fin s × Fin s) := T.arm (label a)
  let S := T.used ∪ univ.image x
  have hSc : S.card ≤ T.used.card + s :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
  let ok (a : Fin s × Fin s) (p : Seq V l) :=
    Follows G p ∧ p 0 = x a.1 ∧ p (Fin.last l) = q a (Fin.last u)
  let : Nonempty (Seq V l) := ⟨fun _ ↦ h⟩
  obtain ⟨p,hp,hpi,hpa⟩ := blocks (I := Fin s × Fin s) S (fun _ ↦ @mid V l) ok (by
    intro a W _ hW
    simp only [Fintype.card_prod, Fintype.card_fin] at hW
    obtain ⟨p,hp,hi,h0,h1,hav⟩ := hrich a.1 a.2 W (by omega)
    refine ⟨p, ⟨hp,h0,h1⟩, ?_, ?_⟩
    · intro i j hij
      apply Fin.ext
      have eqv := congrArg Fin.val (hi hij)
      change i.val + 1 = j.val + 1 at eqv
      omega
    · intro i; apply hav <;> dsimp <;> have := i.isLt <;> omega)
  let Z := baseSet h T.root T.center ∪ univ.image x
  have hZS : Z ⊆ S := union_subset_union_left (by exact subset_union_left)
  have qmem (a : (Fin s × Fin s) × Fin u) : q a.1 a.2.succ ∈ T.used :=
    mem_union_right _ (mem_image_of_mem (a := (label a.1,a.2)) _ (mem_univ _))
  have qi : Injective (fun a : (Fin s × Fin s) × Fin u ↦ q a.1 a.2.succ) :=
    T.arm_inj.comp (label_inj.prodMap injective_id)
  have qavoid (a : (Fin s × Fin s) × Fin u) : q a.1 a.2.succ ∉ Z := by
    intro hz; rcases mem_union.mp hz with hbase | hxs
    · exact T.arm_avoid (label a.1) a.2 hbase
    · obtain ⟨i,_,hi⟩ := mem_image.mp hxs
      exact hxt i (hi ▸ qmem a)
  let allocated := Sum.elim (fun a : (Fin s × Fin s) × Fin (l-1) ↦ mid (p a.1) a.2)
                        (fun a : (Fin s × Fin s) × Fin u ↦ q a.1 a.2.succ)
  have alloc_inj : Injective allocated :=
    hpi.sumElim qi (fun a b hab ↦ hpa a.1 a.2 (hab ▸ mem_union_left _ (qmem b)))
  have alloc_avoid (a) : allocated a ∉ Z := by
    cases a with
    | inl a => exact fun hz ↦ hpa a.1 a.2 (hZS hz)
    | inr a => exact qavoid a
  let route (i j : Fin s) := join (p (i,j)) (q (i,j))
  let interior (a : (Fin s × Fin s) × Fin (l+u-1)) := mid (route a.1.1 a.1.2) a.2
  have disp (a) : interior a = allocated (slot l u a) := mid_join p q a
  have inti : Injective interior := fun a b hab ↦
    slot_inj l u (alloc_inj ((disp a).symm.trans (hab.trans (disp b))))
  have int_avoid (a) : interior a ∉ Z := by rw [disp]; exact alloc_avoid _
  let hub (b : Bool) := bif b then T.root else h
  let branch (d : Bool × Fin s) := bif d.1 then T.center (r d.2) else x d.2
  have hub_mem (b) : hub b ∈ ({h,T.root} : Finset V) := by cases b <;> simp [hub]
  have hub_base (b) : hub b ∈ baseSet h T.root T.center := mem_union_left _ (hub_mem b)
  have center_base (j) : T.center (r j) ∈ baseSet h T.root T.center :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have branch_mem (d) : branch d ∈ Z := by
    rcases d with ⟨b,j⟩; cases b
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    · exact mem_union_left _ (center_base j)
  have hb_disj (b d) : hub b ≠ branch d := by
    rcases d with ⟨d,i⟩; cases d
    · intro he; change hub b = x i at he; exact hxt i (he ▸ mem_union_left _ (hub_base b))
    · intro he; change hub b = T.center (r i) at he; exact T.center_avoid (r i) (he ▸ hub_mem b)
  have xc_disj (i j) : x i ≠ T.center (r j) := fun he ↦ hxt i (he ▸ mem_union_left _ (center_base j))
  have hubi : Injective hub := by
    intro a b he; cases a <;> cases b <;> first | rfl | exact (T.root_ne he).elim | exact (T.root_ne he.symm).elim
  have bri : Injective branch := by
    rintro ⟨b,i⟩ ⟨d,j⟩ he
    cases b <;> cases d
    · exact Prod.ext rfl (hxi he)
    · exact (xc_disj i j he).elim
    · exact (xc_disj j i he.symm).elim
    · exact Prod.ext rfl (hri (T.center_inj he))
  refine ⟨{ hub := hub, branch := branch, route := route, adj_hub := ?_, follows := ?_,
            start := ?_, finish := ?_, inj := ?_ }⟩
  · intro b i; cases b
    · exact hxh i
    · exact T.adjacent _
  · intro i j; exact join_follows (hp (i,j)).1 (T.follows _) (hp (i,j)).2.2
  · intro i j
    change join _ _ 0 = x i
    simpa [join, show 0 < l by omega] using (hp (i,j)).2.1
  · intro i j
    change join _ _ (Fin.last _) = T.center (r j)
    rw [join_right _ _ _ (by simp)]
    have hz (hz : 0 < u+1) : (⟨0,hz⟩ : Fin (u+1)) = 0 := Fin.ext (by simp)
    simp only [Fin.val_last, Nat.sub_self, hz]
    exact T.start (label (i,j))
  · apply hubi.sumElim
    · apply bri.sumElim inti
      intro d a he; exact int_avoid a (he ▸ branch_mem d)
    · intro b z he
      cases z with
      | inl d => exact hb_disj b d he
      | inr a => change hub b = interior a at he; exact int_avoid a (he ▸ mem_union_left _ (hub_base b))

end Pad

open scoped Classical in
/-- A rich common-neighbor relation and two-sided degree suffice to pad the rich paths to
length `k`. No disjointness between `X`, `P` and `Y` is assumed. -/
theorem heavy_pad (k s l E : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (hub0 : V) (X P Y : Finset V),
      B ≤ X.card → P.Nonempty → Y.Nonempty → (∀ x ∈ X, G.Adj hub0 x) →
      (∀ p ∈ P, B ≤ (Y.filter (G.Adj p)).card) →
      (∀ y ∈ Y, B ≤ (P.filter (G.Adj y)).card) →
      (∀ y ∈ Y, X.card ≤ E * (X.filter (fun x ↦ Rich G l B x y)).card) →
      Nonempty (DoubleHub G k s) := by
  classical
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hlk
  let e := E+1
  let m := (2*e)^s * (2*s+1)
  let cap := 2 + m + m*m*u
  let B := (cap+u+1) + 2*e*(cap+s+1) + (cap+s+s*s*(l-1))
  refine ⟨B, ?_⟩
  intro V _ G h X P Y hX hPn hYn hAdj hP hY hd
  have ht : 2 + m + m*m*u + u + 1 ≤ B := by change cap+u+1 ≤ B; dsimp only [B]; omega
  obtain ⟨T⟩ := Pad.tree_exists h u m ht hPn hYn hP hY
  have hT : T.used.card ≤ cap := T.used_card
  let R (v : V) (a : Fin m × Fin m) := Rich G l B v (T.arm a (Fin.last u))
  have hdeg (a) : X.card ≤ e * (X.filter (fun v ↦ R v a)).card :=
    (hd _ (T.ends a)).trans (Nat.mul_le_mul_right _ (by dsimp [e]; omega))
  have spare : 2*e*(T.used.card+s+1) ≤ X.card := by
    apply le_trans _ hX
    calc
      _ ≤ 2*e*(cap+s+1) := by gcongr
      _ ≤ _ := by dsimp only [B]; omega
  have total : (2*e)^s * ((2*s+1)*m) ≤ (univ : Finset (Fin m × Fin m)).card := by
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.mul_assoc]
    exact le_rfl
  obtain ⟨x,hxi,hx,L,_,hlarge,hgood⟩ :=
    Pad.partners X R e (by dsimp [e]; omega) hdeg s _ T.used univ spare total
  have hm : 0 < m := by dsimp [m,e]; positivity
  have hL : 2*s*m < L.card := by rw [Nat.add_mul, one_mul] at hlarge; omega
  obtain ⟨r,hri,c,hci,hrow⟩ := Pad.rows L hL
  exact Pad.finish T hl x hxi (fun i ↦ hAdj _ (hx i).1) (fun i ↦ (hx i).2) r hri c hci
    (fun i j ↦ hgood _ (hrow j i) i) (by dsimp only [B]; omega)

end Erdos571.Heavy
