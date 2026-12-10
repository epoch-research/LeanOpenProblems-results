import Submission.Proof.HeightCalibrateTable

/-! A range seed using only the two measured roles. Peeling the *same* list
of physical pins for both roles is sufficient. -/
namespace HeightCalibrate
open Finset Slots
noncomputable section
open scoped Classical
variable {I E : Type*}

/-- A disjoint peeling ledger; the number of tests is bounded even though the
curves can depend on all the ordinary positions. -/
theorem peel (bad : Finset I → Prop) (n L : ℕ) (hn : 0 < n) (V : Finset I) :
    ∃ F : Finset (Finset I), F.card*n ≤ L*V.card ∧ (∀ A ∈ F, bad A) ∧
      F.biUnion id ⊆ V ∧ ∀ U ⊆ V \ F.biUnion id, n ≤ L*U.card → ¬bad U := by
  by_cases stop : ∀ U ⊆ V, n ≤ L*U.card → ¬bad U
  · exact ⟨∅,by simp,by simp,by simp,by simpa using stop⟩
  push Not at stop; obtain ⟨U,sub,large,wall⟩ := stop
  have pos : 0 < U.card := by by_contra! h; simp [Nat.le_zero.mp h] at large; omega
  have eq := card_sdiff_add_card_eq_card sub
  have lt : (V \ U).card < V.card := by omega
  obtain ⟨F,fc,fb,fs,fr⟩ := peel bad n L hn (V \ U)
  refine ⟨insert U F,?_,?_,?_,?_⟩
  · calc (insert U F).card*n ≤ (F.card+1)*n := Nat.mul_le_mul_right _ (card_insert_le ..)
         _ ≤ L*((V \ U).card+U.card) := by rw [add_mul,one_mul,mul_add]; omega
         _ = _ := by rw [eq]
  · intro A ha; rcases mem_insert.mp ha with rfl|h; exact wall; exact fb _ h
  · rw [biUnion_insert]; exact union_subset sub (fs.trans sdiff_subset)
  · intro A ha; apply fr A; intro x hx; have := ha hx; simp_all [biUnion_insert]
termination_by V.card

/-- `row,col` is one simple projection. Uniform finite rectangle price on two
lists contained in degree-two walls; no restriction on the third label. -/
def WallPrice (bad : Finset I → Prop) (row col : E → I) (M : Finset E) (price : ℕ) :=
  ∀ A B, bad A → bad B → (M.filter fun e => row e ∈ A ∧ col e ∈ B).card ≤ price

theorem WallPrice.mono {bad : Finset I → Prop} {row col : E → I} {S M : Finset E} {p : ℕ}
    (h : WallPrice bad row col S p) (sub : M ⊆ S) : WallPrice bad row col M p :=
  fun A B a b => (card_le_card (filter_subset_filter _ sub)).trans (h A B a b)

private theorem peel_bill {bad : Finset I → Prop} {row col : E → I} {M : Finset E} {p : ℕ}
    (h : WallPrice bad row col M p) (F : Finset (Finset I)) (hf : ∀ A ∈ F, bad A) :
    (M.filter fun e => row e ∈ F.biUnion id ∧ col e ∈ F.biUnion id).card ≤ F.card*F.card*p := by
  let cell (ab : Finset I × Finset I) := M.filter fun e => row e ∈ ab.1 ∧ col e ∈ ab.2
  have sub : (M.filter fun e => row e ∈ F.biUnion id ∧ col e ∈ F.biUnion id) ⊆ (F ×ˢ F).biUnion cell := by
    intro e he; obtain ⟨hm,hr,hc⟩ := mem_filter.mp he
    obtain ⟨A,ha,hr⟩ := mem_biUnion.mp hr; obtain ⟨B,hb,hc⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨hm,hr,hc⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := F ×ˢ F) (g := fun _ => p) (fun ab hab => h _ _ (hf _ (mem_product.mp hab).1) (hf _ (mem_product.mp hab).2))

structure Anchors (row col : E → I) (M : Finset E) (bad : Finset I → Prop) (n L : ℕ) where
  a : I
  b : I
  c : I
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  rows : Finset I
  many : n ≤ L*rows.card
  full : ¬bad rows
  adj : ∀ i ∈ rows, ∀ v ∈ ({a,b,c} : Finset I), ∃ e ∈ M, row e = i ∧ col e = v

def seedDen (D : ℕ) := (16*D)^4

/-- Three different columns by repeated averaging on high-degree residual rows.
The constants depend on the original measured density, not on any wall. -/
private theorem extract {D : ℕ} {row col : E → I} {M : Finset E} {V U : Finset I} {bad : Finset I → Prop}
    (inj : Function.Injective fun e => (row e,col e)) (rows : ∀ e ∈ M, row e ∈ U) (sub : U ⊆ V)
    (cols : ∀ e ∈ M, col e ∈ V) (full : ∀ A ⊆ U, V.card ≤ seedDen D*A.card → ¬bad A)
    (hn : 64*D ≤ V.card) (hD : 0 < D) (dense : V.card*V.card ≤ 4*D*M.card) :
    Nonempty (Anchors row col M bad V.card (seedDen D)) := by
  let n := V.card; let B := 16*D
  let deg (v : I) := (fib M row v).card
  let R := U.filter fun i => n ≤ 8*D*deg i
  have injc (i : I) : Set.InjOn col ↑(fib M row i) := fun _ he _ hf h => inj (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h)
  have cap (i : I) : deg i ≤ n := card_le_card_of_injOn col (fun _ h => cols _ (mem_filter.mp h).1) (injc i)
  have mass : n ≤ 8*D*R.card := by
    have low := sum_le_sum (s := U \ R) (f := fun i => 8*D*deg i) (g := fun _ => n) (by
      intro i hi; obtain ⟨hu,hr⟩ := mem_sdiff.mp hi; exact le_of_lt (lt_of_not_ge (fun h => hr (mem_filter.mpr ⟨hu,h⟩))))
    have high := sum_le_sum (s := R) (g := fun _ => n) (fun i _ => cap i)
    rw [← mul_sum,sum_const,nsmul_eq_mul] at low; rw [sum_const,nsmul_eq_mul] at high
    change (∑ i ∈ R, deg i) ≤ R.card*n at high
    have hsum := sum_sdiff (s₁ := R) (s₂ := U) (f := deg) (filter_subset ..)
    have sum := sum_fib M row U rows; change ∑ i ∈ U, deg i = M.card at sum
    have un : (U \ R).card ≤ n := card_le_card (sdiff_subset.trans sub)
    have lo : 8*D*(∑ i ∈ U \ R, deg i) ≤ n*n := low.trans (Nat.mul_le_mul_right n un)
    apply Nat.le_of_mul_le_mul_right (c := n) _ (by dsimp [n]; omega)
    change n*n ≤ _ at dense
    calc n*n ≤ 8*D*(∑ i ∈ R, deg i) := by nlinarith only [lo,dense,congrArg (8*D*·) (hsum.trans sum)]
         _ ≤ (8*D*R.card)*n := by simpa only [mul_assoc] using Nat.mul_le_mul_left (8*D) high
  let adj (i v : I) := ∃ e ∈ M, row e = i ∧ col e = v
  have select (A : Finset I) (ha : A ⊆ R) (pos : 0 < A.card) (X : Finset I) (cx : X.card ≤ 2) :
      ∃ v ∈ V \ X, A.card ≤ B*(A.filter (adj · v)).card := by
    have lower (i : I) (hi : i ∈ A) : n ≤ B*((V \ X).filter (adj i)).card := by
      have dg := (mem_filter.mp (ha hi)).2
      have h := cover₂ (S := (fib M row i).image col) (A := X) (B := (V \ X).filter (adj i)) (by
        intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; have hh := mem_filter.mp he
        by_cases h : col e ∈ X; exact Or.inl h
        exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨cols _ hh.1,h⟩,e,hh.1,hh.2,rfl⟩))
      rw [card_image_of_injOn (injc i)] at h; change deg i ≤ _ at h
      change n ≤ 8*D*deg i at dg
      dsimp [B]; change 64*D ≤ n at hn
      nlinarith only [dg,hn,Nat.mul_le_mul_left (8*D) (h.trans (Nat.add_le_add_right cx _))]
    have vn : (V \ X).Nonempty := card_pos.mp (by
      have h := cover₂ (S := V) (A := V \ X) (B := X) (by intro i hi; by_cases hx : i ∈ X <;> simp [hi,hx]); omega)
    obtain ⟨v,hv,best⟩ := (V \ X).exists_max_image (fun v => (A.filter (adj · v)).card) vn
    refine ⟨v,hv,?_⟩
    have lo := sum_le_sum lower; have hi := sum_le_sum best
    rw [sum_const,nsmul_eq_mul,← mul_sum] at lo; rw [sum_const,nsmul_eq_mul] at hi
    have bal := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := V \ X) adj
    simp only [bipartiteAbove,bipartiteBelow] at bal
    rw [bal] at lo
    have z := lo.trans (Nat.mul_le_mul_left B (hi.trans (Nat.mul_le_mul_right _ (card_le_card (sdiff_subset : V \ X ⊆ V)))))
    apply Nat.le_of_mul_le_mul_right (c := n) _ (by dsimp [n]; omega)
    change A.card*n ≤ B*(n*(A.filter (adj · v)).card) at z; simpa only [mul_assoc,mul_left_comm,mul_comm] using z
  have positive {x y z : ℕ} (lo : 0 < x) (hi : x ≤ y*z) : 0 < z := by
    by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at hi; omega
  have pR := positive (show 0 < n by dsimp [n]; omega) mass
  obtain ⟨a,_,ha⟩ := select R Subset.rfl pR ∅ (by simp)
  let A := R.filter (adj · a)
  have pA : 0 < A.card := positive pR ha
  obtain ⟨b,hb,hb'⟩ := select A (filter_subset ..) pA {a} (by simp)
  let B' := A.filter (adj · b)
  have pB : 0 < B'.card := positive pA hb'
  obtain ⟨c,hc,hc'⟩ := select B' ((filter_subset ..).trans (filter_subset ..)) pB {a,b} (card_le_two)
  let C := B'.filter (adj · c)
  have many : n ≤ seedDen D*C.card := by
    change R.card ≤ B*A.card at ha; change A.card ≤ B*B'.card at hb'; change B'.card ≤ B*C.card at hc'
    have ge : 8*D ≤ B := by dsimp [B]; omega
    calc n ≤ B*R.card := mass.trans (Nat.mul_le_mul_right _ ge)
         _ ≤ B*(B*(B*(B*C.card))) := Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left _ (hb'.trans (Nat.mul_le_mul_left _ hc'))))
         _ = _ := by dsimp [B,seedDen]; ring
  have hba : b ≠ a := by simpa using (mem_sdiff.mp hb).2
  have hcab : c ≠ a ∧ c ≠ b := by simpa using (mem_sdiff.mp hc).2
  refine ⟨⟨a,b,c,hba.symm,hcab.1.symm,hcab.2.symm,C,many,full C ?_ many,?_⟩⟩
  · exact (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..)))
  · intro i hi v hv; obtain ⟨hb,ic⟩ := mem_filter.mp hi; obtain ⟨ha,ib⟩ := mem_filter.mp hb
    have ia := (mem_filter.mp ha).2; simp only [mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl|rfl <;> assumption

/-- Finite form of the density seed lemma. `price` is the permitted physical
(two specified carriers, third pin free) input. -/
theorem rangeSeed {D : ℕ} (T : Slots I E) (M : Finset E) (bad : Finset I → Prop) (price : ℕ)
    (wall : WallPrice bad T.q T.r M price) (hd : 0 < D) (large : 64*D ≤ T.pins.card)
    (dense : T.pins.card^2 ≤ D*M.card) (sparse : 2*D*(seedDen D)^2*price ≤ T.pins.card^2) :
    Nonempty (Anchors T.q T.r M bad T.pins.card (seedDen D)) ∨
    Nonempty (Anchors T.r T.q M bad T.pins.card (seedDen D)) := by
  let V := T.pins; let n := V.card; let L := seedDen D
  have hn : 0 < n := by dsimp [n,V]; omega
  obtain ⟨F,hf,fb,_,res⟩ := peel bad n L hn V
  have count : F.card ≤ L := Nat.le_of_mul_le_mul_right hf hn
  let U := V \ F.biUnion id
  let A := M.filter (T.q · ∈ U); let B := M.filter (T.r · ∈ U)
  let C := M.filter fun e => T.q e ∈ F.biUnion id ∧ T.r e ∈ F.biUnion id
  have cov := cover₂ (S := M) (A := A ∪ B) (B := C) (by
    intro e he; obtain ⟨hq,hr⟩ := T.end_mem e; simp only [A,B,C,U,V,mem_union,mem_filter,mem_sdiff,hq,hr,he,true_and]; tauto)
  have ab := card_union_le A B
  have cost : C.card ≤ L^2*price := (peel_bill wall F fb).trans (Nat.mul_le_mul_right _ (by simpa [sq] using Nat.mul_le_mul count count))
  change n^2 ≤ D*M.card at dense; change 2*D*L^2*price ≤ n^2 at sparse
  have ofPart {r c : E → I} (Y : Finset E) (inj : Function.Injective fun e => (r e,c e)) (row : ∀ e ∈ Y, r e ∈ U)
      (col : ∀ e ∈ Y, c e ∈ V) (sub : Y ⊆ M) (h : n*n ≤ 4*D*Y.card) : Nonempty (Anchors r c M bad n L) := by
    obtain ⟨H⟩ := extract (M := Y) inj row sdiff_subset col res large hd h
    exact ⟨{H with adj := fun i hi v hv => by obtain ⟨e,he,k⟩ := H.adj i hi v hv; exact ⟨e,sub he,k⟩}⟩
  have mass := Nat.mul_le_mul_left D (cov.trans (Nat.add_le_add_right ab _)); have cc := Nat.mul_le_mul_left (2*D) cost
  by_cases h : n*n ≤ 4*D*A.card
  · exact Or.inl (ofPart A T.qr_inj (fun _ he => (mem_filter.mp he).2) (fun e _ => (T.end_mem e).2) (filter_subset ..) h)
  · exact Or.inr (ofPart B (fun _ _ he => T.qr_inj (congrArg Prod.swap he)) (fun _ he => (mem_filter.mp he).2)
      (fun e _ => (T.end_mem e).1) (filter_subset ..) (by nlinarith only [mass,cc,sparse,h,dense]))
end
end HeightCalibrate
