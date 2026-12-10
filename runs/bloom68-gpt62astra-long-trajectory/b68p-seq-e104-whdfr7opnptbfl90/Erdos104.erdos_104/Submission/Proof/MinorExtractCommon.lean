import Submission.Proof.HeightCalibrateSeed

/-! # Peeling and common actual rows on a simple side projection

No geometry or field is used here. The number of requested columns, the wall
predicate, and even the peeling denominator can be chosen by a client.
-/
namespace MinorExtract
noncomputable section
open Finset HeightCalibrate HeightCalibrate.Slots
open scoped Classical
variable {I E : Type*}

/-- These busy common rows are diffuse on **every** sufficiently large subset.
`adj` retains the original site keys, not just a cardinality of a projection. -/
structure Common (row col : E → I) (M : Finset E) (bad : Finset I → Prop) (n D L s : ℕ) where
  cols : Finset I
  count : cols.card = s
  rows : Finset I
  many : n ≤ (16*D)^(s+1)*rows.card
  diffuse : ∀ A ⊆ rows, n ≤ L*A.card → ¬bad A
  busy : ∀ i ∈ rows, n ≤ 8*D*(fib M row i).card
  adj : ∀ i ∈ rows, ∀ j ∈ cols, ∃ e ∈ M, row e = i ∧ col e = j

/-- Averaging on high-degree residual rows. At most `s-1` already reserved
columns are excluded at each averaging step. -/
private theorem orient {s D L : ℕ} {row col : E → I} {M : Finset E} {V U : Finset I} {bad : Finset I → Prop}
    (inj : Function.Injective fun e => (row e,col e)) (rows : ∀ e ∈ M, row e ∈ U) (sub : U ⊆ V)
    (cols : ∀ e ∈ M, col e ∈ V) (full : ∀ A ⊆ U, V.card ≤ L*A.card → ¬bad A)
    (hn : 16*D*max 1 s ≤ V.card) (hD : 0 < D) (dense : V.card*V.card ≤ 4*D*M.card) :
    Nonempty (Common row col M bad V.card D L s) := by
  let n := V.card; let B := 16*D
  have npos : 0 < n := (Nat.mul_pos (by omega : 0 < 16*D) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s))).trans_le hn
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
    apply Nat.le_of_mul_le_mul_right (c := n) _ npos
    change n*n ≤ _ at dense
    calc n*n ≤ 8*D*(∑ i ∈ R, deg i) := by nlinarith only [lo,dense,congrArg (8*D*·) (hsum.trans sum)]
         _ ≤ (8*D*R.card)*n := by simpa only [mul_assoc] using Nat.mul_le_mul_left (8*D) high
  let adj (i v : I) := ∃ e ∈ M, row e = i ∧ col e = v
  have select (A : Finset I) (ha : A ⊆ R) (X : Finset I) (cx : X.card < s) :
      ∃ v ∈ V \ X, A.card ≤ B*(A.filter (adj · v)).card := by
    have lower (i : I) (hi : i ∈ A) : n ≤ B*((V \ X).filter (adj i)).card := by
      have dg := (mem_filter.mp (ha hi)).2
      have h := cover₂ (S := (fib M row i).image col) (A := X) (B := (V \ X).filter (adj i)) (by
        intro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; have hh := mem_filter.mp he
        by_cases h : col e ∈ X; exact Or.inl h
        exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨cols _ hh.1,h⟩,e,hh.1,hh.2,rfl⟩))
      rw [card_image_of_injOn (injc i)] at h; change deg i ≤ _ at h
      change n ≤ 8*D*deg i at dg
      dsimp [B]; have hn' : 16*D*s ≤ n := (Nat.mul_le_mul_left _ (le_max_right 1 s)).trans hn
      nlinarith only [dg,hn',Nat.mul_le_mul_left (8*D) (h.trans (Nat.add_le_add_right cx.le _))]
    have vn : (V \ X).Nonempty := card_pos.mp (by
      have sv : s ≤ V.card := (Nat.le_mul_of_pos_left _ (show 0 < 16*D by omega)).trans ((Nat.mul_le_mul_left _ (le_max_right 1 s)).trans hn)
      have h := cover₂ (S := V) (A := V \ X) (B := X) (by intro i hi; by_cases hx : i ∈ X <;> simp [hi,hx]); omega)
    obtain ⟨v,hv,best⟩ := (V \ X).exists_max_image (fun v => (A.filter (adj · v)).card) vn
    refine ⟨v,hv,?_⟩
    have lo := sum_le_sum lower; have hi := sum_le_sum best
    rw [sum_const,nsmul_eq_mul,← mul_sum] at lo; rw [sum_const,nsmul_eq_mul] at hi
    have bal := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := V \ X) adj
    simp only [bipartiteAbove,bipartiteBelow] at bal
    rw [bal] at lo
    have z := lo.trans (Nat.mul_le_mul_left B (hi.trans (Nat.mul_le_mul_right _ (card_le_card (sdiff_subset : V \ X ⊆ V)))))
    apply Nat.le_of_mul_le_mul_right (c := n) _ npos
    change A.card*n ≤ B*(n*(A.filter (adj · v)).card) at z; simpa only [mul_assoc,mul_left_comm,mul_comm] using z
  have chain (t : ℕ) (ht : t ≤ s) : ∃ X A : Finset I, X.card=t ∧ A ⊆ R ∧
      R.card ≤ B^t*A.card ∧ ∀ i ∈ A, ∀ v ∈ X, adj i v := by
    induction t with
    | zero => exact ⟨∅,R,rfl,Subset.rfl,by simp,by simp⟩
    | succ t ih =>
      obtain ⟨X,A,cx,subA,lb,hit⟩ := ih (by omega)
      obtain ⟨v,hv,pick⟩ := select A subA X (by omega)
      refine ⟨insert v X,A.filter (adj · v),by rw [card_insert_of_notMem (mem_sdiff.mp hv).2,cx],
        (filter_subset ..).trans subA,?_,?_⟩
      · simpa only [pow_succ,mul_assoc] using lb.trans (Nat.mul_le_mul_left (B^t) pick)
      · intro i hi j hj; rcases mem_insert.mp hj with rfl|hj
        · exact (mem_filter.mp hi).2
        · exact hit _ (mem_filter.mp hi).1 _ hj
  obtain ⟨X,A,cx,subA,lb,hit⟩ := chain s le_rfl
  have mass' : n ≤ B*R.card := mass.trans (Nat.mul_le_mul_right _ (by dsimp [B]; omega))
  refine ⟨⟨X,cx,A,?_,fun Y hY => full Y (hY.trans (subA.trans (filter_subset ..))),
    fun i hi => (mem_filter.mp (subA hi)).2,hit⟩⟩
  simpa only [pow_succ',mul_assoc,B] using mass'.trans (Nat.mul_le_mul_left B lb)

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

/-- Two-carrier peeling. Set `L ≥ (16D)^(s+1)` if the whole common list
must pass the wall test. The common-row fraction itself is independent of `L`.
Both orientations use only edges of the supplied sublist. -/
theorem diffuse_common {s D L price : ℕ} (V : Finset I) (row col : E → I) (M : Finset E)
    (bad : Finset I → Prop) (inj : Function.Injective fun e => (row e,col e))
    (ends : ∀ e ∈ M, row e ∈ V ∧ col e ∈ V) (wall : WallPrice bad row col M price)
    (hd : 0 < D) (large : 16*D*max 1 s ≤ V.card) (dense : V.card^2 ≤ D*M.card)
    (sparse : 2*D*L^2*price ≤ V.card^2) :
    Nonempty (Common row col M bad V.card D L s) ∨ Nonempty (Common col row M bad V.card D L s) := by
  let n := V.card
  have hn : 0 < n := (Nat.mul_pos (by omega : 0 < 16*D) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 s))).trans_le large
  obtain ⟨F,hf,fb,_,res⟩ := peel bad n L hn V
  have count : F.card ≤ L := Nat.le_of_mul_le_mul_right hf hn
  let U := V \ F.biUnion id
  let A := M.filter (row · ∈ U); let B := M.filter (col · ∈ U)
  let C := M.filter fun e => row e ∈ F.biUnion id ∧ col e ∈ F.biUnion id
  have cov := cover₂ (S := M) (A := A ∪ B) (B := C) (by
    intro e he; obtain ⟨hr,hc⟩ := ends e he; simp only [A,B,C,U,mem_union,mem_filter,mem_sdiff,hr,hc,he,true_and]; tauto)
  have ab := card_union_le A B
  have cost : C.card ≤ L^2*price := (peel_bill wall F fb).trans (Nat.mul_le_mul_right _ (by simpa [sq] using Nat.mul_le_mul count count))
  change n^2 ≤ D*M.card at dense; change 2*D*L^2*price ≤ n^2 at sparse
  have ofPart {r c : E → I} (Y : Finset E) (ij : Function.Injective fun e => (r e,c e)) (hu : ∀ e ∈ Y, r e ∈ U)
      (hv : ∀ e ∈ Y, c e ∈ V) (sub : Y ⊆ M) (h : n*n ≤ 4*D*Y.card) : Nonempty (Common r c M bad n D L s) := by
    obtain ⟨H⟩ := orient ij hu sdiff_subset hv res large hd h
    exact ⟨{H with adj := fun i hi v hv => by obtain ⟨e,he,k⟩ := H.adj i hi v hv; exact ⟨e,sub he,k⟩
                   busy := fun i hi => (H.busy i hi).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))) }⟩
  have mass := Nat.mul_le_mul_left D (cov.trans (Nat.add_le_add_right ab _)); have cc := Nat.mul_le_mul_left (2*D) cost
  by_cases h : n*n ≤ 4*D*A.card
  · exact Or.inl (ofPart A inj (fun _ he => (mem_filter.mp he).2) (fun e he => (ends e (mem_filter.mp he).1).2) (filter_subset ..) h)
  · exact Or.inr (ofPart B (fun _ _ he => inj (congrArg Prod.swap he)) (fun _ he => (mem_filter.mp he).2)
      (fun e he => (ends e (mem_filter.mp he).1).1) (filter_subset ..) (by nlinarith only [mass,cc,sparse,h,dense]))

end
end MinorExtract
