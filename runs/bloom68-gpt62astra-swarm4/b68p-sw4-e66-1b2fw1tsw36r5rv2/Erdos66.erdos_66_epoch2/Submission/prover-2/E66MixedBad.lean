import Submission.E66MixedFiber

/-!
# Restricted normalized mask mass in one coarse block

`range_normalized_le` counts arbitrary bad residues on either endpoint of the
actual ordered pair `(r,n-r)`. `block_normalized_le` works directly in *every*
coarse block, even on cut blocks and for nonperiodic choices of the clip. The
right quotient has a two-element menu; raw endpoint prices never enter twice.
-/

noncomputable section
namespace E66MixedBad
open E66Layout Finset

variable {P : SitePlan} {L : Layout} {s t M n J : ℕ}

/-- A flagged slot is a literal coarse slot, not a virtual sub-slot. -/
structure Flags (L : Layout) where
  tags : Finset ℕ
  repeats : Finset Slot
  pads : Finset Slot
  repeatSlots : repeats ⊆ L.slots
  padSlots : pads ⊆ L.slots
  repAt : Slot → ℕ
  padAt : Slot → ℕ

def Flags.Hit (B : Flags L) (P : SitePlan) (M a : ℕ) : Prop :=
  a%M ∈ B.tags ∨ (∃ u ∈ B.repeats, P.rep u a = B.repAt u) ∨ ∃ u ∈ B.pads, P.pad u a = B.padAt u

def repCost (P : SitePlan) (u : Slot) : ℝ := (P.guard u.bits * P.prime u.bits : ℕ) / (u.radix : ℝ)
def padCost (P : SitePlan) (M : ℕ) (u : Slot) : ℝ := (M : ℝ) / P.guard u.bits

def Flags.cost (B : Flags L) (P : SitePlan) (M : ℕ) : ℝ := (B.tags.card : ℝ)/M +
  (∑ u ∈ B.repeats, repCost P u) + ∑ u ∈ B.pads, padCost P M u

def overhead (L : Layout) : ℝ := 128 ^ L.links.card

private structure Slice (P : SitePlan) (L : Layout) (s t n J : ℕ) (E : Finset (ℕ × ℕ)) : Prop where
  total : ∀ x ∈ E, x.1+x.2=n
  block : ∀ x ∈ E, x.1/L.period=J
  pass : ∀ x ∈ E, Pass P s x.1 ∧ Pass P t x.2

private theorem Slice.mono {E A : Finset (ℕ × ℕ)} (h : Slice P L s t n J E) (hA : A ⊆ E) : Slice P L s t n J A :=
  ⟨fun x hx ↦ h.total x (hA hx),fun x hx ↦ h.block x (hA hx),fun x hx ↦ h.pass x (hA hx)⟩

private def pin (i : I L) (v : ℝ) (j : I L) := if j = i then v else 1

private theorem prod_pin (i : I L) (v : ℝ) : (∏ j, pin i v j) = v := by simp [pin]

private abbrev mass (P : SitePlan) (s t : ℕ) (E : Finset (ℕ × ℕ)) : ℝ := E.card * (price P s * price P t)

private def allPads (P : SitePlan) (u : Slot) := range (P.guard u.bits)
private def allReps (P : SitePlan) (u : Slot) := range (u.radix / (P.guard u.bits * P.prime u.bits) + 1)

private theorem mem_pads (u : Slot) (a : ℕ) : P.pad u a ∈ allPads P u := mem_range.mpr (Nat.mod_lt _ (P.guard_pos _))
private theorem mem_reps (u : Slot) (a : ℕ) : P.rep u a ∈ allReps P u :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (u.value_lt a).le))

private theorem reps_rate (g : Geometry P L s t M) (i : I L) : repCost P (slot i) * (allReps P (slot i)).card ≤ 2 := by
  let u := slot i
  have hW : (0 : ℝ) < u.radix := Nat.cast_pos.mpr u.radix_pos
  have hp : (0 : ℝ) < (P.guard u.bits * P.prime u.bits : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (P.guard_pos _) (P.isPrime _).pos)
  have hw : repCost P u ≤ 1 := (div_le_one hW).2 (by exact_mod_cast g.wide u (slot_mem i))
  calc
    _ = repCost P u * ((u.radix / (P.guard u.bits * P.prime u.bits) : ℕ) + 1 : ℝ) := by simp [allReps,u]
    _ ≤ repCost P u * ((u.radix : ℝ)/(P.guard u.bits * P.prime u.bits : ℕ) + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left Nat.cast_div_le 1) (by unfold repCost; positivity)
    _ = 1 + repCost P u := by unfold repCost; field_simp
    _ ≤ 2 := by linarith

/-- The product-of-wrapper-rates calculation shared by the three flag tests. -/
private theorem rates (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)}
    (h : Slice P L s t n J E) (Z : Finset ℕ) (hZ : Z ⊆ range M) (tag : ∀ x ∈ E, x.1%M ∈ Z)
    (U V : ℕ → I L → Finset ℕ) (α β : I L → ℝ)
    (wraps : ∀ x ∈ E, ∀ i, P.pad (slot i) x.1 ∈ U (x.1%M) i ∧ P.rep (slot i) x.1 ∈ V (x.1%M) i)
    (up : ∀ z ∈ Z, ∀ i, ((U z i).card : ℝ) / P.guard (slot i).bits ≤ α i)
    (vp : ∀ z ∈ Z, ∀ i, repCost P (slot i) * (V z i).card ≤ 2 * β i) :
    mass P s t E ≤ L.period * overhead L * Z.card * ((∏ i, α i) * ∏ i, β i) := by
  classical
  have oh : (32:ℝ)^L.links.card * 2^(Fintype.card (I L)) = overhead L := by
    simp only [I,Fintype.card_sum,Fintype.card_coe,overhead,pow_add,←mul_pow]; norm_num
  unfold mass; rw [card_eq_sum_card_fiberwise tag,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ _ ∈ Z, (L.period * overhead L) * ((∏ i, α i) * ∏ i, β i) := by
      apply sum_le_sum; intro z hz
      let A := E.filter fun x ↦ x.1%M=z
      have h' := h.mono (A := A) (filter_subset ..)
      have hc := card_cell g hu (E := A) (mem_range.mp (hZ hz)) (U z) (V z) h'.total h'.block
        (fun _ hx ↦ (mem_filter.mp hx).2) h'.pass (fun x hx i ↦ by
          obtain ⟨hm,he⟩ := mem_filter.mp hx; simpa only [←he] using wraps x hm i)
      apply hc.trans
      have hr (i : I L) : (P.prime (slot i).bits : ℝ) * (U z i).card * (V z i).card / (slot i).radix ≤ α i * (2*β i) := by
        have he : (P.prime (slot i).bits : ℝ) * (U z i).card * (V z i).card / (slot i).radix =
            ((U z i).card / (P.guard (slot i).bits : ℝ)) * (repCost P (slot i) * (V z i).card) := by
          unfold repCost; push_cast; field_simp [Nat.ne_of_gt (P.guard_pos _)]
        rw [he]; apply mul_le_mul (up z hz i) (vp z hz i) (by unfold repCost; positivity)
        exact le_trans (by positivity) (up z hz i)
      calc
        _ ≤ L.period * (32:ℝ)^L.links.card * ∏ i, α i * (2*β i) :=
          mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ ↦ by positivity) (fun i _ ↦ hr i)) (by positivity)
        _ = _ := by simp only [prod_mul_distrib,prod_const,card_univ,←oh]; ring
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

private def setAt {X : Type*} [DecidableEq X] {Y : Type*} (F : X → Y) (f : X) (v : Y) (i : X) :=
  if i = f then v else F i

/-- Bottom read for the tag; applies even if the repeat being tested is at the bottom. -/
private theorem with_bottom (g : Geometry P L s t M) : ∃ b : I L, ∃ U : ℕ → I L → Finset ℕ,
    (∀ a i, P.pad (slot i) a ∈ U (a%M) i) ∧
    ∀ z < M, ∀ i, ((U z i).card : ℝ)/P.guard (slot i).bits ≤ pin b (1/(M:ℝ)) i := by
  obtain ⟨u,hu,h0,hg,hW⟩ := g.bottom
  obtain ⟨b,rfl⟩ := exists_slot hu
  let U (z : ℕ) := setAt (fun i : I L ↦ allPads P (slot i)) b ((allPads P (slot b)).filter (fun x ↦ x%M=z))
  refine ⟨b,U,?_,?_⟩
  · intro a i; by_cases he : i=b
    · subst i; simp only [U,setAt,if_true,mem_filter]; refine ⟨mem_pads _ _,?_⟩
      rw [Native.pad,E66Slot.pad_tag hg,Slot.value,h0,pow_zero,Nat.div_one,Nat.mod_mod_of_dvd _ hW]
    · simpa [U,setAt,he] using mem_pads (P := P) (slot i) a
  · intro z hz i; by_cases he : i=b
    · subst i; simp only [U,setAt,pin,if_true,allPads]
      have hc := E66Slot.card_mod_blocks 0 (P.guard (slot b).bits / M) hz
      rw [Nat.div_mul_cancel hg,zero_add,Nat.Ico_zero_eq_range] at hc
      rw [hc]; apply (div_le_div_iff₀ (Nat.cast_pos.mpr (P.guard_pos _)) (Nat.cast_pos.mpr g.pos)).2
      rw [one_mul]; exact_mod_cast Nat.div_mul_le_self (P.guard (slot b).bits) M
    · simp [U,setAt,he,allPads,pin,(P.guard_pos _).ne']

private theorem tags_bound (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)}
    (h : Slice P L s t n J E) (Z : Finset ℕ) (hZ : Z ⊆ range M) (tag : ∀ x ∈ E, x.1%M ∈ Z) :
    mass P s t E ≤ L.period * overhead L * (Z.card / (M:ℝ)) := by
  obtain ⟨b,U,hU,up⟩ := with_bottom g
  have hh := rates g hu h Z hZ tag U (fun _ i ↦ allReps P (slot i)) (pin b (1/(M:ℝ))) (fun _ ↦ 1)
    (fun x _ i ↦ ⟨hU x.1 i,mem_reps _ _⟩) (fun z hz ↦ up z (mem_range.mp (hZ hz)))
    (fun _ _ i ↦ by simpa using reps_rate g i)
  simp only [prod_pin,prod_const_one,mul_one] at hh; apply hh.trans_eq; ring

private theorem repeat_bound (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)}
    (h : Slice P L s t n J E) {u : Slot} (hm : u ∈ L.slots) {v : ℕ} (tie : ∀ x ∈ E, P.rep u x.1=v) :
    mass P s t E ≤ L.period * overhead L * repCost P u := by
  obtain ⟨f,rfl⟩ := exists_slot hm
  obtain ⟨b,U,hU,up⟩ := with_bottom g
  let V := setAt (fun i : I L ↦ allReps P (slot i)) f {v}
  have hh := rates g hu h (range M) (fun _ h ↦ h) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ g.pos)) U (fun _ ↦ V)
    (pin b (1/(M:ℝ))) (pin f (repCost P (slot f))) (fun x hx i ↦ ⟨hU x.1 i,by
      by_cases he : i=f
      · subst i; simpa [V,setAt] using tie x hx
      · simpa [V,setAt,he] using mem_reps (P := P) (slot i) x.1⟩)
    (fun z hz ↦ up z (mem_range.mp hz)) (fun _ _ i ↦ by
      by_cases he : i=f
      · subst i; simp only [V,setAt,pin,if_true,card_singleton,Nat.cast_one,mul_one]; linarith [show 0 ≤ repCost P (slot f) by unfold repCost; positivity]
      · simpa [V,setAt,pin,he] using reps_rate g i)
  rw [prod_pin,prod_pin,card_range] at hh; apply hh.trans_eq; field_simp [g.pos.ne']

private theorem pad_bound (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)}
    (h : Slice P L s t n J E) {u : Slot} (hm : u ∈ L.slots) {v : ℕ} (tie : ∀ x ∈ E, P.pad u x.1=v) :
    mass P s t E ≤ L.period * overhead L * padCost P M u := by
  obtain ⟨f,rfl⟩ := exists_slot hm
  let U := setAt (fun i : I L ↦ allPads P (slot i)) f {v}
  have hh := rates g hu h (range M) (fun _ h ↦ h) (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ g.pos)) (fun _ ↦ U)
    (fun _ i ↦ allReps P (slot i)) (pin f (1/(P.guard (slot f).bits:ℝ))) (fun _ ↦ 1) (fun x hx i ↦ ⟨by
      by_cases he : i=f
      · subst i; simpa [U,setAt] using tie x hx
      · simpa [U,setAt,he] using mem_pads (P := P) (slot i) x.1,mem_reps _ _⟩)
    (fun _ _ i ↦ by by_cases he : i=f <;> simp [U,setAt,pin,he,allPads,(P.guard_pos _).ne'])
    (fun _ _ i ↦ by simpa using reps_rate g i)
  simp only [prod_pin,prod_const_one,mul_one,card_range] at hh; apply hh.trans_eq; unfold padCost; ring

private theorem one_side (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)}
    (h : Slice P L s t n J E) (B : Flags L) (hZ : B.tags ⊆ range M) (bad : ∀ x ∈ E, B.Hit P M x.1) :
    mass P s t E ≤ L.period * overhead L * B.cost P M := by
  classical
  let F := ({()} : Finset Unit).disjSum (B.repeats.disjSum B.pads)
  let test : Unit ⊕ (Slot ⊕ Slot) → ℕ × ℕ → Prop
    | .inl _, x => x.1%M ∈ B.tags
    | .inr (.inl u), x => P.rep u x.1 = B.repAt u
    | .inr (.inr u), x => P.pad u x.1 = B.padAt u
  let cost : Unit ⊕ (Slot ⊕ Slot) → ℝ
    | .inl _ => B.tags.card / (M:ℝ)
    | .inr (.inl u) => repCost P u
    | .inr (.inr u) => padCost P M u
  let A i := E.filter (test i)
  have cover : E ⊆ F.biUnion A := by
    intro x hx; apply mem_biUnion.mpr
    have add (i) (hi : i ∈ F) (hh : test i x) : ∃ a ∈ F, x ∈ A a :=
      ⟨i,hi,(mem_filter.mpr ⟨hx,hh⟩ : x ∈ A i)⟩
    rcases bad x hx with hh | ⟨u,hm,hh⟩ | ⟨u,hm,hh⟩
    · exact add (.inl ()) (by simp [F]) hh
    · exact add (.inr (.inl u)) (by simp [F,hm]) hh
    · exact add (.inr (.inr u)) (by simp [F,hm]) hh
  have hc : (E.card:ℝ) ≤ ∑ i ∈ F, ((A i).card : ℝ) := by exact_mod_cast (card_le_card cover).trans card_biUnion_le
  have H (i) (hi : i ∈ F) : mass P s t (A i) ≤ L.period * overhead L * cost i := by
    have hh := h.mono (A := A i) (filter_subset ..)
    have hit (x) (hx : x ∈ A i) : test i x := (mem_filter.mp hx).2
    rcases i with b | (u|u)
    · exact tags_bound g hu hh B.tags hZ hit
    · exact repeat_bound g hu hh (B.repeatSlots (inl_mem_disjSum.mp (inr_mem_disjSum.mp hi))) hit
    · exact pad_bound g hu hh (B.padSlots (inr_mem_disjSum.mp (inr_mem_disjSum.mp hi))) hit
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by unfold price; positivity : 0 ≤ price P s * price P t)
    _ = ∑ i ∈ F, mass P s t (A i) := sum_mul ..
    _ ≤ _ := sum_le_sum H
    _ = _ := by rw [←mul_sum]; simp only [F,cost,sum_disjSum,sum_singleton,Flags.cost,add_assoc]

private theorem partner_block {a b : ℕ} (hn : a+b=n) (hb : a/L.period=J) :
    b/L.period=n/L.period-J ∨ b/L.period=n/L.period-J-1 := by
  have lo : a/L.period + b/L.period ≤ (a+b)/L.period := Nat.div_add_div_le_add_div
  have hi := Nat.add_div_le_div_add_div_add_one a b L.period
  rw [hn,hb] at lo hi
  generalize hy : b/L.period=y at lo hi ⊢
  generalize hz : n/L.period=z at lo hi ⊢
  omega

private theorem both_sides (g : Geometry P L s t M) (hu : Units P s t M n) {E : Finset (ℕ × ℕ)}
    (h : Slice P L s t n J E) (B G : Flags L) (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M)
    (bad : ∀ x ∈ E, B.Hit P M x.1 ∨ G.Hit P M x.2) :
    mass P s t E ≤ L.period * overhead L * (B.cost P M + 2 * G.cost P M) := by
  classical
  let A := E.filter fun x ↦ B.Hit P M x.1
  let R := E.filter fun x ↦ ¬B.Hit P M x.1
  have ha : mass P s t A ≤ _ := one_side g hu (h.mono (filter_subset ..)) B hB (fun _ hx ↦ (mem_filter.mp hx).2)
  let K := n/L.period-J
  have piece (D : Finset (ℕ × ℕ)) (sub : D ⊆ R) (k : ℕ) (hk : ∀ x ∈ D, x.2/L.period=k) :
      mass P s t D ≤ L.period * overhead L * G.cost P M := by
    let O := D.map E66BadFiber.Chart.flip
    have ho : ∀ x ∈ O, x.swap ∈ D := by intro x hx; obtain ⟨y,hy,rfl⟩ := mem_map.mp hx; exact hy
    have hs (x) (hx : x ∈ O) := mem_filter.mp (sub (ho x hx))
    have hc := one_side g.swap (hu.swap g.pos) (E := O) (J := k) ⟨fun x hx ↦ (Nat.add_comm ..).trans (h.total _ (hs x hx).1),
      fun x hx ↦ hk _ (ho x hx),fun x hx ↦ (h.pass _ (hs x hx).1).symm⟩ G hG
      (fun x hx ↦ (bad x.swap (hs x hx).1).resolve_left (hs x hx).2)
    simpa only [mass,O,card_map,mul_comm (price P t) (price P s)] using hc
  have h₀ := piece (R.filter fun x ↦ x.2/L.period=K) (filter_subset ..) K (fun _ hx ↦ (mem_filter.mp hx).2)
  have h₁ := piece (R.filter fun x ↦ ¬x.2/L.period=K) (filter_subset ..) (K-1) (fun x hx ↦ by
    obtain ⟨hm,hn⟩ := mem_filter.mp hx; have he := (mem_filter.mp hm).1
    exact (partner_block (h.total x he) (h.block x he)).resolve_left hn)
  have add (D : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Prop) [DecidablePred p] :
      mass P s t (D.filter p) + mass P s t (D.filter (fun x ↦ ¬p x)) = mass P s t D := by
    rw [mass,mass,mass,←add_mul,←Nat.cast_add,card_filter_add_card_filter_not]
  have hR := add R (fun x ↦ x.2/L.period=K); have hE := add E (fun x ↦ B.Hit P M x.1)
  change mass P s t A + mass P s t R = _ at hE
  linarith only [h₀,h₁,ha,hR,hE]

/-- Restricted actual mask sum on an arbitrary clipped physical block. No
periodicity hypothesis on the subset, flags or mask functions is needed. -/
theorem block_normalized_le (g : Geometry P L s t M) (hu : Units P s t M n)
    (B G : Flags L) (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M)
    (A : Finset ℕ) (below : ∀ a ∈ A, a ≤ n) (block : ∀ a ∈ A, a/L.period=J)
    (bad : ∀ a ∈ A, B.Hit P M a ∨ G.Hit P M (n-a)) :
    ∑ a ∈ A, normalized P s a * normalized P t (n-a) ≤ L.period * overhead L * (B.cost P M + 2 * G.cost P M) := by
  classical
  let test (a : ℕ) := Pass P s a ∧ Pass P t (n-a)
  let D := A.filter test
  let E := D.map (E66BadFiber.Chart.sourcePair n)
  have info (x : ℕ × ℕ) (hx : x ∈ E) : x.1 ∈ A ∧ x.1+x.2=n ∧ Pass P s x.1 ∧ Pass P t x.2 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx; obtain ⟨hm,hp⟩ := mem_filter.mp ha
    exact ⟨hm,Nat.add_sub_of_le (below a hm),hp⟩
  have hc := both_sides g hu (E := E) (J := J) ⟨fun x hx ↦ (info x hx).2.1,fun x hx ↦ block x.1 (info x hx).1,
    fun x hx ↦ (info x hx).2.2⟩ B G hB hG (fun x hx ↦ by
      obtain ⟨hm,he,_⟩ := info x hx; simpa only [←he,Nat.add_sub_cancel_left] using bad x.1 hm)
  apply le_trans (le_of_eq ?_) hc
  change _ = (E.card : ℝ) * _
  rw [show E.card = D.card from card_map ..,←nsmul_eq_mul,←sum_const, sum_filter]
  apply sum_congr rfl; intro a _
  by_cases hs : Pass P s a <;> by_cases ht : Pass P t (n-a) <;> simp [normalized,hs,ht]

/-- One whole period on the left and the real (not truncated cyclic) partner on
the right. `A` can be any part of the flagged residues, including the entire hit set. -/
theorem range_normalized_le (g : Geometry P L s t M) (hu : Units P s t M n) (hn : L.period ≤ n)
    (B G : Flags L) (hB : B.tags ⊆ range M) (hG : G.tags ⊆ range M)
    (A : Finset ℕ) (hA : A ⊆ range L.period) (bad : ∀ a ∈ A, B.Hit P M a ∨ G.Hit P M (n-a)) :
    ∑ a ∈ A, normalized P s a * normalized P t (n-a) ≤ L.period * overhead L * (B.cost P M + 2 * G.cost P M) :=
  block_normalized_le g hu B G hB hG A (fun _ ha ↦ (mem_range.mp (hA ha)).le.trans hn)
    (fun _ ha ↦ Nat.div_eq_of_lt (mem_range.mp (hA ha))) bad

end E66MixedBad
