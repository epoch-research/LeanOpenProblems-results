import Submission.E66World
import Submission.E66Fake
import Submission.PairBranch

/-! # Pointwise world bounds and unmasking paired palette averages

The masks of a represented pair are forced by its digits. Thus summing pair weights
across **all** masks recovers exactly the untrimmed representations. Even if two raw
vertices coincide this computes their independent-copy sum, as used in the fake mean.
For the analogous heavy sum, every represented pair admits a doubled field at its
own observed colors; we bound its mass by that of the union of field-local events.
-/
noncomputable section
namespace Erdos66.World
open Finset Window Layer
variable (G : World)

def frameReps (n : ℕ) (v w : Raw) (k : G.Palette v) (l : G.Palette w) : Finset (ℕ×ℕ) :=
  ((G.fiber v k) ×ˢ (G.fiber w l)).filter fun z => z.1+z.2=n

lemma frameWeight_eq_card (n : ℕ) (v w : Raw) (k : G.Palette v) (l : G.Palette w) :
    G.frameWeight n v w k l = #(G.frameReps n v w k l) :=
  G.layout.weight_eq_card (fun _ => G.tab v k) (fun _ => G.tab w l) v w n

lemma fiber_iff_full {v : Raw} (hv : G.layout.valid v) (k : G.Palette v) (x : ℕ) :
    x ∈ G.fiber v k ↔ x ∈ G.fullFiber v ∧ k = G.observed v x := by
  rw [(G.tab v k).fiber_iff _ _ _ _ _ hv.1]
  change _ ↔ x ∈ (G.fullTab v).fiber _ _ _ _ ∧ _
  rw [(G.fullTab v).fiber_iff _ _ _ _ _ hv.1,G.tests_iff]
  have h : (∀ j, G.lo v.era ≤ j → j < G.hi v.era →
      G.digit x j ∈ (G.fullTab v).digits j) ↔ G.passes v x := by
    simp [passes,activeSlots,fullTab, and_imp]
  rw [h]; tauto

lemma frameReps_eq_filter {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w)
    (n : ℕ) (k : G.Palette v) (l : G.Palette w) :
    G.frameReps n v w k l = (G.fullReps n v w).filter (fun z => k = G.observed v z.1 ∧ l = G.observed w z.2) := by
  ext z
  simp only [frameReps,fullReps,mem_filter,mem_product,G.fiber_iff_full hv,G.fiber_iff_full hw]
  tauto

lemma localRow_eq {v w : Raw} (k : G.Palette v) (l : G.Palette w) {j : ℕ}
    (hj : j ∈ G.activeSlots v.era ∩ G.activeSlots w.era) (n : ℕ) (i : Fin 2) :
    ∑ o, Carry.kernel (G.radix.base j) ((G.tab v k).digits j) ((G.tab w l).digits j)
      (G.digit n j) i o = (G.D j).trimRow (G.tag v j) (G.tag w j)
      (k ⟨j,(mem_inter.mp hj).1⟩) (l ⟨j,(mem_inter.mp hj).2⟩) (G.digit n j) i := by
  rw [G.tab_digits _ _ (mem_inter.mp hj).1,G.tab_digits _ _ (mem_inter.mp hj).2]
  rfl

/-- Uniform cap for independently supplied masks, including equal raw vertices. -/
lemma frameWeight_le_pow {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w)
    {err rare : ℕ → ℝ} (good : ∀j∈G.activeSlots v.era ∩ G.activeSlots w.era, (G.D j).Good (err j) (rare j))
    (n : ℕ) (k : G.Palette v) (l : G.Palette w) :
    G.frameWeight n v w k l ≤ 2 ^ min (G.len v.era) (G.len w.era) := by
  refine G.layout.weight_le_pow_len (fun _ => G.tab v k) (fun _ => G.tab w l) v w n hv hw ?_
  intro j hj i
  rw [G.localRow_eq k l hj]
  apply (good j hj).trim_row

lemma edge_le_pow {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w)
    {err rare : ℕ → ℝ} (good : ∀j∈G.activeSlots v.era ∩ G.activeSlots w.era, (G.D j).Good (err j) (rare j))
    (n : ℕ) (k : Option (G.Palette v)) (l : Option (G.Palette w)) :
    G.edge n v w k l ≤ 2 ^ min (G.len v.era) (G.len w.era) := by
  cases k <;> cases l <;> simp [edge,G.frameWeight_le_pow hv hw good]

lemma frameWeight_complementary {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w) {m n : ℕ}
    (d1 : m ∣ G.L v.era) (d2 : m ∣ G.L w.era) {k : G.Palette v} {l : G.Palette w}
    (h : G.frameWeight n v w k l ≠ 0) : v.low + w.low ≡ n [MOD m] :=
  G.layout.low_modEq_of_nonzero (D:=fun _ => G.tab v k) (E:=fun _ => G.tab w l) hv hw d1 d2 h

lemma edge_complementary {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w) {m n : ℕ}
    (d1 : m ∣ G.L v.era) (d2 : m ∣ G.L w.era) {k : Option (G.Palette v)} {l : Option (G.Palette w)}
    (h : G.edge n v w k l ≠ 0) : v.low + w.low ≡ n [MOD m] := by
  cases k <;> cases l <;> simp only [edge,ne_eq,not_true_eq_false] at h
  all_goals first | contradiction | exact G.frameWeight_complementary hv hw d1 d2 h

/-- Deterministic local condition depending just on the untrimmed digits and
raw tags: the observed colors keep two alternatives at the actual row input. -/
def doubleAt (v w : Raw) (n x y j : ℕ) (i : Fin 2) : Prop :=
  1 < (G.D j).trimRow (G.tag v j) (G.tag w j)
    ((G.D j).mark (G.tag v j) (G.digit x j)) ((G.D j).mark (G.tag w j) (G.digit y j))
    (G.digit n j) i

/-- Avoid reading any other field or lower carry to decide the mark: compatible
input/output carries are determined by this field's digit equation. -/
def admitsDouble (v w : Raw) (n x y j : ℕ) : Prop := ∃ i o : Fin 2,
  G.digit x j + G.digit y j + (i : ℕ) = G.digit n j + G.p j^2*(o : ℕ) ∧
  G.doubleAt v w n x y j i

lemma mark_of_weight {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w) {n : ℕ}
    {p : ℕ×ℕ} (hp : p ∈ G.fullReps n v w)
    (h : 1 < G.frameWeight n v w (G.observed v p.1) (G.observed w p.2)) :
    ∃j∈G.activeSlots v.era ∩ G.activeSlots w.era, G.doubleAt v w n p.1 p.2 j (cin (G.P j) n p.1) := by
  let k := G.observed v p.1
  let l := G.observed w p.2
  have hpr : p ∈ G.frameReps n v w k l := by rw [G.frameReps_eq_filter hv hw]; exact mem_filter.mpr ⟨hp,rfl,rfl⟩
  obtain ⟨j,hj,e⟩ := G.layout.mark_of_multiple (D:=fun _ => G.tab v k) (E:=fun _ => G.tab w l) hv hw h hpr
  rw [G.localRow_eq k l hj] at e
  exact ⟨j,hj,e⟩

lemma admitsDouble_iff_of_sum {x y n : ℕ} (h : x+y=n) (v w : Raw) (j : ℕ) :
    G.admitsDouble v w n x y j ↔ G.doubleAt v w n x y j (cin (G.P j) n x) := by
  let r := G.radix.base j
  let t := G.digit x j + G.digit y j
  let i := cin (G.P j) n x
  have hr : 1 < r := G.layout.big j
  have hm : (t+(i:ℕ))%r = G.digit n j := G.radix.digit_add h j
  have hc : (t+(i:ℕ))/r < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have := G.radix.digit_lt x j; have := G.radix.digit_lt y j; have := i.isLt
    change G.digit x j < r at ‹G.radix.digit x j < G.radix.base j›
    dsimp only [t]; change G.digit y j < r at ‹G.radix.digit y j < G.radix.base j›; omega
  let o : Fin 2 := ⟨_,hc⟩
  have he : t+(i:ℕ)=G.digit n j+r*(o:ℕ) := by rw [←hm]; exact (Nat.mod_add_div ..).symm
  constructor
  · rintro ⟨i',o',h',hh⟩
    change t+(i':ℕ)=G.digit n j+r*(o':ℕ) at h'
    suffices i'=i by simpa [this] using hh
    apply Fin.ext; have := i.isLt; have := i'.isLt
    by_cases h1 : (o:ℕ)=0 <;> by_cases h2 : (o':ℕ)=0
    · simp [h1,h2] at he h'; omega
    · have := o'.isLt; have h2' : (o':ℕ)=1 := by omega
      simp [h1,h2'] at he h'; omega
    · have := o.isLt; have h1' : (o:ℕ)=1 := by omega
      simp [h1',h2] at he h'; omega
    · have := o.isLt; have := o'.isLt; have h1' : (o:ℕ)=1 := by omega
      have h2' : (o':ℕ)=1 := by omega
      simp [h1',h2'] at he h'; omega
  · exact fun hh => ⟨i,o,he,hh⟩

/-- Multiplying by an arbitrary mask-dependent function still unpacks exactly:
a represented pair contributes to exactly one pair of palettes. -/
lemma sum_frameWeight {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w)
    (n : ℕ) (F : G.Palette v → G.Palette w → ℕ) :
    ∑ k, ∑ l, F k l * G.frameWeight n v w k l =
    ∑ z ∈ G.fullReps n v w, F (G.observed v z.1) (G.observed w z.2) := by
  classical
  simp only [G.frameWeight_eq_card,G.frameReps_eq_filter hv hw,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  simp_rw [sum_comm (s:=univ) (t:=G.fullReps n v w)]
  apply sum_congr rfl
  intro z _
  simp [ite_and]

lemma sum_frameWeight_untrim {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w) (n : ℕ) :
    ∑ k,∑ l, G.frameWeight n v w k l = #(G.fullReps n v w) := by
  simpa using G.sum_frameWeight hv hw n (fun _ _ => 1)

/-- On each frame pair the sum of all heavy contributions, across all palettes,
is controlled by untrimmed representations admitting a local double. No factors
of the size of the palette or of the maximal pair weight are lost here. -/
lemma sum_heavy_frameWeight {v w : Raw} (hv : G.layout.valid v) (hw : G.layout.valid w) (n : ℕ) :
    ∑ k, ∑ l, (if 1<G.frameWeight n v w k l then G.frameWeight n v w k l else 0) ≤
    ∑ j ∈ G.activeSlots v.era ∩ G.activeSlots w.era, #((G.fullReps n v w).filter
      fun z => @decide (G.admitsDouble v w n z.1 z.2 j) (Classical.propDecidable _)) := by
  classical
  let F := fun k l => if 1 < G.frameWeight n v w k l then 1 else 0
  have h := G.sum_frameWeight hv hw n F
  simp only [F,ite_mul,one_mul,zero_mul] at h
  rw [h]
  simp only [card_filter,decide_eq_true_eq]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  split_ifs with hm
  · obtain ⟨j,hj,hmj⟩ := G.mark_of_weight hv hw hp hm
    have hadd := (mem_filter.mp hp).2
    have h0 := (G.admitsDouble_iff_of_sum hadd v w j).mpr hmj
    simpa only [if_pos h0] using single_le_sum (f:=fun k => if G.admitsDouble v w n p.1 p.2 k then 1 else (0:ℕ))
      (fun _ _ => Nat.zero_le _) hj
  · exact Nat.zero_le _

end Erdos66.World
