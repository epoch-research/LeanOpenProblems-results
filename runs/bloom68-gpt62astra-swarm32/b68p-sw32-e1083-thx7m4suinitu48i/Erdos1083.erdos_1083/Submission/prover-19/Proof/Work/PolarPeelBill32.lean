import Submission.Proof.Work.PolarPromote32

/-! # Counting actual selected flags through canonical returns -/
noncomputable section
namespace Erdos1083.PolarPeel32
open Finset PolarClaims5

/-- Exchange the two colors without introducing multiplicities. -/
def transpose {α β : Type*} (E : Finset (α × β)) := E.map (Equiv.prodComm α β).toEmbedding
@[simp] theorem card_transpose {α β : Type*} (E : Finset (α × β)) : (transpose E).card = E.card := card_map _
@[simp] theorem mem_transpose {α β : Type*} {E : Finset (α × β)} {x : α} {y : β} :
    (y,x) ∈ transpose E ↔ (x,y) ∈ E := by
  constructor
  · rintro h; obtain ⟨⟨a,b⟩,ha,hab⟩ := mem_map.mp h
    change (b,a) = (y,x) at hab
    cases hab; exact ha
  · exact fun h => mem_map.mpr ⟨(x,y),h,rfl⟩

theorem transpose_sub {α β : Type*} {E F : Finset (α × β)} (h : E ⊆ F) : transpose E ⊆ transpose F := by
  rintro ⟨y,x⟩ hxy
  exact mem_transpose.mpr (h (mem_transpose.mp hxy))

def subslice {α β : Type*} (E : Finset (α × β)) (X : Finset α) (Y : Finset β) := by
  classical exact E ∩ (X ×ˢ Y)

@[simp] theorem mem_subslice {α β : Type*} {E : Finset (α × β)} {X : Finset α} {Y : Finset β}
    {z : α × β} : z ∈ subslice E X Y ↔ z ∈ E ∧ z.1 ∈ X ∧ z.2 ∈ Y := by classical simp [subslice]

section Batch
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {β : Type*}
  {Cn : ℕ → Space V → Prop} {p e r R M k : ℕ} {Xc X : Finset (Space V)}
variable (C : PeelCert Cn p e r Xc)

/-- Selected edges actually handled by a promotion of one grade. -/
def moved (k : ℕ) (F : Space V → β → Prop) (E : Finset (Space V × β)) := by
  classical exact E.filter fun z => ∃ t ∈ C.atGrade k, z.1 ∈ C.support t ∧ F t.space z.2

@[simp] theorem mem_moved {F : Space V → β → Prop} {E : Finset (Space V × β)} {z : Space V × β} :
    z ∈ moved C k F E ↔ z ∈ E ∧ ∃ t ∈ C.atGrade k, z.1 ∈ C.support t ∧ F t.space z.2 := by
  classical exact mem_filter

/-- Query in the higher-order problem, retaining a witness among the selected edges. -/
def queries (k : ℕ) (F : Space V → β → Prop) (E : Finset (Space V × β)) (Y : Finset β) := by
  classical exact (C.promotedFlags k E Y (fun t => F t.space)).image fun z => (z.1.space,z.2)

@[simp] theorem mem_queries {F : Space V → β → Prop} {E : Finset (Space V × β)} {Y : Finset β} {z : Space V × β} :
    z ∈ queries C k F E Y ↔ ∃ t ∈ C.atGrade k, t.space = z.1 ∧ z.2 ∈ Y ∧ F t.space z.2 ∧
        ∃ x ∈ C.support t, (x,z.2) ∈ E := by
  classical
  obtain ⟨J,y⟩ := z
  constructor
  · intro h
    obtain ⟨⟨t,y'⟩,ht,heq⟩ := mem_image.mp h
    change (t.space,y') = (J,y) at heq
    cases heq
    obtain ⟨hn,hg,hy,hq,hw⟩ := C.mem_promotedFlags.mp ht
    exact ⟨t,C.mem_atGrade.mpr ⟨hn,hg⟩,rfl,hy,hq,hw⟩
  · rintro ⟨t,ht,hJ,hy,hq,hw⟩
    exact mem_image.mpr ⟨(t,y),C.mem_promotedFlags.mpr ⟨(C.mem_atGrade.mp ht).1,(C.mem_atGrade.mp ht).2,hy,hq,hw⟩,
      Prod.ext hJ rfl⟩

/-- A single promoted pair's donor fibers all fit inside one parent trace of the
promoted subspace. This gives cost at most `R^k` per *distinct* promoted pair. -/
theorem card_moved_le {F : Space V → β → Prop} {E : Finset (Space V × β)} {Y : Finset β}
    (gX : Good Cn p e R X) (hXc : Xc ⊆ X) (ends : ∀ z ∈ E, z.2 ∈ Y) :
    (moved C k F E).card ≤ R^k * (queries C k F E Y).card := by
  classical
  let Q := queries C k F E Y
  let fiber (w : Space V × β) := (inside X w.1) ×ˢ ({w.2} : Finset β)
  have hsub : moved C k F E ⊆ Q.biUnion fiber := by
    intro z hz
    obtain ⟨hz,t,ht,hx,hF⟩ := (mem_moved C).mp hz
    have hn := (C.mem_atGrade.mp ht).1
    exact mem_biUnion.mpr ⟨(t.space,z.2),(mem_queries C).mpr ⟨t,ht,rfl,ends z hz,hF,z.1,hx,hz⟩,
      mem_product.mpr ⟨mem_inside.mpr ⟨hXc (C.inside hn hx),(OwnPeel.mem_trace.mp hx).2.2⟩,mem_singleton_self _⟩⟩
  have hf (w) (hw : w ∈ Q) : (fiber w).card ≤ R^k := by
    obtain ⟨t,ht,hJ,_⟩ := (mem_queries C).mp hw
    have h := gX.cap t.order t.lo t.hi t.space t.canon
    change (inside X t.space).card ≤ R^t.grade at h
    simpa only [fiber,card_product,card_singleton,mul_one,← hJ,(C.mem_atGrade.mp ht).2] using h
  exact (card_le_card hsub).trans <| card_biUnion_le.trans <| (sum_le_sum hf).trans_eq <| by
    simp only [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_comm ..

end Batch

/-- Adding an excess order to one shore of a positive-budget instance: paying the
width of each promotion recovers precisely the original exponent. -/
theorem mass_price {p e k b A R : ℕ} (hk : e+k < p) (hA : 1 ≤ A) (hR : 1 ≤ R) {ε : ℝ}
: (R:ℝ)^k * price (p-(e+k)) b (A*R) ε ≤
      price (p-e) b A ε * price (p-e) b R ε := by
  have heq : k + ((p-(e+k)) + b - 1) = (p-e)+b-1 := by omega
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  unfold price
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      mul_left_comm, ← Real.rpow_natCast (x := (R:ℝ)) (n := k), ← Real.rpow_add hR',
      ← add_assoc, ← Nat.cast_add,heq]
  gcongr
  · exact_mod_cast hA
  · omega

/-- Exchange shores in an f311 price. -/
theorem price_comm (a b R : ℕ) (ε : ℝ) : price b a R ε = price a b R ε := by
  unfold price; rw [Nat.add_comm b a]

section Tally
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {cx : ℕ → Space V → Prop} {cy : ℕ → Space W → Prop}
  {p q e f R r : ℕ} {X Xc : Finset (Space V)} {Y Yc : Finset (Space W)}

/-- Bound an arbitrary selected packet, with the ordinary proper-cut term counted at
child scale. The sums only visit strictly positive grades with positive remaining budget. -/
theorem tally (C : PeelCert cx p e r Xc) (D : PeelCert cy q f r Yc)
    (ux : Unique cx) (uy : Unique cy) (F : Space V → Space W → Prop) (E : Finset (Space V × Space W))
    (hE : E ⊆ flags F Xc Yc) {Lx Ly : ℕ} (cutx : CutLaw cx p e F Lx) (cuty : CutLaw cy q f (flip F) Ly)
    (hr : 1 ≤ r) (he : e < p) (hf : f < q) (hx : Xc.card ≤ r^(p-e)) (hy : Yc.card ≤ r^(q-f)) :
    E.card ≤ (subslice E C.rest D.rest).card + (Lx+Ly)*r^((p-e)+(q-f)-1) +
        (∑ k ∈ Ioo 0 (p-e), (moved C k F E).card) +
        ∑ k ∈ Ioo 0 (q-f), (moved D k (flip F) (transpose E)).card := by
  classical
  let O := OwnPeel.ordinary C D F (fun t => F t.space) (fun t => (flip F) t.space)
  let X' := (Ioo 0 (p-e)).biUnion fun k => moved C k F E
  let Y' := (Ioo 0 (q-f)).biUnion fun k => moved D k (flip F) (transpose E)
  have cover : E ⊆ ((subslice E C.rest D.rest ∪ O) ∪ X') ∪ transpose Y' := by
    rintro ⟨x,y⟩ hz
    have hS := OwnPeel.split_selected C D F (fun t => F t.space) (fun t => (flip F) t.space) E
      (fun z hz => mem_flags.mp (hE hz)) hz
    rcases hS with h | ⟨t,ht,hx',hF⟩ | ⟨_,t,ht,hy',hF⟩ | ho
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_subslice.mpr ⟨hz,h⟩
    · have hpos := grade_pos_of_mem C ux ht
      have hhi : t.grade < p-e := by have := t.hi; have := t.lo; unfold Mark.grade; omega
      exact mem_union_left _ <| mem_union_right _ <| mem_biUnion.mpr ⟨t.grade, mem_Ioo.mpr ⟨hpos,hhi⟩,
        (mem_moved C).mpr ⟨hz,t,C.mem_atGrade.mpr ⟨ht,rfl⟩,hx',hF⟩⟩
    · have hpos := grade_pos_of_mem D uy ht
      have hhi : t.grade < q-f := by have := t.hi; have := t.lo; unfold Mark.grade; omega
      exact mem_union_right _ <| mem_transpose.mpr <| mem_biUnion.mpr ⟨t.grade,mem_Ioo.mpr ⟨hpos,hhi⟩,
        (mem_moved D).mpr ⟨mem_transpose.mpr hz,t,D.mem_atGrade.mpr ⟨ht,rfl⟩,hy',hF⟩⟩
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ ho
  have hO := OwnPeel.pow_bill hr (by omega : 0 < (p-e)+(q-f)) hx hy <| OwnPeel.ordinary_bound hr
    C D F (fun t => F t.space) (fun t => (flip F) t.space) Lx Ly (zero_cap ux) (zero_cap uy) cutx cuty
  calc
    E.card ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _
    _ ≤ _ := by
      rw [card_transpose]
      apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hO _) card_biUnion_le) card_biUnion_le

end Tally
end Erdos1083.PolarPeel32
