import Submission.Proof.PoleLayerBasic

/-! Finite physical projection ledgers. The owner is `p`, the original AB side is `q,r`.
All restrictions are finsets of the original site keys. -/
namespace HeightCalibrate
open Audit104.PoleLayer Finset
noncomputable section
open scoped Classical
variable {I E : Type*}
structure Slots (I E : Type*) extends Table I E
namespace Slots
variable (T : Slots I E)

def fib (S : Finset E) (f : E → I) (v : I) := S.filter (f · = v)
theorem sum_fib (S : Finset E) (f : E → I) (V : Finset I) (h : ∀ e ∈ S, f e ∈ V) :
    ∑ v ∈ V, (fib S f v).card = S.card := by
  simpa [fib,filter_eq_self.mpr h] using sum_card_fiberwise_eq_card_filter S V f

theorem charge {S : Finset E} {f : E → I} {V : Finset I} {m : ℕ} (h : ∀ e ∈ S, f e ∈ V)
    (hm : ∀ i ∈ V, (fib S f i).card ≤ m) : S.card ≤ V.card*m := by
  rw [← sum_fib S f V h]; simpa using sum_le_sum hm

theorem cover₂ {S A B : Finset E} (h : ∀ e ∈ S, e ∈ A ∨ e ∈ B) : S.card ≤ A.card+B.card :=
  (card_le_card (fun e he => mem_union.mpr (h e he))).trans (card_union_le ..)

def inner (S : Finset E) (U : Finset I) := S.filter fun e => T.q e ∈ U ∧ T.r e ∈ U
def cross (S : Finset E) (K : Finset I) := S.filter fun e => (T.q e ∈ K ↔ T.r e ∉ K)
def far (K : Finset I) (e : E) := if T.q e ∈ K then T.r e else T.q e
def near (K : Finset I) (e : E) := if T.q e ∈ K then T.q e else T.r e

def star (S : Finset E) (v : I) := S.filter fun e => T.q e = v ∨ T.r e = v
def other (v : I) (e : E) := if T.q e = v then T.r e else T.q e

theorem end_mem (e : E) : T.q e ∈ T.pins ∧ T.r e ∈ T.pins :=
  ⟨mem_union_right _ (T.q_end e),mem_union_right _ (T.r_end e)⟩
theorem own_mem (e : E) : T.p e ∈ T.pins := mem_union_left _ (T.p_mem e)

theorem inj_other (v : I) (S : Finset E) : Set.InjOn (T.other v) ↑(T.star S v) := by
  intro e he f hf h; obtain he|he := (mem_filter.mp he).2 <;> obtain hf|hf := (mem_filter.mp hf).2
  · exact T.qr_inj (Prod.ext (he.trans hf.symm) (by simpa [other,he,hf] using h))
  · exact False.elim (disjoint_left.mp T.lr (T.q_mem e) (he.trans hf.symm ▸ T.r_mem f))
  · exact False.elim (disjoint_left.mp T.lr (T.q_mem f) (hf.trans he.symm ▸ T.r_mem e))
  · have a : T.q e ≠ v := he ▸ T.qr_ne e
    have b : T.q f ≠ v := hf ▸ T.qr_ne f
    exact T.qr_inj (Prod.ext (by simpa [other,a,b] using h) (he.trans hf.symm))

theorem inj_owner (v : I) (S : Finset E) : Set.InjOn T.p ↑(T.star S v) := by
  intro e he f hf h; obtain he|he := (mem_filter.mp he).2 <;> obtain hf|hf := (mem_filter.mp hf).2
  · exact T.pq_inj (Prod.ext h (he.trans hf.symm))
  · exact False.elim (disjoint_left.mp T.lr (T.q_mem e) (he.trans hf.symm ▸ T.r_mem f))
  · exact False.elim (disjoint_left.mp T.lr (T.q_mem f) (hf.trans he.symm ▸ T.r_mem e))
  · exact T.pr_inj (Prod.ext h (he.trans hf.symm))

theorem ends_cross {S : Finset E} {K : Finset I} {e : E} (h : e ∈ T.cross S K) :
    T.far K e ∉ K ∧ T.near K e ∈ K ∧ T.other (T.far K e) e = T.near K e ∧
    (T.q e = T.far K e ∨ T.r e = T.far K e) := by
  have hr := (mem_filter.mp h).2
  by_cases hq : T.q e ∈ K
  · simp [far,near,other,hq,hr.mp hq,T.qr_ne e]
  · have h' : T.r e ∈ K := by tauto
    simp [far,near,other,hq,h']

theorem cross_sub_star (S : Finset E) (K : Finset I) (v : I) :
    fib (T.cross S K) (T.far K) v ⊆ T.star S v := by
  intro e he; obtain ⟨h,rfl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(T.ends_cross h).2.2.2⟩

theorem other_mem (e : E) (v : I) : T.other v e ∈ T.pins := by
  unfold other; split <;> first | exact (T.end_mem e).1 | exact (T.end_mem e).2

theorem degree_cap (S : Finset E) (v : I) : (T.star S v).card ≤ T.pins.card :=
  card_le_card_of_injOn _ (fun e _ => T.other_mem e v) (T.inj_other v S)

def clean (S : Finset E) (X : Finset I) := S.filter fun e => T.p e ∉ X ∧ T.q e ∉ X ∧ T.r e ∉ X

theorem filter_price {f : E → I} {S : Finset E} (inj : Set.InjOn f ↑S) (X : Finset I) :
    (S.filter (f · ∈ X)).card ≤ X.card := card_le_card_of_injOn f
      (fun _ h => (mem_filter.mp h).2) (inj.mono (filter_subset ..))

theorem owner_q (S : Finset E) (c : I) : Set.InjOn T.q ↑(fib S T.p c) := by
  intro e he f hf h; exact T.pq_inj (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h)
theorem owner_r (S : Finset E) (c : I) : Set.InjOn T.r ↑(fib S T.p c) := by
  intro e he f hf h; exact T.pr_inj (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h)

theorem clean_owner (S : Finset E) (X : Finset I) {c : I} (hc : c ∉ X) :
    (fib S T.p c).card ≤ (fib (T.clean S X) T.p c).card + 2*X.card := by
  let A := fib S T.p c
  have h := cover₂ (S := A \ fib (T.clean S X) T.p c) (A := A.filter (T.q · ∈ X))
    (B := A.filter (T.r · ∈ X)) (by intro e he; simp only [A,fib,clean,mem_sdiff,mem_filter] at *; obtain ⟨⟨hs,eq⟩,hn⟩ := he; simp_all; tauto)
  have sub : fib (T.clean S X) T.p c ⊆ A := filter_subset_filter _ (filter_subset ..)
  have a := filter_price (T.owner_q S c) X; have b := filter_price (T.owner_r S c) X
  change _ ≤ _ + _ at h; dsimp only [A] at h sub
  rw [card_sdiff_of_subset sub] at h; omega

theorem clean_primary (S : Finset E) (X : Finset I) {v : I} (hv : v ∉ X) :
    (T.star S v).card ≤ (T.star (T.clean S X) v).card + 2*X.card := by
  let A := T.star S v
  have h := cover₂ (S := A \ T.star (T.clean S X) v) (A := A.filter (T.other v · ∈ X))
    (B := A.filter (T.p · ∈ X)) (by
      intro e he; obtain ⟨ha,hn⟩ := mem_sdiff.mp he; have hh := mem_filter.mp ha
      simp only [mem_filter,ha,true_and]; rcases hh.2 with eq|eq
      · simp_all [star,clean,other]; tauto
      · have ne : T.q e ≠ v := eq ▸ T.qr_ne e
        simp_all [star,clean,other]; tauto)
  have sub : T.star (T.clean S X) v ⊆ A := filter_subset_filter _ (filter_subset ..)
  have a := filter_price (T.inj_other v S) X; have b := filter_price (T.inj_owner v S) X
  dsimp only [A] at h sub; rw [card_sdiff_of_subset sub] at h; omega

theorem clean_loss (S : Finset E) (X : Finset I) :
    (S \ T.clean S X).card ≤ 3*X.card*T.pins.card := by
  let A := S.filter (T.p · ∈ X); let B := S.filter (fun e => T.q e ∈ X ∨ T.r e ∈ X)
  have h := cover₂ (S := S \ T.clean S X) (A := A) (B := B) (by intro e he; simp_all [clean,A,B]; tauto)
  have a : A.card ≤ X.card*T.pins.card := charge (fun _ he => (mem_filter.mp he).2) fun c _ =>
    card_le_card_of_injOn _ (fun e _ => (T.end_mem e).1) (T.owner_q A c)
  let f (e : E) := if T.q e ∈ X then T.q e else T.r e
  have b : B.card ≤ X.card*T.pins.card := by
    apply charge (f := f)
    · intro e he; have := (mem_filter.mp he).2; dsimp [f]; split <;> tauto
    · intro v _; apply (card_le_card (t := T.star S v) ?_).trans (T.degree_cap S v)
      intro e he; obtain ⟨hb,rfl⟩ := mem_filter.mp he; apply mem_filter.mpr
      exact ⟨(mem_filter.mp hb).1,by dsimp [f]; split <;> simp⟩
  rw [mul_assoc]; omega

/-- Change the measured side, keeping site keys and the physical pin pool. -/
def ac : Slots I E where
  hubs := T.rights; lefts := T.lefts; rights := T.hubs
  hl := T.lr.symm; hr := T.hr.symm; lr := T.hl.symm
  p := T.r; q := T.q; r := T.p
  p_mem := T.r_mem; q_mem := T.q_mem; r_mem := T.p_mem
  pq_inj := fun _ _ h => T.qr_inj (congrArg Prod.swap h)
  pr_inj := fun _ _ h => T.pr_inj (congrArg Prod.swap h)
  qr_inj := fun _ _ h => T.pq_inj (congrArg Prod.swap h)

def bc : Slots I E where
  hubs := T.lefts; lefts := T.rights; rights := T.hubs
  hl := T.lr; hr := T.hl.symm; lr := T.hr.symm
  p := T.q; q := T.r; r := T.p
  p_mem := T.q_mem; q_mem := T.r_mem; r_mem := T.p_mem
  pq_inj := T.qr_inj; pr_inj := fun _ _ h => T.pq_inj (congrArg Prod.swap h)
  qr_inj := fun _ _ h => T.pr_inj (congrArg Prod.swap h)

@[simp] theorem ac_pins : (ac T).pins = T.pins := by simp [ac,Table.pins,Table.ends,union_comm,union_left_comm]
@[simp] theorem bc_pins : (bc T).pins = T.pins := by simp [bc,Table.pins,Table.ends,union_comm,union_left_comm]
end Slots
end
end HeightCalibrate
