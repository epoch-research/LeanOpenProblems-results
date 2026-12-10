import Submission.Proof.RectangleIncidenceExceptional

/-! # Uniform scalar fiber cardinalities and incidences at one column -/
namespace Audit104.RectangleIncidence
noncomputable section
open Finset Set PacketBlock
open scoped Classical

structure Capped (S : ℝ → ℝ → ℝ → Prop) (F : ℕ) : Prop where
  out : ∀ x y, {z | S x y z}.encard ≤ F
  left : ∀ y z, {x | S x y z}.encard ≤ F
  right : ∀ x z, {y | S x y z}.encard ≤ F

def fiberPrice (v A d : ℕ) := projectionPrice v (A+2) (max d 1)

/-- The uniform scalar-fiber bound follows from continuum finiteness and
format; `F` is not an additional incidence constant depending on the lists. -/
theorem Presentation.caps {k v : Type} [Field k] [Algebra k ℝ] [Fintype v] {S : ℝ → ℝ → ℝ → Prop}
    (P : Presentation k v S) (hp : FinitePairs S) (d : ℕ) (hd : ∀ p ∈ P.tests, p.totalDegree ≤ d) :
    Capped S (fiberPrice (Fintype.card v) P.tests.card d) := by
  let C := P.chart fun p h ↦ (hd p h).trans (le_max_left d 1)
  have cap (a b c : v) (x y : ℝ) (T : Set ℝ) (hf : T.Finite)
      (eq : ∀ z, z ∈ T ↔ ∃ w, P.Lift w ∧ w a=x ∧ w b=y ∧ w c=z) : T.encard ≤ fiberPrice (Fintype.card v) P.tests.card d := by
    let E := C.meet (Chart.pins (le_max_right d 1) ![a,b] ![x,y])
    have e : E.values c=T := by
      ext z; rw [eq]; constructor
      · rintro ⟨w,h,hz⟩; exact ⟨w,h.1,h.2 0,h.2 1,hz⟩
      · rintro ⟨w,h,ha,hb,hc⟩; refine ⟨w,⟨h,?_⟩,hc⟩; intro i; fin_cases i; exact ha; exact hb
    simpa only [e,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,fiberPrice] using E.value_bound c (e.symm ▸ hf.countable)
  constructor
  · intro x y; exact cap P.X P.Y P.Z x y _ (hp.out x y) (P.presents x y)
  · intro y z; apply cap P.Y P.Z P.X y z _ (hp.left y z); intro x; change S x y z ↔ _; rw [P.presents]
    constructor <;> rintro ⟨w,h,ha,hb,hc⟩; exact ⟨w,h,hb,hc,ha⟩; exact ⟨w,h,hc,ha,hb⟩
  · intro x z; apply cap P.X P.Z P.Y x z _ (hp.right x z); intro y; change S x y z ↔ _; rw [P.presents]
    constructor <;> rintro ⟨w,h,ha,hb,hc⟩; exact ⟨w,h,ha,hc,hb⟩; exact ⟨w,h,ha,hc,hb⟩

theorem Capped.column {S : ℝ → ℝ → ℝ → Prop} {F : ℕ} (c : Capped S F) (X : Finset ℝ) (q : Pair) :
    ((X ×ˢ X).filter fun p ↦ Edge S p q).card ≤ X.card*F^2 := by
  have fin {t : Set ℝ} (h : t.encard ≤ F) := finite_of_encard_le_coe h
  have cap {t : Set ℝ} (h : t.encard ≤ F) : (fin h).toFinset.card ≤ F := by exact_mod_cast ((fin h).encard_eq_coe_toFinset_card ▸ h)
  apply bucket_bound Prod.fst (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1); intro x _
  let Z := (fin (c.out x q.1)).toFinset; let U (z) := (fin (c.left q.2 z)).toFinset
  have ub : (Z.biUnion U).card ≤ F^2 := card_biUnion_le.trans ((sum_le_sum fun z _ ↦ cap (c.left q.2 z)).trans (by
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sq]; exact Nat.mul_le_mul_right F (cap (c.out x q.1))))
  apply le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) ub
  · rintro p hp; obtain ⟨hp,he⟩ := mem_filter.mp hp; obtain ⟨z,hz,hz'⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨z,(fin (c.out x q.1)).mem_toFinset.mpr (he ▸ hz),(fin (c.left q.2 z)).mem_toFinset.mpr hz'⟩
  · intro p hp r hr e; exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) e

end
end Audit104.RectangleIncidence
