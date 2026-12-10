import Submission.LatinStability713Array

/-! # From intercalate tests to an approximate multiplication table

First change the symbol coordinates by one good base row. Next relabel rows
by their original values at one good column. Missing cells at that column do
not have to obey the relabeling; they enter the bound with multiplicity two.
-/
noncomputable section
namespace LatinStability713
open Equiv Function
open scoped Classical
variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W] {ε : ℝ}

/-- Average commutation defect for row permutations (in normalized Hamming distance). -/
def permComm (L : U → Perm U) := avg (fun i ↦ avg (fun j ↦ hd (L i * L j) (L j * L i)))

/-- Average commutation defect of the *binary operation* `(a,b) ↦ L a b`. -/
def opComm (L : U → Perm U) := avg (fun a ↦ prob fun b ↦ L a b ≠ L b a)

theorem relative_commute (f g : Perm U) : hd (f*g) (g*f) ≤ sqErr f + sqErr (g⁻¹*f) + sqErr g := by
  have mid : hd (f⁻¹*g) (g⁻¹*f) = sqErr (g⁻¹*f) := by simpa [sqErr] using hd_inv_self (g⁻¹*f)
  simpa only [hd_right, hd_comm f f⁻¹, hd_inv_self, mid, sqErr] using hd_three (f*g) (f⁻¹*g) (g⁻¹*f) (g*f)

/-- The ternary associativity test follows from binary commutation and row
commutation. No column of the completed table is assumed to be a permutation. -/
theorem product_of_commutation [Nonempty U] (L : U → Perm U) :
    avg (fun a ↦ avg (prodErr L a)) ≤ opComm L + permComm L + opComm L := by
  let C (a b : U) := bit (L a b ≠ L b a)
  let K (a b c : U) := bit (L a (L b c) ≠ L b (L a c))
  have h (a b c : U) : bit (L a (L b c) ≠ L (L a b) c) ≤ C (L a b) c + K a c b + C b c := by
    simp only [C, K, bit]; split_ifs <;> grind
  have h₁ (a : U) : avg (fun b ↦ avg (C (L a b))) = opComm L :=
    avg_equiv (L a) (fun d ↦ avg (C d))
  have h₂ (a : U) : avg (fun b ↦ avg fun c ↦ K a c b) = avg (fun c ↦ avg (K a c)) :=
    avg_swap fun b c ↦ K a c b
  have hh := avg_mono (fun a ↦ avg_mono (fun b ↦ avg_mono (h a b)))
  change avg (fun a ↦ avg (prodErr L a)) ≤ _ at hh
  simpa only [avg_add, h₁, h₂, avg_const, opComm, permComm, C, K, hd, prob, Perm.mul_apply] using hh

/-- Normalized rows after changing the symbol identification. -/
structure NormalRows (U : Type*) [Fintype U] (ε : ℝ) where
  row : U → Perm U
  orig : U → U → Prop
  latin : ∀ i j c, orig i c → orig j c → row i c = row j c → i = j
  holes : avg (fun i ↦ prob (fun c ↦ ¬orig i c)) ≤ ε
  squares : avg (fun i ↦ sqErr (row i)) ≤ ε
  commute : permComm row ≤ 3*ε

/-- Base row selection and conversion of the relative involution estimate to
near commutation. -/
def SampledRows.normalize [Nonempty U] (T : SampledRows U ε) : NormalRows U ε := by
  have hb := T.relative
  rw [avg_swap (fun i j ↦ sqErr ((T.row j)⁻¹ * T.row i))] at hb
  let found := exists_le_avg (fun j ↦ avg fun i ↦ sqErr ((T.row j)⁻¹ * T.row i))
  let j := found.choose
  have hj := found.choose_spec
  let L (i : U) := (T.row j)⁻¹ * T.row i
  have hs : avg (fun i ↦ sqErr (L i)) ≤ ε := hj.trans hb
  have rel (a b : U) : (L b)⁻¹ * L a = (T.row b)⁻¹ * T.row a := by simp [L, mul_assoc]
  refine ⟨L, T.orig, fun i k c hi hk he ↦ T.latin _ _ _ hi hk ((T.row j).symm.injective he),
    T.holes, hs, ?_⟩
  have h := avg_mono (fun a ↦ avg_mono (fun b ↦ relative_commute (L a) (L b)))
  simp only [avg_add, avg_const, rel] at h
  unfold permComm; linarith only [h, hs, T.relative]

private theorem avg_cycle (f : U → V → W → ℝ) :
    avg (fun z ↦ avg (fun x ↦ avg fun y ↦ f x y z)) =
    avg (fun x ↦ avg fun y ↦ avg (f x y)) := by
  rw [avg_swap (fun z x ↦ avg fun y ↦ f x y z)]
  exact avg_congr (fun x ↦ avg_swap (fun z y ↦ f x y z))

private theorem avg_equiv₂ (e : Perm U) (f : U → U → ℝ) :
    avg (fun i ↦ avg (fun j ↦ f (e i) (e j))) = avg (fun a ↦ avg (f a)) := by
  calc
    _ = avg (fun i ↦ avg (f (e i))) := avg_congr fun i ↦ avg_equiv e (f (e i))
    _ = _ := avg_equiv e (fun a ↦ avg (f a))

namespace NormalRows
variable [Nonempty U] (T : NormalRows U ε)

/-- Fraction of holes at a fixed column. -/
def missCol (e : U) := prob (fun i ↦ ¬T.orig i e)
/-- Fraction of ordered row pairs not commuting at this column. -/
def clash (e : U) := avg (fun i ↦ prob (fun j ↦ (T.row i * T.row j) e ≠ (T.row j * T.row i) e))

theorem good_column : ∃ e, 2*T.missCol e + T.clash e ≤ 5*ε := by
  have hm : avg T.missCol ≤ ε := by
    unfold missCol prob; rw [avg_swap (fun e i ↦ bit (¬T.orig i e))]; exact T.holes
  have hc : avg T.clash ≤ 3*ε := by
    unfold clash prob
    rw [avg_cycle (fun i j e ↦ bit ((T.row i * T.row j) e ≠ (T.row j * T.row i) e))]
    exact T.commute
  obtain ⟨e,he⟩ := exists_le_avg (fun e ↦ 2*T.missCol e + T.clash e)
  refine ⟨e, he.trans ?_⟩; simp only [avg_add, avg_cmul]; linarith only [hm,hc]

omit [Nonempty U] in
/-- Relabel rows at a base column, respecting all original cells there. -/
theorem label_at (e : U) : ∃ σ : Perm U, ∀ i, T.orig i e → σ i = T.row i e := by
  let D := {i // T.orig i e}
  let v (i : D) := T.row i e
  have hinj : Injective v := fun i j h ↦ Subtype.ext (T.latin _ _ e i.2 j.2 h)
  obtain ⟨σ,h⟩ := Perm.exists_extending_pair (fun i : D ↦ i.val) v Subtype.val_injective hinj
  exact ⟨σ, fun i hi ↦ h ⟨i,hi⟩⟩

private theorem relabel_comm (e : U) (σ : Perm U) (hb : ∀ i, T.orig i e → σ i = T.row i e) :
    opComm (fun a ↦ T.row (σ.symm a)) ≤ 2*T.missCol e + T.clash e := by
  let L (a : U) := T.row (σ.symm a)
  let B (i : U) := bit (¬T.orig i e)
  let K (i j : U) := bit ((T.row i * T.row j) e ≠ (T.row j * T.row i) e)
  have h (i j : U) : bit (L (σ i) (σ j) ≠ L (σ j) (σ i)) ≤ B i + B j + K i j := by
    simp only [L, symm_apply_apply, B, K, bit, Perm.mul_apply]
    split_ifs <;> grind
  have hh := avg_mono (fun i ↦ avg_mono (h i))
  rw [avg_equiv₂ σ (fun a b ↦ bit (L a b ≠ L b a))] at hh
  simp only [avg_add, avg_const] at hh
  change opComm L ≤ _
  change opComm L ≤ T.missCol e + T.missCol e + T.clash e at hh
  linarith

private theorem separated {i j : U} (h : i ≠ j) :
    1 - prob (fun c ↦ ¬T.orig i c) - prob (fun c ↦ ¬T.orig j c) ≤ hd (T.row i) (T.row j) := by
  have hbad : prob (fun c ↦ T.row i c = T.row j c) ≤ _ :=
    (prob_mono (q := fun c ↦ ¬T.orig i c ∨ ¬T.orig j c) (by
      intro c he; by_contra! hc; exact h (T.latin i j c hc.1 hc.2 he))).trans (prob_or _ _)
  unfold hd; rw [prob_not (fun c ↦ T.row i c = T.row j c)]; linarith only [hbad]

/-- The normalized, relabeled partial table passes the approximate product
test with mean Hamming defect at most `13 ε`. -/
def relabel : AveragedRows U ε := by
  let e := T.good_column.choose
  have he := T.good_column.choose_spec
  let σ := (T.label_at e).choose
  have hσ := (T.label_at e).choose_spec
  let L (a : U) := T.row (σ.symm a)
  have hc : opComm L ≤ 5*ε := (T.relabel_comm e σ hσ).trans he
  have hp : permComm L ≤ 3*ε := (avg_equiv₂ σ.symm (fun i j ↦ hd (T.row i * T.row j) (T.row j * T.row i))).le.trans T.commute
  refine ⟨L, fun a ↦ prob (fun c ↦ ¬T.orig (σ.symm a) c), fun _ ↦ prob_nonneg _,
    fun a b hab ↦ T.separated (σ.symm.injective.ne hab), ?_, ?_, ?_⟩
  · exact (avg_equiv σ.symm (fun i ↦ prob (fun c ↦ ¬T.orig i c))).le.trans T.holes
  · exact (avg_equiv σ.symm (fun i ↦ sqErr (T.row i))).le.trans T.squares
  · apply (product_of_commutation L).trans; linarith only [hc,hp]

end NormalRows
end LatinStability713
#print axioms LatinStability713.product_of_commutation
#print axioms LatinStability713.SampledRows.normalize
#print axioms LatinStability713.NormalRows.relabel
