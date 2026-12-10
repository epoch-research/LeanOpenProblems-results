import Submission.Proof.PanelMGF21

/-!
# Concentration of products of loads of sampled prime panels

For independent uniform phases in disjoint panels, we simultaneously control
the partially loaded sums on the future single-residue fibers. Their conditional
fluctuations cost the product of the panel masses, even when the interval is
longer than the moduli.  Fibers use actual subsets, not independent sites.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos970.Panel21

structure Bin where
  count : ℕ
  modPred : Fin count → ℕ
  h : ℝ

def Bin.p (b : Bin) (i : Fin b.count) : ℕ := b.modPred i + 1
instance (b : Bin) (i : Fin b.count) : NeZero (b.p i) := ⟨Nat.succ_ne_zero _⟩
lemma Bin.pos (b : Bin) (i : Fin b.count) : 0 < b.p i := Nat.succ_pos _

abbrev Bin.Label (b : Bin) := (i : Fin b.count) → Fin (b.p i)
def Bin.s (b : Bin) : ℝ := ∑ q, 1/(b.p q : ℝ)
lemma Bin.s_nonneg (b : Bin) : 0 ≤ b.s := sum_nonneg fun _ _ => by positivity

def Env : List Bin → Type
  | [] => Unit
  | b :: bs => Env bs × b.Label

@[instance_reducible] def envFin : (bs : List Bin) → Fintype (Env bs)
  | [] => inferInstanceAs (Fintype Unit)
  | b :: bs => letI : Fintype (Env bs) := envFin bs
               inferInstanceAs (Fintype (Env bs × b.Label))
instance (bs : List Bin) : Fintype (Env bs) := envFin bs

def envAny : (bs : List Bin) → Env bs
  | [] => ()
  | _ :: bs => (envAny bs, fun _ => 0)
instance (bs : List Bin) : Nonempty (Env bs) := ⟨envAny bs⟩

def load (b : Bin) (z : b.Label) (j : ℕ) : ℝ := ∑ q, if j % b.p q = (z q).val then 1 else 0

def mult : (bs : List Bin) → Env bs → ℕ → ℝ
  | [], _, _ => 1
  | b :: bs, z, j => load b z.2 j * mult bs z.1 j

def row (bs : List Bin) (S : Finset ℕ) (z : Env bs) : ℝ := ∑ j∈S, mult bs z j

def fiber (S : Finset ℕ) (b : Bin) (q : Fin b.count) (a : Fin (b.p q)) : Finset ℕ :=
  S.filter fun j => j % b.p q = a.val

lemma mult_nonneg (bs : List Bin) (z : Env bs) (j : ℕ) : 0 ≤ mult bs z j := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih => exact mul_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (ih _)

lemma row_nonneg (bs : List Bin) (S : Finset ℕ) (z : Env bs) : 0 ≤ row bs S z :=
  sum_nonneg fun _ _ => mult_nonneg _ _ _

lemma row_cons (b : Bin) (bs : List Bin) (S : Finset ℕ) (z : Env bs) (ξ : b.Label) :
    row (b::bs) S (z,ξ) = ∑ q, row bs (fiber S b q (ξ q)) z := by
  simp only [row, mult, load, sum_mul, ite_mul, one_mul, zero_mul, fiber, sum_filter]
  rw [sum_comm]

lemma fiber_mean (b : Bin) (bs : List Bin) (S : Finset ℕ) (z : Env bs) :
    ∑ q, avg (fun a => row bs (fiber S b q a) z) = b.s * row bs S z := by
  unfold Bin.s; rw [sum_mul]
  apply sum_congr rfl; intro q _
  unfold avg; simp only [row,fiber,sum_filter,Fintype.card_fin,one_div,inv_mul_eq_div]
  congr 1; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  let a : Fin (b.p q) := ⟨j%(b.p q), Nat.mod_lt _ (b.pos _)⟩
  simpa [a, Fin.ext_iff] using (sum_ite_eq univ a (fun _ => mult bs z j))

/-- The exact cylinder-size hypothesis, inherited by every one-panel fiber. -/
def Fits : List Bin → Finset ℕ → ℝ → Prop
  | [], S, y => (S.card:ℝ) ≤ 1+y
  | b::bs, S, y => Fits bs S y ∧ ∀ q a, Fits bs (fiber S b q a) (y / b.p q)

def price : List Bin → ℝ
  | [] => 1
  | b::bs => b.h * price bs

def intensity : List Bin → ℝ
  | [] => 1
  | b::bs => b.s * intensity bs

def families : List Bin → ℝ
  | [] => 1
  | b::bs => (4 + ∑ q, (b.p q : ℝ)) * families bs

lemma one_le_families (bs : List Bin) : 1 ≤ families bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change 1 ≤ (4 + _) * families bs
    have h : 0 ≤ ∑ q, (b.p q : ℝ) := by positivity
    nlinarith [mul_nonneg h (by linarith : 0 ≤ families bs)]

def Allowed (K : ℝ) (bs : List Bin) : Prop :=
  ∀ b ∈ bs, 0 < b.h ∧ b.h ≤ 1 ∧ b.s ≤ b.h ∧ ∀ q, K ≤ b.h * b.p q

lemma allowed_tail {K : ℝ} {b : Bin} {bs : List Bin} (h : Allowed K (b::bs)) : Allowed K bs :=
  fun c hc => h c (List.mem_cons_of_mem _ hc)

lemma price_pos {K : ℝ} {bs : List Bin} (h : Allowed K bs) : 0 < price bs := by
  induction bs with
  | nil => exact one_pos
  | cons b bs ih => exact mul_pos (h b (List.mem_cons_self ..)).1 (ih (allowed_tail h))

section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]

lemma loose_panel (X : ∀ i, K i → ℝ) {M D : ℝ} (hM : 0 < M) (hD : 1 ≤ D)
    (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ M) (hμ : (∑ i, avg (X i)) ≤ M) :
    Pr (fun z : (∀ i, K i) => 4*D*M < ∑ i, X i (z i)) ≤ Real.exp (-D) := by
  have ht := signed_tail X (t:=M⁻¹) (u:=4*D-1) hX (by simp [abs_of_pos hM,hM.ne'])
  refine (Pr_mono (fun z hz => ?_)).trans (ht.trans ?_)
  · rw [← div_eq_inv_mul, le_div_iff₀ hM]; linarith
  · apply Real.exp_le_exp.mpr
    have hv : (M⁻¹^2*M)*(∑ i, avg (X i)) ≤ 1 := by
      grw [hμ]; field_simp; rfl
    linarith

lemma close_panel (X : ∀ i, K i → ℝ) {D C K₀ r : ℝ} (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hl : 16*D^3*C^2 ≤ K₀) (hr : K₀ ≤ r)
    (hX : ∀ i a, 0 ≤ X i a ∧ X i a ≤ C*(1+r/K₀))
    (hμ : (∑ i, avg (X i)) ≤ C*(1+r)) :
    Pr (fun z : (∀ i, K i) => r/D ≤ |(∑ i, X i (z i)) - ∑ i, avg (X i)|) ≤
      2*Real.exp (-D) := by
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hl1 : 1 ≤ 16*D^3*C^2 := by
    calc (1:ℝ) ≤ 16*1^3*1^2 := by norm_num
         _ ≤ _ := by gcongr
  have hk : 0 < K₀ := by linarith
  have hr0 : 0 < r := by linarith
  have hK0 : 4*D^2*C ≤ K₀ := by
    refine le_trans ?_ hl
    calc 4*D^2*C ≤ 16*D^2*C*(D*C) := by nlinarith [one_le_mul_of_one_le_of_one_le hD hC, mul_nonneg (by positivity : 0≤D^2*C) (by nlinarith [one_le_mul_of_one_le_of_one_le hD hC] : 0≤D*C-1)]
         _ = _ := by ring
  have hX' (i) (a : K i) : 0 ≤ X i a ∧ X i a ≤ 2*C*r/K₀ := by
    refine ⟨(hX i a).1, (hX i a).2.trans ?_⟩
    rw [le_div_iff₀ hk]; field_simp; nlinarith [mul_le_mul_of_nonneg_left hr hc.le]
  have ht : 2*D^2/r * (2*C*r/K₀) ≤ 1 := by
    field_simp; nlinarith
  have htail := tail X (t:=2*D^2/r) (u:=r/D) hX' (by positivity) ht
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hm : ∑ i, avg (X i) ≤ 2*C*r := hμ.trans (by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ r by linarith) hc.le])
  grw [hm]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : 0≤ D*r^2)]

end
end Erdos970.Panel21
