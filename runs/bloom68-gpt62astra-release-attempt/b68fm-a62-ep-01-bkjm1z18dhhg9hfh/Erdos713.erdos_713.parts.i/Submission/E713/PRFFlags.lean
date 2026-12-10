import Submission.E713.PRFLocal

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counts on the actual graph neighborhoods. Even if squared degrees have a large
tail, the errors on covered flags are bounded by a *first*-moment deficit. -/

open SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PRF

variable {V K : Type} [Fintype V] [AddCommGroup K]

def Affine (t : Table V) (keep : Set V) (f : V → K) (g : K) (p : V × V) : Prop :=
  t.dom p.1 p.2 ∧ p.1 ∈ keep ∧ p.2 ∈ keep ∧ t.tr p.1 p.2 ∈ keep ∧
    f (t.tr p.1 p.2) = g - f p.1 - f p.2

def HasRef (G : SimpleGraph V) (keep : Set V) (f : V → K) (w : V) (p : V × V) : Prop :=
  ∃ r, G.Adj w r ∧ r ∈ keep ∧ f r = 2 • f p.1 - f p.2

noncomputable def flagCount (G : SimpleGraph V) (w : V) (P : V × V → Prop) :=
  num (fun p : V × V ↦ P p ∧ G.Adj w p.1 ∧ G.Adj w p.2)

variable (G : SimpleGraph V) (t : Table V) (cl : Closed G t) (keep : Set V) (f : V → K) (g : K)

omit [Fintype V] in
/-- Strip the two adjacency conditions by working on the product of the neighborhood with itself. -/
theorem flagCount_local (w : V) (P : V × V → Prop) : flagCount G w P =
    num (fun p : G.neighborSet w × G.neighborSet w ↦ P (p.1.val,p.2.val)) := by
  apply Nat.card_congr
  exact ⟨fun p ↦ ⟨(⟨p.1.1,p.2.2.1⟩,⟨p.1.2,p.2.2.2⟩),p.2.1⟩,
    fun p ↦ ⟨(p.1.1.1,p.1.2.1),p.2,p.1.1.2,p.1.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Sum flag counts in the other order, with a possibly witness-dependent test. -/
theorem sum_flagCount (P : V → V × V → Prop) :
    ∑ w, flagCount G w (P w) =
      ∑ p : V × V, num (fun w ↦ P w p ∧ G.Adj w p.1 ∧ G.Adj w p.2) := by
  simp only [flagCount, num_eq_sum]
  rw [Finset.sum_comm]

include cl in
/-- A good ordered pair contributes at exactly three witnesses. -/
theorem sum_good_flags (E : V × V → Prop) (dom : ∀ p, E p → t.dom p.1 p.2) :
    ∑ w, flagCount G w E = 3 * num E := by
  rw [sum_flagCount G (fun _ ↦ E), num_eq_sum E, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : E p
  · simp only [if_pos hp, mul_one]
    calc
      _ = num (fun w ↦ w ∈ G.commonNeighbors p.1 p.2) := num_congr (fun w ↦
        ⟨fun hh ↦ G.mem_commonNeighbors.mpr ⟨hh.2.1.symm,hh.2.2.symm⟩,
          fun hh ↦ ⟨hp,(G.mem_commonNeighbors.mp hh).1.symm,(G.mem_commonNeighbors.mp hh).2.symm⟩⟩)
      _ = 3 := cl.cc (dom p hp)
  · simp [hp]

/-- The cap `F ≤ q²` protects against large degrees. On smaller degrees the
local error bound `B ≤ 4(d²-F)` applies instead. -/
private lemma flag_charge_aux {q d F B : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hFq : F ≤ q^2) (hFd : F ≤ d^2) (hBF : B ≤ F) (hBD : B ≤ 4*(d^2-F)) :
    B ≤ 12*(q*d - F) := by
  rcases le_total d q with h | h
  · nlinarith only [hBD, hFd, mul_nonneg hd (sub_nonneg.mpr h)]
  · by_cases h' : d ≤ 2*q
    · nlinarith only [hBD, hFq, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]
    · nlinarith only [hBF, hFq, mul_nonneg hq (sub_nonneg.mpr (le_of_not_ge h')), sq_nonneg q]

include cl in
/-- The failed covered flags at a vertex can be charged to its degree and its
deficit in good flags, without a maximum-degree assumption. -/
theorem flag_charge (w : V) :
    let E := Affine t keep f g
    let F := flagCount G w E
    let B := flagCount G w (fun p ↦ E p ∧ ¬HasRef G keep f w p)
    (B : ℝ) ≤ 12 * (Real.sqrt (3 * (Nat.card V : ℝ)) * G.degree w - F) := by
  let E := Affine t keep f g
  let F := flagCount G w E
  let B := flagCount G w (fun p ↦ E p ∧ ¬HasRef G keep f w p)
  let N := G.neighborSet w
  let E' (p : N × N) := E (p.1.val,p.2.val)
  let d := G.degree w
  let q := Real.sqrt (3 * (Nat.card V : ℝ))
  change (B : ℝ) ≤ 12 * (q*d - F)
  have hF : F = num E' := flagCount_local G w E
  have hsize : Nat.card (N × N) = d^2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, pow_two]
  have hq : q^2 = 3 * (Nat.card V : ℝ) := Real.sq_sqrt (by positivity)
  apply flag_charge_aux (Real.sqrt_nonneg _) (Nat.cast_nonneg d)
  · rw [hq]
    have h1 : F ≤ 3 * Nat.card V :=
      (num_mono (p := fun p : V × V ↦ E p ∧ G.Adj w p.1 ∧ G.Adj w p.2)
        (q := fun p ↦ t.dom p.1 p.2 ∧ G.Adj w p.1 ∧ G.Adj w p.2)
        (fun p hh ↦ ⟨hh.1.1, hh.2⟩)).trans (cl.flags w)
    exact_mod_cast h1
  · exact_mod_cast (hF.le.trans ((num_le_card E').trans_eq hsize))
  · have hBF : B ≤ F := num_mono (p := fun p : V × V ↦
        (E p ∧ ¬HasRef G keep f w p) ∧ G.Adj w p.1 ∧ G.Adj w p.2)
      (q := fun p ↦ E p ∧ G.Adj w p.1 ∧ G.Adj w p.2) (fun p hh ↦ ⟨hh.1.1,hh.2⟩)
    exact_mod_cast hBF
  · let L (x : N) := cutRow N (t.tr x.val) (t.inv x.val)
    let f' (x : N) := f x.val
    let keep' (x : N) := x.val ∈ keep
    have hlaw (x y : N) (he : E' (x,y)) : keep' (L x y) ∧ f' (L x y) = g - f' x - f' y := by
      have hh : t.tr x.val y.val ∈ N :=
        (cl.complete he.1 ((show G.Adj w x.val from x.property).symm) ((show G.Adj w y.val from y.property).symm)).symm
      have hL : (L x y).val = t.tr x.val y.val := cutRow_of_mem _ _ y hh
      simpa only [f', keep', hL] using he.2.2.2
    let M (p : N × N) := ¬∃ u : N, keep' u ∧ f' u = 2 • f' p.1 - f' p.2
    have hB : B ≤ num M := by
      dsimp only [B]
      rw [flagCount_local]
      apply num_mono (q := M)
      rintro ⟨x,y⟩ ⟨_, hm⟩ ⟨u, hu, he⟩
      exact hm ⟨u.val,u.property,hu,he⟩
    have hh : B ≤ 4 * num (fun p ↦ ¬E' p) := hB.trans (reflect_count L f' g keep' E' hlaw)
    have htot := num_add_num_not E'
    rw [← hF, hsize] at htot
    have hsum : (F : ℝ) + num (fun p ↦ ¬E' p) = (d : ℝ)^2 := by exact_mod_cast htot
    have hh' : (B : ℝ) ≤ 4 * (num (fun p ↦ ¬E' p) : ℝ) := by exact_mod_cast hh
    linarith

end Erdos713Partial.Prism.PRF
