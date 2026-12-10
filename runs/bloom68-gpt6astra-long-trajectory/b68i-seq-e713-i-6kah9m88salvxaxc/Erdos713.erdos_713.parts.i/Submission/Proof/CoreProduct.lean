import Submission.Proof.CoreMask
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit complete products on the physical graph; only a LOCAL B-degree
bound is used. All common roots are included, whether or not they carry demand. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def Allowed (B : SimpleGraph V) (Q : SquareKey V) : Prop := ∀ p ∈ Q, p ∉ B.edgeFinset

/-- Explicit input, not an output of any retuning or source-forcing theorem. -/
structure CompleteProduct (G B : SimpleGraph V) (b : ℝ) (t : Sym2 V → ℝ)
    (w : SquareWeight G) : Prop where
  b_pos : 0 < b
  factor_pos : ∀ e, 0 < t e
  factor_le_one : ∀ e, t e ≤ 1
  product : ∀ Q ∈ squares G,
    w.weight Q = if Allowed B Q then b * ∏ e ∈ squareEdges G Q, t e else 0

def rootAtom (G : SimpleGraph V) (t : Sym2 V → ℝ) (a c u : V) : ℝ :=
  if G.Adj a u ∧ G.Adj c u then t s(a,u) * t s(c,u) else 0

theorem rootAtom_symm (G : SimpleGraph V) (t : Sym2 V → ℝ) (a c u : V) :
    rootAtom G t a c u = rootAtom G t c a u := by
  simp only [rootAtom, and_comm, mul_comm]

def atom (G : SimpleGraph V) (t : Sym2 V → ℝ) (p : Sym2 V) (u : V) : ℝ :=
  Sym2.lift ⟨fun a c => rootAtom G t a c u, fun a c => rootAtom_symm G t a c u⟩ p

@[simp] theorem atom_mk (G : SimpleGraph V) (t : Sym2 V → ℝ) (a c u : V) :
    atom G t s(a,c) u = rootAtom G t a c u := rfl

def width (G : SimpleGraph V) (t : Sym2 V → ℝ) (p : Sym2 V) : ℝ := ∑ u, atom G t p u

def holes (B : SimpleGraph V) (u : V) : Finset V := insert u (B.neighborFinset u)

def holeMass (G B : SimpleGraph V) (t : Sym2 V → ℝ) (p : Sym2 V) (u : V) : ℝ :=
  ∑ v ∈ holes B u, atom G t p v

/-- The degree of B induced on each ORIGINAL G-neighbourhood. No global degree bound. -/
def LocalNine (G B : SimpleGraph V) : Prop :=
  ∀ a u, G.Adj a u → ((G.neighborFinset a).filter (B.Adj u)).card ≤ 9

namespace CompleteProduct
variable {G B : SimpleGraph V} {b : ℝ} {t : Sym2 V → ℝ} {w : SquareWeight G}
    (P : CompleteProduct G B b t w)
include P

theorem atom_nonneg (p : Sym2 V) (u : V) : 0 ≤ atom G t p u := by
  induction p using Sym2.inductionOn with
  | _ a c =>
    unfold atom; change 0 ≤ rootAtom G t a c u
    unfold rootAtom
    split_ifs <;> first | exact mul_nonneg (P.factor_pos _).le (P.factor_pos _).le | exact le_rfl

theorem atom_le_one (p : Sym2 V) (u : V) : atom G t p u ≤ 1 := by
  induction p using Sym2.inductionOn with
  | _ a c =>
    rw [atom_mk]; unfold rootAtom
    split_ifs
    · exact mul_le_one₀ (P.factor_le_one _) (P.factor_pos _).le (P.factor_le_one _)
    · norm_num

theorem atom_pos {p : Sym2 V} {u : V} (h : IsWedge G (p,u)) : 0 < atom G t p u := by
  induction p using Sym2.inductionOn with
  | _ a c =>
    have hh := (isWedge_mk G a c u).mp h
    simp only [atom_mk, rootAtom, if_pos hh.2]
    exact mul_pos (P.factor_pos _) (P.factor_pos _)

theorem width_nonneg (p : Sym2 V) : 0 ≤ width G t p := sum_nonneg (fun u _ => P.atom_nonneg p u)

theorem hole_nonneg (p : Sym2 V) (u : V) : 0 ≤ holeMass G B t p u :=
  sum_nonneg (fun v _ => P.atom_nonneg p v)

theorem hole_le_width (p : Sym2 V) (u : V) : holeMass G B t p u ≤ width G t p :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => P.atom_nonneg p v)

theorem local_hole_le_ten (h9 : LocalNine G B) (a c u : V) (hau : G.Adj a u) :
    holeMass G B t s(a,c) u ≤ 10 := by
  let A := insert u ((G.neighborFinset a).filter (B.Adj u))
  have hsub : A ⊆ holes B u := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (G.mem_neighborFinset a v |>.mp (mem_filter.mp hv).1 |> fun _ =>
        B.mem_neighborFinset u v |>.mpr (mem_filter.mp hv).2)
  have he : holeMass G B t s(a,c) u = ∑ v ∈ A, atom G t s(a,c) v := by
    symm
    apply sum_subset hsub
    intro v hv hn
    have hva : ¬ G.Adj a v := by
      intro ha
      apply hn
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨G.mem_neighborFinset a v |>.mpr ha,
          B.mem_neighborFinset u v |>.mp hv⟩)
    simp [atom_mk, rootAtom, hva]
  rw [he]
  calc
    _ ≤ ∑ _v ∈ A, (1 : ℝ) := sum_le_sum (fun v _ => P.atom_le_one _ v)
    _ = (A.card : ℝ) := by simp
    _ ≤ 10 := by
      have hc : A.card ≤ 10 := (card_insert_le ..).trans (by have := h9 a u hau; omega)
      exact_mod_cast hc

theorem four_factor {a c u v : V} (hs : IsSquare G (a,u) (v,c)) :
    (∏ e ∈ squareEdges G (squareKey (a,u) (v,c)), t e) =
      (t s(a,u)*t s(c,u))*(t s(a,v)*t s(c,v)) := by
  rw [squareEdges_key hs]
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,_,_,_,_⟩
  have hvz : s(v,c) = s(c,v) := Sym2.eq_swap
  have huz : s(u,c) = s(c,u) := Sym2.eq_swap
  rw [hvz,huz]
  simp [h1,h2,h3,h4,h5,h6,Ne.symm h1,Ne.symm h2,Ne.symm h3,
    Ne.symm h4,Ne.symm h5,Ne.symm h6]
  ring

theorem matrix_product (a c u v : V) (hac : a ≠ c) (hp : ¬B.Adj a c) :
    w.matrix s(a,c) s(u,v) =
      if v ∉ holes B u then b * atom G t s(a,c) u * atom G t s(a,c) v else 0 := by
  by_cases hg : v ∉ holes B u
  · rw [if_pos hg]
    have huv : u ≠ v := by intro h; apply hg; simp [holes,h]
    have huvB : ¬B.Adj u v := by intro h; apply hg; simp [holes,h]
    by_cases hu : G.Adj a u ∧ G.Adj c u
    · by_cases hv : G.Adj a v ∧ G.Adj c v
      · have hs : IsSquare G (a,u) (v,c) :=
          ⟨hu.1.ne,hv.1.ne,hac,huv,hu.2.ne.symm,hv.2.ne.symm,
            hu.1,hv.2.symm,hv.1,hu.2.symm⟩
        have hsq : s(s(a,c),s(u,v)) ∈ squares G := mem_squares_iff.mpr ⟨(a,u),(v,c),hs,rfl⟩
        have ha : Allowed B s(s(a,c),s(u,v)) := by simp [Allowed,hp,huvB]
        rw [SquareWeight.matrix,if_pos hsq, P.product _ hsq, if_pos ha]
        change b * (∏ e ∈ squareEdges G (squareKey (a,u) (v,c)), t e) = _
        rw [P.four_factor hs]
        simp only [atom_mk, rootAtom, if_pos hu, if_pos hv]
        ring
      · rw [w.matrix_off (by simpa [pair_actual_iff,isWedge_mk,hac,hv])]
        simp [atom_mk, rootAtom, hv]
    · rw [w.matrix_off (by simpa [pair_actual_iff,isWedge_mk,hac,hu])]
      simp [atom_mk, rootAtom, hu]
  · rw [if_neg hg]
    by_cases hsq : s(s(a,c),s(u,v)) ∈ squares G
    · have huv : u ≠ v := (pair_actual_iff G s(a,c) u v |>.mp hsq).2.2
      have hbuv : B.Adj u v := by
        have hv : v ∈ holes B u := Classical.not_not.mp hg
        simpa [holes, Ne.symm huv] using hv
      have ha : ¬Allowed B s(s(a,c),s(u,v)) := by simp [Allowed,hbuv]
      rw [SquareWeight.matrix,if_pos hsq,P.product _ hsq,if_neg ha]
    · exact w.matrix_off hsq

theorem root_formula (a c u : V) (hac : a ≠ c) (hp : ¬B.Adj a c) :
    w.q s(a,c) u = b * atom G t s(a,c) u *
      (width G t s(a,c) - holeMass G B t s(a,c) u) := by
  let f := atom G t s(a,c)
  have hh := sum_mask_subset univ (holes B u) (subset_univ _) f
  have he : (∑ v, if v ∉ holes B u then f v else 0) =
      width G t s(a,c) - holeMass G B t s(a,c) u := by
    have hsum : (∑ v, if v ∉ holes B u then f v else 0) +
        (∑ v ∈ holes B u, f v) = ∑ v, f v := by
      rw [← hh, ← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ holes B u <;> simp only [hv, not_true_eq_false,
        not_false_eq_true, if_true,if_false,zero_add,add_zero]
    change _ = (∑ v, f v) - (∑ v ∈ holes B u, f v)
    linarith
  calc
    _ = ∑ v, if v ∉ holes B u then b*f u*f v else 0 := by
      unfold SquareWeight.q
      exact sum_congr rfl (fun v _ => P.matrix_product a c u v hac hp)
    _ = (b*f u)*(∑ v, if v ∉ holes B u then f v else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      split_ifs <;> simp
    _ = _ := by rw [he]

theorem q_upper (a c u : V) (hac : a ≠ c) (hp : ¬B.Adj a c) :
    w.q s(a,c) u ≤ b * width G t s(a,c) := by
  rw [P.root_formula a c u hac hp]
  calc
    _ ≤ b * atom G t s(a,c) u * width G t s(a,c) := by
      apply mul_le_mul_of_nonneg_left (sub_le_self _ (P.hole_nonneg _ _))
      exact mul_nonneg P.b_pos.le (P.atom_nonneg _ _)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (P.atom_le_one s(a,c) u) P.b_pos.le
      simpa using mul_le_mul_of_nonneg_right hh (P.width_nonneg _)

theorem demand_lower (h9 : LocalNine G B) (a c : V) (hac : a ≠ c) (hp : ¬B.Adj a c) :
    b/2 * ((width G t s(a,c))^2 - 10 * width G t s(a,c)) ≤ w.demand s(a,c) := by
  let Z := width G t s(a,c)
  let f := atom G t s(a,c)
  have hpoint (u : V) : b*f u*(Z-10) ≤ w.q s(a,c) u := by
    rw [P.root_formula a c u hac hp]
    by_cases hau : G.Adj a u
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (P.local_hole_le_ten h9 a c u hau) Z)
        (mul_nonneg P.b_pos.le (P.atom_nonneg _ _))
    · simp [f,atom_mk,rootAtom,hau]
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun u _ => hpoint u)
  rw [w.total_q] at hsum
  have he : (∑ u, b*f u*(Z-10)) = b*(Z-10)*Z := by
    calc
      _ = ∑ u, (b*(Z-10))*f u := sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [← mul_sum]; rfl
  rw [he] at hsum
  change b/2 * (Z^2-10*Z) ≤ _
  nlinarith only [hsum]

end CompleteProduct
end
end SquareCore
