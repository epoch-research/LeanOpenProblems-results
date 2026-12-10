import Submission.Proof.Work.MixedLocal20
import Submission.Proof.Plan20.MixedSchedule
import Submission.Proof.Work.PolarFamily32

/-!
.                                                        

                                                                                         
                                                                                         
                                                                                          
                                             
-/

noncomputable section
namespace Erdos1083.MixedPacket20

open Finset MixedSchedule MarkerCut10 MvPolynomial PolarClaims5 PolarForest32
open scoped Classical

variable {A B : ℕ}

/-- .                                                                                   
                                                                          -/
structure Bins (F : Family A B) (s : ScheduleData A B) (c0 cBin : ℕ)
    (i : F.ι) (E : Finset (F.Pair i)) where
  n : ℕ
  X0 : Fin n → Finset (F.Left i)
  Y0 : Fin n → Finset (F.Right i)
  E0 : Fin n → Finset (F.Pair i)
  n_le : n ≤ cBin * s.U^s.H
  X_sub : ∀ a, X0 a ⊆ F.X i
  Y_sub : ∀ a, Y0 a ⊆ F.Y i
  E_sub : ∀ a, E0 a ⊆ E
  ends : ∀ a, E0 a ⊆ X0 a ×ˢ Y0 a
  red_load : ∀ a, s.U^s.H * (X0 a).card ≤ c0 * F.R i ^ A
  blue_load : ∀ a, s.U * (Y0 a).card ≤ c0 * F.R i ^ B

variable {F : Family A B} {s : ScheduleData A B} {c0 cBin C d : ℕ}
variable {ε η : ℝ} {i : F.ι} {E : Finset (F.Pair i)}

/-- .                                                                                     
                                                                                             -/
structure Pass (b : Bins F s c0 cBin i E) (C d : ℕ) (ε η : ℝ)
    (loc : F.Right i → Point s.H) where
  factor : Fin b.n → Poly s.H
  factor_nonzero : ∀ a, factor a ≠ 0
  factor_degree : ∀ a, (factor a).totalDegree ≤ d * s.V
  ns : ℕ
  leaves : Fin ns → StrictLeaf F s.M i
  ns_le : ns ≤ cBin * (2*C) * s.T^s.H
  bin : Fin ns → Fin b.n
  verts : ∀ j, (leaves j).Xc ⊆ b.X0 (bin j) ∧ (leaves j).Yc ⊆ b.Y0 (bin j)
  edge_sub : ∀ j, (leaves j).E ⊆ b.E0 (bin j)
  strict_local : ∀ j, ∀ y ∈ (leaves j).Yc, eval (loc y) (factor (bin j)) ≠ 0
  cover_local : ∀ a, ∀ e ∈ b.E0 a, eval (loc e.2) (factor a) = 0 ∨
    ∃ j, bin j = a ∧ e ∈ (leaves j).E
  common_radius : ∃ r : ℕ, ∀ j, (leaves j).r = r
  packing : ∑ j, price A B (leaves j).r ε ≤ η * price A B (F.R i) ε

namespace Pass
variable {b : Bins F s c0 cBin i E} {loc : F.Right i → Point s.H} (t : Pass b C d ε η loc)

/-- .                                                                        -/
def Pwall : Poly s.H := ∏ a, t.factor a

theorem nonzero : t.Pwall ≠ 0 := prod_ne_zero_iff.mpr fun a _ => t.factor_nonzero a

theorem degree_le : t.Pwall.totalDegree ≤ cBin * s.U^s.H * d * s.V := calc
  _ ≤ ∑ a, (t.factor a).totalDegree := totalDegree_finsetProd univ t.factor
  _ ≤ ∑ _a : Fin b.n, d * s.V := sum_le_sum fun a _ => t.factor_degree a
  _ = b.n * (d*s.V) := by simp
  _ ≤ (cBin * s.U^s.H) * (d*s.V) := Nat.mul_le_mul_right _ b.n_le
  _ = _ := by rw [Nat.mul_assoc (cBin * s.U^s.H)]

/-- .                                                                             -/
theorem eval_wall_iff (w : Point s.H) : eval w t.Pwall = 0 ↔ ∃ a, eval w (t.factor a) = 0 := by
  simp [Pwall, prod_eq_zero_iff]

/-- .                                                                                      -/
theorem mem_leaf_iff (a : Fin b.n) (e : F.Pair i) :
    (∃ j, t.bin j = a ∧ e ∈ (t.leaves j).E) ↔
      e ∈ b.E0 a ∧ eval (loc e.2) (t.factor a) ≠ 0 := by
  constructor
  · rintro ⟨j,rfl,he⟩
    exact ⟨t.edge_sub j he, t.strict_local j e.2 (mem_product.mp ((t.leaves j).ends he)).2⟩
  · rintro ⟨he,hn⟩
    exact (t.cover_local a e he).resolve_left hn

/-- .                                                                                   
                                                    -/
theorem cover (a : Fin b.n) (e : F.Pair i) (he : e ∈ b.E0 a) :
    eval (loc e.2) t.Pwall = 0 ∨ ∃ j, e ∈ (t.leaves j).E := by
  rcases t.cover_local a e he with hw | ⟨j,_,hj⟩
  · exact Or.inl ((t.eval_wall_iff _).mpr ⟨a,hw⟩)
  · exact Or.inr ⟨j,hj⟩

theorem original (j : Fin t.ns) : (t.leaves j).E ⊆ E :=
  (t.edge_sub j).trans (b.E_sub _)

/-- .                                                                  -/
def wallEdges : Finset (F.Pair i) := E.filter fun e => eval (loc e.2) t.Pwall = 0

@[simp] theorem mem_wallEdges (e : F.Pair i) :
    e ∈ t.wallEdges ↔ e ∈ E ∧ eval (loc e.2) t.Pwall = 0 := mem_filter

/-- .                                                                                  
                                                                                          -/
theorem card_cover (S : Finset (F.Pair i)) (hS : ∀ e ∈ S, ∃ a, e ∈ b.E0 a) :
    S.card ≤ t.wallEdges.card + ∑ j, (t.leaves j).E.card := by
  have hs : S ⊆ t.wallEdges ∪ univ.biUnion (fun j => (t.leaves j).E) := by
    intro e he
    obtain ⟨a,ha⟩ := hS e he
    rcases t.cover a e ha with hw | ⟨j,hj⟩
    · exact mem_union_left _ ((t.mem_wallEdges e).mpr ⟨b.E_sub a ha,hw⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

end Pass

/-- .                                                                                 
                                                                                                 -/
theorem pass_atScale (hH : 1 ≤ s.H) (hC : 1 ≤ C) (cut : CutFamily.{0} s.H C d)
    {r : ℕ} (hr : s.AtScale c0 (cBin*(2*C)) ε η (F.R i) r) (hE : E ⊆ F.flags i)
    (loc : F.Right i → Point s.H) (p : F.Left i → Poly s.H)
    (hv : ∀ x ∈ F.X i, p x ≠ 0 ∧ (p x).totalDegree ≤ 2)
    (hEq : ∀ e ∈ E, eval (loc e.2) (p e.1) = 0) (b : Bins F s c0 cBin i E) :
    Nonempty (Pass b C d ε η loc) := by
  classical
  obtain ⟨one,half,comp,sizes,pay⟩ := hr
  let q (a : Fin b.n) : MixedLocal20.Packets C d s.v (b.X0 a) (b.Y0 a) (b.E0 a) loc :=
    Classical.choice (MixedLocal20.exists_packets cut hH hC s.v (b.X0 a) (b.Y0 a) (b.E0 a)
      (b.ends a) loc p (fun x hx => hv x (b.X_sub a hx)) (fun e he => hEq e (b.E_sub a he)))
  let J := (a : Fin b.n) × Fin (q a).ns
  let f : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have fan : Fintype.card J ≤ cBin * (2*C) * s.T^s.H := calc
    _ = ∑ a, (q a).ns := by simp [J, Fintype.card_sigma]
    _ ≤ ∑ _a : Fin b.n, 2*C*s.V^s.H := sum_le_sum fun a _ => (q a).ns_le
    _ = b.n * (2*C*s.V^s.H) := by simp
    _ ≤ (cBin*s.U^s.H) * (2*C*s.V^s.H) := Nat.mul_le_mul_right _ b.n_le
    _ = _ := by rw [ScheduleData.T, mul_pow]; ac_rfl
  have fit (a : Fin b.n) (j : Fin (q a).ns) :=
    sizes _ _ _ _ (b.red_load a) (b.blue_load a) ((q a).red_load j) ((q a).blue_load j)
  let leaf (w : J) : StrictLeaf F s.M i :=
    { r := r, r_one := one, half := half, comparable := comp
      Xc := (q w.1).xs w.2, Yc := (q w.1).ys w.2, E := (q w.1).es w.2
      X_sub := ((q w.1).xs_sub w.2).trans (b.X_sub w.1)
      Y_sub := ((q w.1).ys_sub w.2).trans (b.Y_sub w.1)
      X_size := (fit w.1 w.2).1, Y_size := (fit w.1 w.2).2
      eligible := ((q w.1).es_sub w.2).trans ((b.E_sub w.1).trans hE)
      ends := (q w.1).es_product w.2 }
  refine ⟨{ factor := fun a => (q a).P, factor_nonzero := fun a => (q a).nonzero
            factor_degree := fun a => (q a).degree_le, ns := Fintype.card J
            leaves := leaf ∘ f, ns_le := fan, bin := fun j => (f j).1
            verts := fun j => ⟨(q (f j).1).xs_sub _, (q (f j).1).ys_sub _⟩
            edge_sub := fun j => (q (f j).1).es_sub _, strict_local := fun j => (q (f j).1).strict _
            cover_local := ?_, common_radius := ⟨r,fun _ => rfl⟩, packing := ?_ }⟩
  · intro a e he
    rcases (q a).cover e he with hw | ⟨j,hj⟩
    · exact Or.inl hw
    · obtain ⟨k,hk⟩ := f.surjective (⟨a,j⟩ : J)
      refine Or.inr ⟨k, congrArg Sigma.fst hk, ?_⟩
      change e ∈ (leaf (f k)).E
      rw [hk]
      exact hj
  · change (∑ _j : Fin (Fintype.card J), price A B r ε) ≤ _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fan)
      (Real.rpow_nonneg (Nat.cast_nonneg r) _)).trans pay

/-- .                                                                                   
                                                                                           -/
abbrev Runs (F : Family A B) (s : ScheduleData A B) (c0 cBin C d : ℕ) (ε η : ℝ) : Prop :=
  ∀ (i : F.ι), s.Rmin ≤ F.R i → ∀ (E : Finset (F.Pair i)), E ⊆ F.flags i →
    ∀ (loc : F.Right i → Point s.H) (p : F.Left i → Poly s.H),
    (∀ x ∈ F.X i, p x ≠ 0 ∧ (p x).totalDegree ≤ 2) →
    (∀ e ∈ E, eval (loc e.2) (p e.1) = 0) →
    ∀ b : Bins F s c0 cBin i E, Nonempty (Pass b C d ε η loc)

/-- .                                                                                 
                                                                              
                                                                       -/
theorem exists_pass (F : Family A B) (hA : 2 ≤ A) (hAB : A ≤ B) (c0 cBin : ℕ)
    (hC : 1 ≤ C) (cut : CutFamily.{0} (A+B-1) C d) (hε : 0 < ε) (hη : 0 < η) :
    ∃ s : ScheduleData A B, Runs F s c0 cBin C d ε η := by
  let cFan := cBin * (2*C)
  obtain ⟨s,hs⟩ := MixedSchedule.exists_scale hA hAB c0 cFan hε hη
  refine ⟨s, ?_⟩
  intro i hi E hE loc p hv hEq b
  obtain ⟨r,hr⟩ := hs (F.R i) hi
  exact pass_atScale (by change 1 ≤ A+B-1; omega) hC cut hr hE loc p hv hEq b

end Erdos1083.MixedPacket20
