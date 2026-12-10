import FormalConjecturesUtil

/-!
# The jet and the incidence calculus of a three-row projection
-/

namespace Erdos101.ProjectJet

open Filter Set
open scoped Topology ContDiff

noncomputable section

abbrev Vec (d : Type*) := d → ℝ

abbrev P (d : Type*) := Fin 3 → Vec d

abbrev Plane := ℝ × ℝ

variable {d A : Type*} [Fintype d]

def dot (a v : Vec d) : ℝ := ∑ j, a j * v j


def rowEval (i : Fin 3) (q : Vec d) : P d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <| ((dotProductBilin ℝ ℝ).flip q).comp (LinearMap.proj i)

@[simp] theorem rowEval_apply (i : Fin 3) (q : Vec d) (p : P d) :
    rowEval i q p = dot (p i) q := rfl

def proj (p : P d) (q : Vec d) : Plane :=
  (dot (p 1) q / dot (p 0) q, dot (p 2) q / dot (p 0) q)

def Φ (q : A → Vec d) (p : P d) (i : A) : Plane := proj p (q i)

theorem proj_of_unit {p : P d} {q : Vec d} (h : dot (p 0) q = 1) :
    proj p q = (dot (p 1) q, dot (p 2) q) := by simp [proj, h]

theorem isOpen_chart (q : Vec d) : IsOpen {p : P d | dot (p 0) q ≠ 0} :=
  isOpen_ne_fun (rowEval 0 q).continuous continuous_const

theorem isOpen_seedChart [Finite A] (q : A → Vec d) :
    IsOpen {p : P d | ∀ i, dot (p 0) (q i) ≠ 0} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_chart (q i)

theorem contDiffAt_proj {n : ℕ∞ω} {p : P d} {q : Vec d} (h : dot (p 0) q ≠ 0) :
    ContDiffAt ℝ n (fun t => proj t q) p := by
  have hs (i : Fin 3) : ContDiffAt ℝ n (fun t : P d => dot (t i) q) p :=
    (rowEval i q).contDiff.contDiffAt
  exact ((hs 1).fun_div (hs 0) h).prodMk ((hs 2).fun_div (hs 0) h)

theorem contDiffAt_Φ [Fintype A] {n : ℕ∞ω} {q : A → Vec d} {p : P d}
    (h : ∀ i, dot (p 0) (q i) ≠ 0) : ContDiffAt ℝ n (Φ q) p :=
  contDiffAt_pi.2 fun i => contDiffAt_proj (h i)

def coordJet (i : Fin 3) (p : P d) (q : Vec d) : P d →L[ℝ] ℝ :=
  (dot (p 0) q)⁻¹ • rowEval i q - (dot (p i) q / (dot (p 0) q)^2) • rowEval 0 q

def projJet (p : P d) (q : Vec d) : P d →L[ℝ] Plane :=
  (coordJet 1 p q).prod (coordJet 2 p q)

private theorem hasFDerivAt_coord {p : P d} {q : Vec d} (i : Fin 3) (h : dot (p 0) q ≠ 0) :
    HasFDerivAt (fun t : P d => dot (t i) q / dot (t 0) q) (coordJet i p q) p := by
  have hinv := (hasDerivAt_inv (x := rowEval 0 q p) h).comp_hasFDerivAt p
    (rowEval 0 q).hasFDerivAt
  simpa [Function.comp_def, coordJet, div_eq_mul_inv, sub_eq_add_neg, smul_smul, add_comm] using
    (rowEval i q).hasFDerivAt.fun_mul hinv

theorem hasFDerivAt_proj {p : P d} {q : Vec d} (h : dot (p 0) q ≠ 0) :
    HasFDerivAt (fun t => proj t q) (projJet p q) p :=
  (hasFDerivAt_coord 1 h).prodMk (hasFDerivAt_coord 2 h)


theorem hasFDerivAt_Φ [Fintype A] {q : A → Vec d} {p : P d} (h : ∀ i, dot (p 0) (q i) ≠ 0) :
    HasFDerivAt (Φ q) (ContinuousLinearMap.pi fun i => projJet p (q i)) p :=
  hasFDerivAt_pi.2 fun i => hasFDerivAt_proj (h i)

theorem fderiv_Φ_apply [Fintype A] {q : A → Vec d} {p : P d} (h : ∀ i, dot (p 0) (q i) = 1)
    (Δ : P d) (i : A) : fderiv ℝ (Φ q) p Δ i =
      (dot (Δ 1) (q i) - dot (p 1) (q i) * dot (Δ 0) (q i),
       dot (Δ 2) (q i) - dot (p 2) (q i) * dot (Δ 0) (q i)) := by
  rw [(hasFDerivAt_Φ (fun k => (h k).trans_ne one_ne_zero)).fderiv]
  simp [projJet, coordJet, h i]



def InPencil (q : A → Vec d) (U V : Vec d) : Prop :=
  ∀ i, ∃ a b : ℝ, q i = a • U + b • V

def lineDir (p : P d) (U V : Vec d) : Plane :=
  (dot (p 0) U * dot (p 1) V - dot (p 0) V * dot (p 1) U,
   dot (p 0) U * dot (p 2) V - dot (p 0) V * dot (p 2) U)

private theorem dot_comb (l U V : Vec d) (a b : ℝ) :
    dot l (a • U + b • V) = a * dot l U + b * dot l V := by
  change l ⬝ᵥ (a • U + b • V) = a * (l ⬝ᵥ U) + b * (l ⬝ᵥ V)
  simp

private theorem ratio_comb {a b c e D E : ℝ} (X Y : ℝ)
    (h : a * D + b * E ≠ 0) (h' : c * D + e * E ≠ 0) :
    (a * X + b * Y) / (a * D + b * E) =
      (c * b - a * e) / ((a * D + b * E) * (c * D + e * E)) * (D * Y - E * X) +
      (c * X + e * Y) / (c * D + e * E) := by
  field_simp [h, h']
  field_simp [h, h']
  ring

theorem proj_displacement {p : P d} {U V w w' : Vec d} {a b c e : ℝ}
    (hw : w = a • U + b • V) (hw' : w' = c • U + e • V)
    (h : dot (p 0) w ≠ 0) (h' : dot (p 0) w' ≠ 0) :
    proj p w = ((c * b - a * e) / (dot (p 0) w * dot (p 0) w')) • lineDir p U V + proj p w' := by
  subst w; subst w'
  simp only [dot_comb] at h h'
  apply Prod.ext
  · simpa [proj, lineDir, dot_comb] using ratio_comb (dot (p 1) U) (dot (p 1) V) h h'
  · simpa [proj, lineDir, dot_comb] using ratio_comb (dot (p 2) U) (dot (p 2) V) h h'

theorem exists_lineParam {p : P d} {q : A → Vec d} {U V : Vec d}
    (hs : InPencil q U V) (hn : ∀ i, dot (p 0) (q i) ≠ 0) (u k : A) :
    ∃ t : ℝ, Φ q p k = t • lineDir p U V + Φ q p u := by
  obtain ⟨a, b, hk⟩ := hs k
  obtain ⟨c, e, hu⟩ := hs u
  exact ⟨_, proj_displacement hk hu (hn k) (hn u)⟩

theorem collinear_proj_of_pencil {p : P d} {q : A → Vec d} {U V : Vec d}
    (hs : InPencil q U V) (hn : ∀ i, dot (p 0) (q i) ≠ 0) :
    Collinear ℝ (range (Φ q p)) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨u⟩⟩
  · rw [range_eq_empty]; exact collinear_empty ℝ _
  · apply (collinear_iff_of_mem (k := ℝ) (mem_range_self (f := Φ q p) u)).2
    refine ⟨lineDir p U V, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact exists_lineParam hs hn u i

theorem collinear_proj_of_collinear {p : P d} {q : A → Vec d}
    (hc : Collinear ℝ (range q)) (hn : ∀ i, dot (p 0) (q i) ≠ 0) :
    Collinear ℝ (range (Φ q p)) := by
  obtain ⟨o, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hc
  apply collinear_proj_of_pencil (U := v) (V := o) _ hn
  intro i
  obtain ⟨r, hr⟩ := hv (q i) (mem_range_self i)
  exact ⟨r, 1, by simpa only [one_smul, vadd_eq_add] using hr⟩

theorem collinear_five {p : P d} {q : A → Vec d} (s : Fin 5 → A)
    (hc : Collinear ℝ (range (fun k => q (s k)))) (hn : ∀ k, dot (p 0) (q (s k)) ≠ 0) :
    Collinear ℝ (range (fun k => Φ q p (s k))) :=
  collinear_proj_of_collinear (q := fun k => q (s k)) hc hn

def det3 (u v w : Plane) : ℝ :=
  (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)


theorem det3_zero_of_collinear {z : A → Plane} (hc : Collinear ℝ (range z)) (u v k : A) :
    det3 (z u) (z v) (z k) = 0 := by
  obtain ⟨D, hD⟩ := (collinear_iff_of_mem (mem_range_self u)).1 hc
  obtain ⟨r, hr⟩ := hD (z v) (mem_range_self v)
  obtain ⟨s, hs⟩ := hD (z k) (mem_range_self k)
  rw [hr, hs]
  change (r * D.1 + (z u).1 - (z u).1) * (s * D.2 + (z u).2 - (z u).2) -
      (r * D.2 + (z u).2 - (z u).2) * (s * D.1 + (z u).1 - (z u).1) = 0
  ring


theorem dual_concurrent_of_collinear {z : A → Plane} (hc : Collinear ℝ (range z)) {u v : A}
    (hm : (z u).1 ≠ (z v).1) : ∃ x y : ℝ, ∀ k, (z k).2 + x * (z k).1 = y := by
  let x := ((z u).2 - (z v).2) / ((z v).1 - (z u).1)
  refine ⟨x, (z u).2 + x * (z u).1, fun k => ?_⟩
  have hdet := det3_zero_of_collinear hc u v k
  dsimp only [x]
  field_simp [sub_ne_zero.mpr hm.symm]
  unfold det3 at hdet
  linear_combination hdet


theorem dual_concurrent_proj {p : P d} {q : A → Vec d} {U V : Vec d} {u v : A}
    (hs : InPencil q U V) (hn : ∀ i, dot (p 0) (q i) ≠ 0) (hm : (Φ q p u).1 ≠ (Φ q p v).1) :
    ∃ x y : ℝ, ∀ k, (Φ q p k).2 + x * (Φ q p k).1 = y :=
  dual_concurrent_of_collinear (collinear_proj_of_pencil hs hn) hm


theorem eventually_dual_concurrent [Finite A] {p : P d} {q : A → Vec d} {U V : Vec d} {u v : A}
    (hs : InPencil q U V) (hn : ∀ i, dot (p 0) (q i) ≠ 0) (hm : (Φ q p u).1 ≠ (Φ q p v).1) :
    ∀ᶠ t in 𝓝 p, ∃ x y : ℝ, ∀ k, (Φ q t k).2 + x * (Φ q t k).1 = y := by
  have hd : ∀ᶠ t in 𝓝 p, ∀ i, dot (t 0) (q i) ≠ 0 := (isOpen_seedChart q).mem_nhds hn
  have hC (i : A) : ContinuousAt (fun t => (Φ q t i).1) p :=
    (contDiffAt_proj (n := 1) (hn i)).fst.continuousAt
  filter_upwards [hd, ((hC u).ne_iff_eventually_ne (hC v)).1 hm] with t hdt hmt
  exact dual_concurrent_proj hs hdt hmt






end

end Erdos101.ProjectJet
