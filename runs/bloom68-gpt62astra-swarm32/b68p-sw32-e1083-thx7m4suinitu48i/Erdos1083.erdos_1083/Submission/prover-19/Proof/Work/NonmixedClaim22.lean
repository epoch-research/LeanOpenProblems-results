import Submission.Proof.Work.LineLabels22
import Submission.Proof.Work.ChamberPalette22
import Submission.Proof.Work.PlaneCoords22
import Submission.Proof.Work.ZoneFiber22

/-! .                                                       

                                                                             
                                                                        
                                                                        
                                                                      
-/

noncomputable section
namespace Erdos1083.NonmixedClaim22
open PolarClaims5 BareWitness ZoneChart Matrix Module MvPolynomial Submodule
open QuadraticMap (associated)
open scoped RealInnerProductSpace Matrix

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {A B : ℕ} {Q : QuadraticForm ℝ V}

/-- .                                                                           
                                                            -/
structure Frame (Q : QuadraticForm ℝ V) (A B : ℕ) where
  coords : V ≃ₗ[ℝ] ZLabel A (B-A)
  form : ∀ q b, associated Q q b = ZoneFiber22.signedForm A (B-A) (coords q) (coords b)

namespace Frame
variable (D : Frame Q A B)

/-- .                                                                       -/
theorem blue_red (q b : V) : associated Q q b = ZoneFiber22.signedForm A (B-A) (D.coords b) (D.coords q) :=
  (D.form q b).trans ((ZoneFiber22.signedForm_isSymm A (B-A)).eq ..)

theorem null_dot {b : V} (hb : Q b=0) : (D.coords b).1 ⬝ᵥ (D.coords b).1 =
    (D.coords b).2.1 ⬝ᵥ (D.coords b).2.1 + (D.coords b).2.2 ⬝ᵥ (D.coords b).2.2 :=
  sub_eq_zero.mp ((D.form b b).symm.trans ((QuadraticMap.associated_eq_self_apply ℝ Q b).trans hb))

theorem first_nonzero {b : V} (hb : Q b=0) (hne : b≠0) : (D.coords b).1 ≠ 0 := by
  intro hz
  have hh := D.null_dot hb
  rw [hz,zero_dotProduct] at hh
  have hy : (D.coords b).2.1 ⬝ᵥ (D.coords b).2.1 = 0 := by
    have nn {m : ℕ} (v : Vec (Fin m)) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
    linarith [nn (D.coords b).2.1, nn (D.coords b).2.2]
  have hr : (D.coords b).2.2 ⬝ᵥ (D.coords b).2.2 = 0 := by linarith
  exact hne (D.coords.map_eq_zero_iff.mp (Prod.ext hz (Prod.ext (dotProduct_self_eq_zero.mp hy)
    (dotProduct_self_eq_zero.mp hr))))

/-- .                                                                        
                                                -/
theorem line_iff_walls (hA : 2 ≤ A) (hAB : A ≤ B) {q b : V}
    {U : Space (Dual V)} {S : Space V}
    (hU : ℝ ∙ associated Q q = U) (hS : ℝ ∙ b = S)
    (hcert : (D.coords q).1 ⬝ᵥ (D.coords q).1 ≤ (D.coords q).2.1 ⬝ᵥ (D.coords q).2.1)
    (hn : Q b = 0) (hb : b ≠ 0) :
    Annihilates U S ↔ ∃ K : ChartKey A, ∃ x : Vec (Fin (A+B-1)),
      eval x (blueWall hA hAB K (D.coords b)) = 0 ∧ eval x (redWall hA hAB K (D.coords q)) = 0 := by
  rw [LineLabels22.line_test Q hU hS, D.blue_red, ZoneFiber22.signedForm_apply, sub_eq_zero]
  exact flag_iff_walls hA hAB hcert (D.null_dot hn) (D.first_nonzero hn hb)

/-- .                                                                       
                                                                         -/
theorem annihilates_of_same_witness (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (x : Vec (Fin (A+B-1))) {q b : V} {U : Space (Dual V)} {S : Space V}
    (hU : ℝ ∙ associated Q q = U) (hS : ℝ ∙ b = S)
    (hb : eval x (blueWall hA hAB K (D.coords b)) = 0)
    (hq : eval x (redWall hA hAB K (D.coords q)) = 0) : Annihilates U S := by
  rw [LineLabels22.line_test Q hU hS, D.blue_red, ZoneFiber22.signedForm_apply, sub_eq_zero]
  exact ZoneFiber22.blueFiber_redFiber_dot hA hAB K x ((blueWall_zero_iff ..).mp hb) ((redWall_zero_iff ..).mp hq)

/-- .                                                                         
                                          -/
theorem canonical_blue (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1)))
    [FiniteDimensional ℝ V] : RealCanon (associated Q) (A-1) ((blueFiber hA hAB K x).comap D.coords.toLinearMap) := by
  obtain ⟨hn,hr⟩ := ZoneFiber22.blueFiber_comap hA hAB K x D.coords (associated Q) D.form
  exact Or.inl ⟨hn,hr.trans (by omega)⟩

/-- .                                                            -/
theorem red_rank (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A+B-1))) :
    finrank ℝ ((redFiber hA hAB K x).comap D.coords.toLinearMap) ≤ B+1 :=
  (D.coords.ofSubmodule' _).finrank_eq.trans_le (chart_fiber_ranks hA hAB K x).2
end Frame

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (I : V ≃ₗ[ℝ] E × F) (hQ : ∀ z, Q z = ‖(I z).1‖^2 - ‖(I z).2‖^2)
  (hE : finrank ℝ E = A) (hF : finrank ℝ F = B+1) (hAB : A ≤ B)

/-- .                                                                    
                                                          -/
def ofPlane (L : Space F) (hL : finrank ℝ L = A) : Frame Q A B where
  coords := I.trans (PlaneCoords22.coords L hE hF hL hAB)
  form q b := by
    rw [QuadraticMap.associated_isSymm ℝ Q q b, LineLabels22.signed_polar Q I hQ b q,
      ZoneFiber22.signedForm_apply]
    simp only [LinearEquiv.trans_apply, PlaneCoords22.pos_dot, PlaneCoords22.neg_dot]

variable [Fintype ι] (g : Dual V) (walls : ι → Dual V)
  {p : V} (hg : g p = 1) (hwp : ∀ j, 0 < walls j p) (hneg : Q p < 0)
  (hno : ¬ ∃ z, g z = 1 ∧ (∀ j, 0 < walls j z) ∧ Q z=0)

include hQ hE hF hAB hg hwp hneg hno

/-- .                                                                   
                                                                       -/
theorem frame_menu :
    ∃ D : Finset (Option ι) → Frame Q A B, ∀ q, 0 ≤ g q → (∀ j, 0 ≤ walls j q) →
      ∃ n, ((D n).coords q).1 ⬝ᵥ ((D n).coords q).1 ≤
        ((D n).coords q).2.1 ⬝ᵥ ((D n).coords q).2.1 := by
  have hd : finrank ℝ E ≤ finrank ℝ F := by omega
  obtain ⟨Ls,hr,cover⟩ := ChamberPalette22.exists_plane_list I Q hQ hd g walls hg hwp hneg hno
  refine ⟨fun n => ofPlane I hQ hE hF hAB (Ls n) ((hr n).trans hE),?_⟩
  intro q hq hw
  obtain ⟨n,h⟩ := cover q hq hw
  exact ⟨n,(PlaneCoords22.certificate_iff ..).mpr h⟩

section Routing

/-- .                                                                     
                                                                              
                                                                          -/
structure Routing {τ : Type*} (N : Type*) (Q : QuadraticForm ℝ V) {A B : ℕ}
    (hA : 2 ≤ A) (hAB : A ≤ B) (T : Finset τ) (q b : τ → V) where
  D : N → Frame Q A B
  group : T → N × ChartKey A
  w : τ → Vec (Fin (A+B-1))
  cert : ∀ t : T, let v := (D (group t).1).coords (q t); v.1 ⬝ᵥ v.1 ≤ v.2.1 ⬝ᵥ v.2.1
  blue : ∀ t : T, eval (w t) (blueWall hA hAB (group t).2 ((D (group t).1).coords (b t))) = 0
  red : ∀ t : T, eval (w t) (redWall hA hAB (group t).2 ((D (group t).1).coords (q t))) = 0

section FromMenu
omit hQ hE hF hg hwp hneg hno
/-- .                                                                           -/
theorem route_of_menu {N τ : Type*} (hA : 2 ≤ A) (T : Finset τ) (U : τ → Space (Dual V)) (S : τ → Space V)
    (q b : τ → V) (hu : ∀ t ∈ T, ℝ ∙ associated Q (q t) = U t) (hs : ∀ t ∈ T, ℝ ∙ b t = S t)
    (hn : ∀ t ∈ T, Q (b t) = 0) (hb : ∀ t ∈ T, b t ≠ 0) (hflag : ∀ t ∈ T, Annihilates (U t) (S t))
    (D : N → Frame Q A B) (hD : ∀ t ∈ T, ∃ n, let v := (D n).coords (q t); v.1 ⬝ᵥ v.1 ≤ v.2.1 ⬝ᵥ v.2.1) :
    Nonempty (Routing N Q hA hAB T q b) := by
  classical
  choose J hJ using fun (t : T) => hD t t.property
  have H (t : T) := ((D (J t)).line_iff_walls hA hAB (hu t t.property) (hs t t.property) (hJ t)
    (hn t t.property) (hb t t.property)).mp (hflag t t.property)
  choose K x hx hy using H
  let w (t : τ) := if ht : t ∈ T then x ⟨t,ht⟩ else 0
  have wt (t : T) : w t = x t := dif_pos t.property
  refine ⟨⟨D,fun t => (J t,K t),w,hJ,?_,?_⟩⟩
  · intro t; rw [wt]; exact hx t
  · intro t; rw [wt]; exact hy t
end FromMenu

/-- .                                                                        
                                                                            
                                                                         -/
theorem route {τ : Type*} (hA : 2 ≤ A) (T : Finset τ) (U : τ → Space (Dual V)) (S : τ → Space V)
    (q b : τ → V) (hu : ∀ t ∈ T, ℝ ∙ associated Q (q t) = U t) (hs : ∀ t ∈ T, ℝ ∙ b t = S t)
    (hn : ∀ t ∈ T, Q (b t) = 0) (hb : ∀ t ∈ T, b t ≠ 0)
    (hch : ∀ t ∈ T, 0 ≤ g (q t) ∧ ∀ j, 0 ≤ walls j (q t)) (hflag : ∀ t ∈ T, Annihilates (U t) (S t)) :
    Nonempty (Routing (Finset (Option ι)) Q hA hAB T q b) := by
  obtain ⟨D,hD⟩ := frame_menu I hQ hE hF hAB g walls hg hwp hneg hno
  exact route_of_menu hAB hA T U S q b hu hs hn hb hflag D fun t h => hD (q t) (hch t h).1 (hch t h).2

omit hQ hE hF hg hwp hneg hno

namespace Routing
variable {N : Type*} {hA : 2 ≤ A} {hAB} {τ : Type*} {T : Finset τ} {q b : τ → V} (P : Routing N Q hA hAB T q b)

open Classical in
/-- .                                                   -/
def piece (n : N × ChartKey A) : Finset τ := T.filter fun t => ∃ ht : t ∈ T, P.group ⟨t,ht⟩ = n

@[simp] theorem mem_piece {n : N × ChartKey A} {t : τ} :
    t ∈ P.piece n ↔ ∃ ht : t ∈ T, P.group ⟨t,ht⟩ = n := by
  classical exact Finset.mem_filter.trans ⟨And.right, fun ⟨h,he⟩ => ⟨h,h,he⟩⟩

open Classical in
/-- .                                                                       -/
def keys : Finset (N × ChartKey A) := T.attach.image P.group

theorem card_keys [Fintype N] : P.keys.card ≤ Fintype.card N * Fintype.card (ChartKey A) := by
  simpa only [Fintype.card_prod] using P.keys.card_le_univ

open scoped Classical in
theorem cover : P.keys.biUnion P.piece = T := by
  ext t
  constructor
  · intro hh
    obtain ⟨n,_,ht⟩ := Finset.mem_biUnion.mp hh
    exact (P.mem_piece.mp ht).choose
  · intro ht
    let a : T := ⟨t,ht⟩
    exact Finset.mem_biUnion.mpr ⟨P.group a, Finset.mem_image_of_mem P.group (Finset.mem_attach _ _),
      P.mem_piece.mpr ⟨ht,rfl⟩⟩

theorem disjoint {j k : N × ChartKey A} (h : j ≠ k) : Disjoint (P.piece j) (P.piece k) := by
  apply Finset.disjoint_left.mpr
  intro t hj hk
  obtain ⟨h₁,e₁⟩ := P.mem_piece.mp hj
  obtain ⟨h₂,e₂⟩ := P.mem_piece.mp hk
  exact h (e₁.symm.trans e₂)

theorem valid {n : N × ChartKey A} {t : τ} (ht : t ∈ P.piece n) :
    let D := P.D n.1
    eval (P.w t) (blueWall hA hAB n.2 (D.coords (b t))) = 0 ∧
      eval (P.w t) (redWall hA hAB n.2 (D.coords (q t))) = 0 := by
  obtain ⟨h,rfl⟩ := P.mem_piece.mp ht
  exact ⟨P.blue ⟨t,h⟩,P.red ⟨t,h⟩⟩
end Routing
end Routing
end Erdos1083.NonmixedClaim22
