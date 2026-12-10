import Submission.Proof.CarrierLiftDescent
import Submission.Proof.CarrierLiftSection

/-! # Factoring the section and selecting the ordered marks

The absence of linear divisors is tested over the closed constants. A good
ordinate direction (full vertical degree) works simultaneously for all factors.
Three collinear marks on one conic, even a doubled conic, are excluded directly. -/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

def Distinct (i j t : Fin 3) : Prop := i ≠ j ∧ i ≠ t ∧ j ≠ t

structure Trio (k : Type*) [Field k] [Algebra k L] (x : Fin 3 → L) : Prop where
  independent : ∀ i j, i ≠ j → Transcendental k⟮x i⟯ (x j)
  pair : ∀ i j, i ≠ j → Algebra.IsAlgebraic (adjoin k {x i,x j}) L

def AllStable (k : Type*) [Field k] [Algebra k L] (x : Fin 3 → L) : Prop :=
  ∀ i j t, Distinct i j t → Stable k (x i) (x j) (x t)

theorem Trio.injective {x : Fin 3 → L} (h : Trio k x) : Function.Injective x := by
  intro i j e; by_contra hn; exact h.independent i j hn (e ▸ isAlgebraic_algebraMap (AdjoinSimple.gen k (x i)))

/-- Three distinct roots cannot be accounted for by a nonzero conic cut. -/
theorem not_three {p : L[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ 2) {x y z : L} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : p.eval x = 0) (hy : p.eval y = 0) (hz : p.eval z = 0) : False := by
  classical
  have h : ({x,y,z} : Finset L).val ⊆ p.roots := fun u hu ↦ (mem_roots hp).mpr (by
    have H : u=x ∨ u=y ∨ u=z := by simpa using hu
    rcases H with rfl|rfl|rfl <;> assumption)
  have := (card_le_degree_of_subset_roots h).trans hd; simp [xy,xz,yz] at this

variable (k) in
private abbrev vert (F : Bivar k) := vertical F (X : k[X])

private theorem vert_le (F : Bivar k) : (vert k F).natDegree ≤ F.totalDegree :=
  affine_read_degree F _ _ (by simp) (by simp)

private theorem model_of {F : Bivar k} (h : Irreducible F) (hd : 2 ≤ (vert k F).natDegree) : Model F := by
  refine ⟨?_,hd⟩; rw [vertical_universal,MulEquiv.irreducible_iff,Algebra.algebraMap_self,MvPolynomial.map_id]; exact h

private theorem unit_degree {F : Bivar k} (hf : F ≠ 0) (hd : F.totalDegree = 0) : IsUnit F := by
  have h := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  exact h ▸ (isUnit_iff_ne_zero.mpr (fun (e : F.coeff 0 = 0) ↦ hf (h.trans (e ▸ MvPolynomial.C_0)))).map MvPolynomial.C

/-- Either a quartic model or a product of two conic models; no square-free
assumption, and no factorization or sheet labelling is supplied. -/
theorem section_cases {F : Bivar k} (degree : F.totalDegree = 4) (full : (vert k F).natDegree = 4)
    (noLine : ∀ G : Bivar k, G.totalDegree = 1 → ¬ G ∣ F) : Model F ∨
      ∃ G H : Bivar k, F = G*H ∧ Model G ∧ Model H ∧ G.totalDegree = 2 ∧ H.totalDegree = 2 := by
  have fn : F ≠ 0 := fun e ↦ by simp [e] at degree
  have fu : ¬IsUnit F := fun h ↦ by have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h).2; omega
  rcases irreducible_or_factor fu with r|⟨G,H,ng,nh,e⟩
  · exact Or.inl (model_of r (by omega))
  have zg : G ≠ 0 := fun h ↦ fn (by simp [e,h]); have zh : H ≠ 0 := fun h ↦ fn (by simp [e,h])
  have dg : G ∣ F := ⟨_,e⟩; have dh : H ∣ F := ⟨_,e.trans (mul_comm ..)⟩
  have lower {P : Bivar k} (div : P ∣ F) (nu : ¬IsUnit P) : 2 ≤ P.totalDegree := by
    have h0 : P.totalDegree ≠ 0 := fun a ↦ nu (unit_degree (ne_zero_of_dvd_ne_zero fn div) a)
    have h1 : P.totalDegree ≠ 1 := fun a ↦ noLine P a div; omega
  rw [e,MvPolynomial.totalDegree_mul_of_isDomain zg zh] at degree
  have g₂ : G.totalDegree = 2 := by have := lower dg ng; have := lower dh nh; omega
  have h₂ : H.totalDegree = 2 := by omega
  have irr {P : Bivar k} (div : P ∣ F) (nu : ¬IsUnit P) (d : P.totalDegree = 2) : Irreducible P := by
    refine ⟨nu,fun {a b} he ↦ ?_⟩; by_contra! bad
    have da : a ∣ F := dvd_trans ⟨b,he⟩ div; have db : b ∣ F := dvd_trans ⟨a,he.trans (mul_comm ..)⟩ div
    rw [he,MvPolynomial.totalDegree_mul_of_isDomain (ne_zero_of_dvd_ne_zero fn da) (ne_zero_of_dvd_ne_zero fn db)] at d
    have := lower da bad.1; have := lower db bad.2; omega
  have ve : vert k F = vert k G * vert k H := by rw [e]; exact map_mul _ _ _
  have vn : vert k F ≠ 0 := fun h ↦ by simp [h] at full
  rw [ve,natDegree_mul (left_ne_zero_of_mul (ve ▸ vn)) (right_ne_zero_of_mul (ve ▸ vn))] at full
  have lg := vert_le G; have lh := vert_le H
  exact Or.inr ⟨G,H,e,model_of (irr dg ng g₂) (by omega),model_of (irr dh nh h₂) (by omega),g₂,h₂⟩

private theorem transfer_div {G H : Bivar k} {u v : L} (ht : Transcendental k u)
    (d : vertical H (RatFunc.X : RatFunc k) ∣ vertical G (RatFunc.X : RatFunc k)) (h : val₂ H u v = 0) : val₂ G u v = 0 := by
  let j := k⟮u⟯.val.comp (RatFunc.algEquivOfTranscendental u ht).toAlgHom
  have dv := map_dvd (Polynomial.mapRingHom j.toRingHom) d
  change (vertical H _).map j.toRingHom ∣ (vertical G _).map j.toRingHom at dv
  rw [vertical_map,vertical_map,show j RatFunc.X = u from RatFunc.algEquivOfTranscendental_X ..] at dv
  obtain ⟨P,eq⟩ := dv; rw [← vertical_eval,eq,eval_mul,vertical_eval,h,zero_mul]

private theorem majority (P Q : Fin 3 → Prop) (h : ∀ i, P i ∨ Q i) :
    (∃ i j t, Distinct i j t ∧ P i ∧ P j) ∨ ∃ i j t, Distinct i j t ∧ Q i ∧ Q j := by
  rcases h 0 with a|a <;> rcases h 1 with b|b <;> rcases h 2 with c|c <;> first
    | exact Or.inl ⟨0,1,2,by simp [Distinct],a,b⟩ | exact Or.inl ⟨0,2,1,by simp [Distinct],a,c⟩
    | exact Or.inl ⟨1,2,0,by simp [Distinct],b,c⟩ | exact Or.inr ⟨0,1,2,by simp [Distinct],a,b⟩
    | exact Or.inr ⟨0,2,1,by simp [Distinct],a,c⟩ | exact Or.inr ⟨1,2,0,by simp [Distinct],b,c⟩

/-- A plane-section theorem, before any choice of component or relabelling. -/
theorem section_unstable [IsAlgClosed k] [CharZero k] [IsAlgClosed L] {F : Bivar k} (degree : F.totalDegree = 4)
    (full : (vertical F (X : k[X])).natDegree = 4) (noLine : ∀ G : Bivar k, G.totalDegree = 1 → ¬ G ∣ F)
    {x : Fin 3 → L} (T : Trio k x) {m n : L} (onF : ∀ i, val₂ F (x i) (m*x i+n) = 0) : ¬ AllStable k x := by
  intro stable
  let atP (G : Bivar k) (i : Fin 3) := val₂ G (x i) (m*x i+n) = 0
  have finish {G H : Bivar k} (mg : Model G) (mh : Model H) (br : Branches G H) {i j t} (d : Distinct i j t)
      (hi : atP G i) (hj : atP G j) (ht : atP H t) : False := by
    have := T.pair i j d.1
    exact not_stable G H mg mh br ⟨T.independent i j d.1,T.independent t i d.2.1.symm,T.independent j t d.2.2⟩ hi hj ht (stable i j t d)
  rcases section_cases degree full noLine with M|⟨G,H,e,mg,mh,dg,dh⟩
  · exact finish M M (.quartic rfl degree) (i := 0) (j := 1) (t := 2) (by simp [Distinct]) (onF _) (onF _) (onF _)
  have loc (i) : atP G i ∨ atP H i := by have h := onF i; rw [e,val₂,map_mul] at h; exact mul_eq_zero.mp h
  have branch {G H : Bivar k} (mg : Model G) (mh : Model H) (dg : G.totalDegree=2) (dh : H.totalDegree=2)
      (loc : ∀ i, atP G i ∨ atP H i) (maj : ∃ i j t, Distinct i j t ∧ atP G i ∧ atP G j) : False := by
    obtain ⟨i,j,t,d,hi,hj⟩ := maj
    have off : ¬ atP G t := fun ht ↦ not_three (mg.finite_cut m n) ((cut_bound G m n).trans dg.le)
      (T.injective.ne d.1) (T.injective.ne d.2.1) (T.injective.ne d.2.2) (by rwa [eval_cut]) (by rwa [eval_cut]) (by rwa [eval_cut])
    have ht := (loc t).resolve_left off
    exact finish mg mh (.conics dg dh (mh.rational.coprime_iff_not_dvd.mpr (fun dv ↦ off (transfer_div ((T.independent i t d.2.1).of_tower_top k) dv ht))).symm) d hi hj ht
  rcases majority _ _ loc with h|h
  · exact branch mg mh dg dh loc h
  · exact branch mh mg dh dg (fun i ↦ (loc i).symm) h
end
end Audit104.CarrierLift
