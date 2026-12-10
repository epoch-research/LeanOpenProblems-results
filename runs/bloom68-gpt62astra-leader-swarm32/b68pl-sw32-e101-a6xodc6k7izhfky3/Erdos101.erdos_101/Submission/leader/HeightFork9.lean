import Submission.FFProjection9

/-! HeightFork9. -/

namespace Erdos101.HeightFork9
noncomputable section
open TauCeti TauCeti.AlgebraicGeometry Erdos101.HeightContact9 Erdos101.CurvePlace9
open Finset Matrix Real
open scoped Matrix WithZero IntermediateField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Frame
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
private lemma leftNe {U V : Matrix I I F} (hu : V * U = 1) : (fun ij : I × I => U ij.1 ij.2) ≠ 0 := by
  intro h; have he : U=0 := by ext i j; exact congrFun h (i,j)
  simp [he] at hu
private lemma rightNe {U V : Matrix I I F} (hu : V * U = 1) : (fun ij : I × I => V ij.1 ij.2) ≠ 0 := by
  intro h; have he : V=0 := by ext i j; exact congrFun h (i,j)
  simp [he] at hu
omit [Nonempty I] in
lemma frame_ne {U V : Matrix I I F} (hu : V*U=1) {x : I → F} (hx : x ≠ 0) : U *ᵥ x ≠ 0 := by
  intro h; apply hx
  have e := congrArg (fun y => V *ᵥ y) h
  simpa only [mulVec_mulVec,hu,one_mulVec,mulVec_zero] using e

omit [Nonempty I] in
lemma wedge_frame_ne {U V : Matrix I I F} (hu : V*U=1) {x y : I → F} (hw : wedge x y ≠ 0) :
    wedge (U *ᵥ x) (U *ᵥ y) ≠ 0 := by
  intro h; apply hw
  funext ij; obtain ⟨i,j⟩ := ij
  have he := wedge_mulVec_entry V (U *ᵥ x) (U *ᵥ y) i j
  simpa only [mulVec_mulVec,hu,one_mulVec,h,Pi.zero_apply,mul_zero,sum_const_zero] using he

lemma unit_spread (p : Place k F) (U V : Matrix I I F) (hu : V*U=1)
    (hsp : vop p U * vop p V = 1) (x : I → F) (hx : x ≠ 0) :
    log (box (abv p) (U *ᵥ x)) = log (box (abv p) x) + log (matBox (abv p) U) := by
  have hu' : 0 < matBox (abv p) U := box_pos (abv p) (leftNe hu)
  have hv' : 0 < matBox (abv p) V := box_pos (abv p) (rightNe hu)
  have eu : vop p U ≠ 0 := vht_ne_zero p (leftNe hu)
  have ev : vop p V ≠ 0 := vht_ne_zero p (rightNe hu)
  have ez : (vop p U).log + (vop p V).log = 0 := by rw [←WithZero.log_mul eu ev,hsp,WithZero.log_one]
  have er : log (matBox (abv p) U) + log (matBox (abv p) V) = 0 := by
    rw [←real_log_vop,←real_log_vop]; exact_mod_cast ez
  have hux := box_pos (abv p) (frame_ne hu hx)
  have h1 := log_le_log hux (box_mulVec (abv p) (nonarch p) U x)
  have h2 := box_mulVec (abv p) (nonarch p) V (U *ᵥ x)
  rw [mulVec_mulVec,hu,one_mulVec] at h2
  have h3 := log_le_log (box_pos (abv p) hx) h2
  rw [log_mul hu'.ne' (box_pos (abv p) hx).ne'] at h1
  rw [log_mul hv'.ne' hux.ne'] at h3
  linarith

lemma frame_divisors (hF : IsFunctionField k F) {A : Type*} (ref : A) (x : A → I → F) (hx : ∀ a, x a ≠ 0)
    (U V : Place k F → Matrix I I F) (hu : ∀ p, V p * U p = 1)
    (hfin : {p | vop p (U p) * vop p (V p) ≠ 1}.Finite) :
    ∃ M : A → Divisor k F, ∀ p a b, (M a).coeff p - (M b).coeff p =
      ordBox p (U p *ᵥ x a) - ordBox p (U p *ᵥ x b) := by
  classical
  apply unary_divisors hF ref x (fun p a => U p *ᵥ x a) hfin.toFinset
  intro p hp; refine ⟨log (matBox (abv p) (U p)), ?_⟩
  have h1 : vop p (U p) * vop p (V p) = 1 := not_ne_iff.mp (fun h => hp (hfin.mem_toFinset.mpr h))
  exact fun a => unit_spread p _ _ (hu p) h1 (x a) (hx a)
end Frame

lemma bounded_uses {E A : Type*} [Fintype A] [DecidableEq A] (s : Finset E) (at' : E → A) (C : ℕ)
    (h : ∀ a, (s.filter fun e => at' e = a).card ≤ C) (f : A → ℕ) :
    ∑ e ∈ s, f (at' e) ≤ C * ∑ a, f a := by
  rw [←sum_fiberwise_of_maps_to' (t:=univ) (fun i (_ : i∈s) => mem_univ (at' i)) f, mul_sum]
  apply sum_le_sum; intro i _
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; exact Nat.mul_le_mul_right (f i) (h i)

lemma degree_nat_sum (D : Divisor k F) (hd : 0 ≤ D) {P : Finset (Place k F)} (hs : D.support ⊆ P) :
    (Divisor.degree D).toNat = ∑ p ∈ P, p.degree * (D.coeff p).toNat := by
  have he := sum_degree D P hs
  have e : ∑ p ∈ P, (p.degree : ℤ) * D.coeff p = Divisor.degree D := by exact_mod_cast he
  apply Int.ofNat_inj.mp
  have hc (p : Place k F) : 0 ≤ D.coeff p := Finsupp.le_def.mp hd p
  simp only [Int.toNat_of_nonneg (Divisor.degree_nonneg hd),Nat.cast_sum,Nat.cast_mul,Int.toNat_of_nonneg (hc _)]
  exact e.symm

section Data
variable {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A] {d : ℕ} [Nonempty (Fin d)]

def err (hF : IsFunctionField k F) (M : A → Divisor k F) (s t : A) (g : Fˣ) : ℕ :=
  (Divisor.degree |M s - M t - Divisor.principal hF g|).toNat

theorem charge (hF : IsFunctionField k F) (x : A → Fin d → F) (ref : A) (hx : ∀ a, x a ≠ 0)
    (s t b : E → A) (g c : E → Fˣ) (hrel : ∀ e, x (b e) = (c e : F) • (x (s e) - (g e : F) • x (t e)))
    (hsb : ∀ e, s e ≠ b e) (htb : ∀ e, t e ≠ b e) (hwt : ∀ e, wedge (x (s e)) (x (t e)) ≠ 0)
    (U V : Place k F → Matrix (Fin d) (Fin d) F) (hu : ∀ p, V p * U p = 1)
    (hfin : {p | vop p (U p) * vop p (V p) ≠ 1}.Finite) (C : ℕ)
    (hs' : ∀ a : A×A, (univ.filter fun e => (s e,b e) = a).card ≤ C)
    (ht' : ∀ a : A×A, (univ.filter fun e => (t e,b e) = a).card ≤ C) :
    ∃ (M : A → Divisor k F) (P : Finset (Place k F)),
      ∑ e, err hF M (s e) (t e) (g e) ≤ 2 * C * (∑ q, ∑ a, ∑ p ∈ P, p.degree * frameCost x U q p a) := by
  classical
  obtain ⟨M,hM⟩ := frame_divisors hF ref x hx U V hu hfin
  let D (e : E) := |M (s e) - M (t e) - Divisor.principal hF (g e)|
  let P := univ.biUnion fun e => (D e).support
  let H (qa : A×A) : ℕ := ∑ p ∈ P, p.degree * frameCost x U qa.1 p qa.2
  have hpart (e : E) (p : Place k F) : (D e).coeff p ≤
      ↑(frameCost x U (s e) p (b e)) + (frameCost x U (t e) p (b e) : ℤ) := by
    have hb := congrArg (fun v => U p *ᵥ v) (hrel e)
    simp only [mulVec_smul,mulVec_sub] at hb
    have hh := err_coeff_le_depth hF _ _ p _ _ _ (c e) (g e) (hM p (s e) (t e)) (wedge_frame_ne (hu p) (hwt e)) hb
    simp only [frameCost,if_neg (hsb e).symm,if_neg (htb e).symm]
    change (D e).coeff p ≤ _ at hh; omega
  have hedge (e : E) : err hF M (s e) (t e) (g e) ≤ H (s e,b e) + H (t e,b e) := by
    change (Divisor.degree (D e)).toNat ≤ (∑ p ∈ P, p.degree * frameCost x U (s e) p (b e)) + ∑ p ∈ P, p.degree * frameCost x U (t e) p (b e)
    rw [degree_nat_sum (D e) (abs_nonneg _) (subset_biUnion_of_mem (fun i : E => (D i).support) (mem_univ e)),←sum_add_distrib]
    apply sum_le_sum; intro p _
    have hh := hpart e p
    have hh' : ((D e).coeff p).toNat ≤ frameCost x U (s e) p (b e) + frameCost x U (t e) p (b e) := by omega
    simpa only [mul_add] using Nat.mul_le_mul_left p.degree hh'
  refine ⟨M,P,(sum_le_sum fun e _ => hedge e).trans ?_⟩
  rw [sum_add_distrib]
  have h1 := bounded_uses univ (fun e => (s e,b e)) C hs' H
  have h2 := bounded_uses univ (fun e => (t e,b e)) C ht' H
  have hab := add_le_add h1 h2
  rw [Fintype.sum_prod_type H] at hab
  simpa only [two_mul,add_mul,H] using hab
end Data
section Witness
variable {E A W : Type*} [Fintype E] [DecidableEq E] [Fintype W]

lemma err_cast (hF : IsFunctionField k F) (M : A → Divisor k F) (s t : A) (g : Fˣ) :
    (err hF M s t g : ℤ) = Divisor.degree |M s - M t - Divisor.principal hF g| :=
  Int.toNat_of_nonneg (Divisor.degree_nonneg (abs_nonneg _))

theorem witnesses (hF : IsFunctionField k F) (M : A → Divisor k F) (s t : E → A) (g : E → Fˣ)
    {J : W → Type*} [∀ w, Fintype (J w)] (use : ∀ w, J w → E) (rot : ∀ w, Equiv.Perm (J w))
    (cycle : ∀ w j, t (use w j) = s (use w (rot w j)))
    (ht : ∀ w, Transcendental k ((∏ j, g (use w j) : Fˣ) : F)) (T : ℕ)
    (hused : ∀ e, (univ.filter fun (i : Σ w, J w) => use i.1 i.2 = e).card ≤ T) :
    2 * Fintype.card W ≤ T * ∑ e, err hF M (s e) (t e) (g e) := by
  have h (w : W) : 2 ≤ ∑ j, err hF M (s (use w j)) (t (use w j)) (g (use w j)) := by
    let z : Fˣ := ∏ j, g (use w j)
    let : FiniteDimensional k⟮(z : F)⟯ F := hF.finiteDimensional_adjoin (ht w)
    have hz : (1:ℤ) ≤ Divisor.degree (Divisor.poles hF z) := by
      rw [Divisor.degree_poles hF z (ht w)]
      exact_mod_cast (Module.finrank_pos (R := k⟮(z:F)⟯) (M:=F))
    apply Int.ofNat_le.mp
    simp only [Nat.cast_sum,Nat.cast_ofNat,err_cast,cycle]
    exact (show (2:ℤ) ≤ 2 * Divisor.degree (Divisor.poles hF z) by omega).trans
      (cycle_degree hF M (s ∘ use w) (rot w) (g ∘ use w))
  have h1 := sum_le_sum (s:=univ) (fun w _ => h w)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,mul_comm] at h1
  have h2 := bounded_uses univ (fun i : Σ w, J w => use i.1 i.2) T hused (fun e => err hF M (s e) (t e) (g e))
  rw [Fintype.sum_sigma] at h2
  exact h1.trans h2
end Witness
section Fork
lemma threshold {E H : Type*} [Fintype E] [DecidableEq H] (host : E → H) (v : E → ℕ)
    (L N : ℕ) (hN : 0 < N) : ∃ s, L * ((univ.filter fun e => s < v e).image host).card ≤ N ∧ s * N ≤ L * ∑ e, v e := by
  classical
  let S := ∑ e, v e
  let s := L * S / N
  let bad := univ.filter fun e => s < v e
  have hed : bad.card * (s+1) ≤ S := by
    calc bad.card * (s+1) = ∑ _ ∈ bad, (s+1) := by simp
      _ ≤ ∑ e ∈ bad, v e := sum_le_sum fun e he => Nat.succ_le_iff.mpr ((mem_filter.mp he).2)
      _ ≤ S := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hlow : L * bad.card < N := by
    apply Nat.lt_of_mul_lt_mul_right (a:=s+1)
    calc L * bad.card * (s+1) = L*(bad.card*(s+1)) := mul_assoc ..
      _ ≤ L * S := Nat.mul_le_mul_left _ hed
      _ < N*(s+1) := Nat.lt_mul_div_succ _ hN
  exact ⟨s,(Nat.mul_le_mul_left _ card_image_le).trans hlow.le,Nat.div_mul_le_self _ _⟩

theorem relative_cost_lower {E J : Type*} [Fintype E] [DecidableEq J] (host : E → J) (v : E → ℕ)
    (N D H B G A R L K : ℕ) (hN : 0 < N) (hW : N ≤ B*D) (hZ : ∑ e, v e ≤ G*N + A*D)
    (redraw : ∀ s, L * ((univ.filter fun e => s < v e).image host).card ≤ N → H ≤ R*(s+K)) :
    N*(H+1) ≤ (R*L*(G*B+A) + (R*K+1)*B)*D := by
  obtain ⟨s,hs,havg⟩ := threshold host v L N hN
  have hH := redraw s hs
  have hcost : s*N ≤ L*((G*B+A)*D) := calc
    s*N ≤ L*(∑e,v e) := havg
    _ ≤ L*(G*N+A*D) := Nat.mul_le_mul_left _ hZ
    _ ≤ L*(G*(B*D)+A*D) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hW) _)
    _ = _ := by ring
  calc N*(H+1) ≤ N*(R*(s+K)+1) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hH _)
    _ = R*(s*N) + (R*K+1)*N := by ring
    _ ≤ R*(L*((G*B+A)*D)) + (R*K+1)*(B*D) := add_le_add (Nat.mul_le_mul_left _ hcost) (Nat.mul_le_mul_left _ hW)
    _ = _ := by ring
end Fork
end
end Erdos101.HeightFork9
