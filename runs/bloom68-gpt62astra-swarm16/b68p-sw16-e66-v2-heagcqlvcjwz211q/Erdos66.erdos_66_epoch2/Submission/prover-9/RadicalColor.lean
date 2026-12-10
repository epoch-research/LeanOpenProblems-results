import Submission.ColorSizes
import Submission.ColorKernel
import Submission.LatticeLift
import Submission.PrimeGap

/-! # Small finite colorings for the simultaneous parabola directions

A fixed finite radical order can be used at both primes, independent of the signs
of the chosen root reductions. Its reduction modulo the primary prime gives the
actual field coloring; its reduction modulo the auxiliary prime realizes the
bounded-degree norm color. -/

namespace Erdos66.RadicalColor

open Filter Finset Module RadicalLattice SlopeCollision
open scoped Classical

private theorem no_short_of_lt {n l C : ℕ} {π : (Fin l → ℤ) →+ ZMod n}
    (h : ∀ v : Fin l → ℤ, v ≠ 0 → π v = 0 → ∀ H : ℤ, 0 ≤ H → (∀ j, |v j| ≤ H) →
      (n:ℤ) ≤ (C:ℤ)*H^l) (rad : ℕ) (hrad : C*rad^l < n) :
    ∀ v : Fin l → ℤ, π v = 0 → (∀ j, |v j| ≤ rad) → v = 0 := by
  intro v hv hbound
  by_contra hn
  have hc := h v hn hv rad (by positivity) hbound
  exact hrad.not_ge (by exact_mod_cast hc)

/-- One sparse line-color for every sufficiently large splitting primary prime,
for a finite list of cleared radical directions. The entropy bound is independent
of the degree of the radical order and of the chosen set of directions. -/
theorem eventually_rare_color {I : Type*} [Fintype I] (rad : I → ℕ) (rt : I → ℝ)
    (hrad : ∀ i, 0 < rad i) (hrt : ∀ i, rt i ^ 2 = (rad i : ℝ))
    (X : Finset (rootOrder rt)) (hX : 0 ∉ X)
    (m d extra : ℕ) (hm : 0 < m) (hd : m ≤ d^2) (hE : 0 < extra) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], (∀ i, IsSquare (rad i : ZMod p)) →
      ∃ φ : rootOrder rt →+* ZMod p, ∃ K : ℕ, 0 < K ∧ ∃ H : ZMod p → Fin K,
        Real.log ((extra*K : ℕ):ℝ) ≤ ((2*AuxCalibrate.gapLoss+1)/m)*Real.log p ∧
        Rare H (X.image φ) (2*d-1) := by
  classical
  obtain ⟨l,hl,b,C,hC,hmodel⟩ := root_lattice_model (fun i => (rad i : ℤ)) rt
    (by simpa only [Int.cast_natCast] using hrt)
  obtain ⟨qmin,hsep⟩ := exists_injOn_reductions b (insert 0 X)
  obtain ⟨A,hA,hamp⟩ := exists_mul_height_constant b (fun i : X => (i : rootOrder rt))
  have hCn : 0 < C.toNat := by omega
  have hAn : 0 < A.toNat := by omega
  have hCcast : (C.toNat : ℤ) = C := Int.toNat_of_nonneg hC.le
  have hAcast : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hA.le
  let : NeZero (AuxCalibrate.splitMod rad) := ⟨(AuxCalibrate.splitMod_pos hrad).ne'⟩
  have gap := Primes.eventually_exists_prime_log_interval (1 : ZMod (AuxCalibrate.splitMod rad)) isUnit_one
  filter_upwards [eventually_sizes rad hrad gap l m C.toNat A.toNat extra qmin hl hm hCn hAn hE,
    eventually_gt_atTop qmin, eventually_gt_atTop 2] with p hsizes hpsep hpodd
  intro hp hpsq
  obtain ⟨T⟩ := hsizes
  let : Fact T.q.Prime := ⟨T.hq⟩
  obtain ⟨φp,_,hkerp⟩ := hmodel p hp.out (by simpa only [Int.cast_natCast] using hpsq)
  obtain ⟨φq,_,hkerq⟩ := hmodel T.q T.hq (by simpa only [Int.cast_natCast] using T.squares)
  have hkp := no_short_of_lt (C := C.toNat) (π := coordRed b φp)
    (by simpa only [hCcast] using hkerp) T.rho T.hprad
  have hkq := no_short_of_lt (C := C.toNat) (π := coordRed b φq)
    (by simpa only [hCcast] using hkerq) (2*T.B) T.hqrad
  obtain ⟨Y,hY,hbound,hmid⟩ := LatticeLift.exists_section_zmod hp.out (coordRed b φp)
    T.rho (2*C.toNat) hkp T.hpcov
  let D : Bridge.DigitData (ZMod p) l m := {
    B := T.B, S := T.S, A := A.toNat, R := (l*(2*C.toNat)*T.rho : ℕ), rho := T.rho, K := T.K,
    hB := by exact_mod_cast T.hB, hS := T.hS, hA := by positivity, hbin := T.hBin,
    hcarry := T.hSmall, hlarge := T.hSpan, pi := coordRed b φp, Y := Y, hsec := hY,
    hker := hkp, hrep := by simpa using hbound, hrange := by exact_mod_cast T.hsing, hmid := hmid }
  have hSle : D.S ≤ (2*T.B : ℕ) := by
    change T.S ≤ ((2*T.B : ℕ):ℤ)
    push_cast
    have hApr : (1:ℤ) ≤ A.toNat := by exact_mod_cast hAn
    have := mul_le_mul_of_nonneg_right hApr T.hS.le
    nlinarith [T.hSmall, T.hS]
  have hOp (x) (hx : x ∈ X) : D.SmallOp ((basisMul b x).toAddMonoidHom) := by
    intro L v hv j
    change |basisMul b x v j| ≤ (A.toNat : ℤ) * L
    rw [hAcast]
    exact hamp ⟨x,hx⟩ v L ((abs_nonneg _).trans (hv j)) hv j
  have hnz (q : ℕ) (hq : qmin < q) (φ : rootOrder rt →+* ZMod q) (x) (hx : x ∈ X) : φ x ≠ 0 := by
    intro he
    have hzero : x = 0 := hsep q hq φ (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self ..)
      (he.trans (map_zero φ).symm)
    exact hX (hzero ▸ hx)
  obtain ⟨H,hrare⟩ := color_of_frame b X φp φq D rfl hpodd T.hqodd hd
    (fun v hv h => hkq v hv fun j => (h j).trans hSle) hOp
    (hnz p hpsep φp) (hnz T.q T.hqmin φq)
    ((hsep T.q T.hqmin φq).mono (Finset.subset_insert ..))
  refine ⟨φp,_,?_,H,?_,hrare⟩
  · change 0 < 2^l*(T.K*2)^(l*m)*T.q
    have := T.hK
    have := T.hq.pos
    positivity
  · change Real.log ((extra*(2^l*(T.K*2)^(l*m)*T.q) : ℕ):ℝ) ≤ _
    simpa only [Nat.mul_assoc] using T.hlog

/-- The target-independent coloring bound on all fixed-sum fibres of one sign
word. No consistent choices of square-root signs at the two primes are needed. -/
def SparseRoots {I : Type*} {p K : ℕ} [Fact p.Prime] (val : I → ℕ)
    (H : ZMod p → Fin K) (M : ℕ) : Prop :=
  ∀ (P : Finset I) (j : I → I) (s u v : ZMod p), s ≠ 0 →
    (∀ i ∈ P, (val i : ZMod p) + val (j i) = s) → Set.InjOn (fun i => (val i : ZMod p)) P →
    (P.filter (fun i => RootTag.Collision H (val i) (val (j i)) u v)).card ≤ M

/-- Main local certificate for a fixed Legendre sign word. `extra` may absorb any
fixed number of parity colors or constant factors in a downstream entropy bound. -/
theorem eventually_signed_color {I : Type*} [Fintype I] (val : I → ℕ) (positive : I → Bool)
    (ρ : ℕ) (hval : ∀ i, 0 < val i) (hρ : 0 < ρ)
    (m d extra : ℕ) (hm : 0 < m) (hd : m ≤ d^2) (hE : 0 < extra) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], legendreSym p ρ = -1 →
      (∀ i, legendreSym p (val i) = if positive i then 1 else -1) →
      ∃ K : ℕ, 0 < K ∧ ∃ H : ZMod p → Fin K,
        Real.log ((extra*K : ℕ):ℝ) ≤ ((2*AuxCalibrate.gapLoss+1)/m)*Real.log p ∧
        SparseRoots val H (2*(2*d-1)) := by
  classical
  let a (ij : I×I) := val ij.1
  let b (ij : I×I) := val ij.2
  let t := twist positive ρ
  let rad := dirRad a b t
  let rt := dirRoot a b t
  have hrad (i) : 0 < rad i := by
    have htw : 0 < t i := by dsimp [t,twist]; split <;> omega
    exact Nat.mul_pos (Nat.mul_pos htw (hval _)) (hval _)
  let X := univ.image (dirMul a b t)
  have hX : 0 ∉ X := by
    rintro hx
    obtain ⟨i,_,he⟩ := mem_image.mp hx
    have hp : 0 < ∏ j ∈ univ.erase i, a j := Finset.prod_pos fun j _ => hval _
    have hdpos : 0 < dirRoot a b t i := Real.sqrt_pos_of_pos (by exact_mod_cast hrad i)
    have hpos : 0 < (dirMul a b t i : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hp) hdpos
    exact hpos.ne' (congrArg Subtype.val he)
  filter_upwards [eventually_rare_color rad rt hrad (dirRoot_sq a b t) X hX m d extra hm hd hE]
    with p hcolor
  intro hprime hχρ hχ
  obtain ⟨φ,K,hK,H,hlog,hRare⟩ := hcolor (twist_good val positive ρ hχρ hχ)
  have nz (i : I) : (val i : ZMod p) ≠ 0 := by
    intro h
    have h' : ((val i : ℤ) : ZMod p) = 0 := by simpa using h
    have hi := hχ i
    rw [legendreSym,h',quadraticChar_zero] at hi
    split at hi <;> norm_num at hi
  have hL : ((∏ z, a z : ℕ): ZMod p) ≠ 0 := by
    rw [Nat.cast_prod]
    exact prod_ne_zero_iff.mpr fun i _ => nz i.1
  have hnρ : (ρ : ZMod p) ≠ 0 := by
    intro h
    have h' : ((ρ : ℤ) : ZMod p) = 0 := by simpa using h
    rw [legendreSym,h',quadraticChar_zero] at hχρ
    norm_num at hχρ
  let V : Finset (ZMod p) := {1,(ρ:ZMod p)}
  have hV : 0 ∉ V := by simp [V, Ne.symm hnρ]
  have hVcard : V.card ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
  have hR : Rare H (univ.image fun ij => φ (dirMul a b t ij)) (2*d-1) := by
    simpa only [X,Finset.image_image, Function.comp_def] using hRare
  refine ⟨K,hK,H,hlog,?_⟩
  intro P j s u v hs hsum hinj
  let f := fun i => (i,j i)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  let Q := P.image f
  have hall : ∀ ij ∈ Q, (a ij : ZMod p) ≠ 0 ∧ (b ij : ZMod p) ≠ 0 ∧ (a ij : ZMod p)+b ij=s := by
    intro ij hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact ⟨nz _,nz _,hsum i hi⟩
  have hQinj : Set.InjOn (fun ij => (a ij : ZMod p)) Q := by
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨i',hi',rfl⟩ := mem_image.mp hy
    exact congrArg f (hinj hi hi' he)
  have bound := reduced_card_collision_le Q a b t φ H (2*d-1) hR V hV
    (fun z _ => twist_mem positive ρ z) s u v hs hL hall hQinj
  have hcol : (P.filter (fun i => RootTag.Collision H (val i) (val (j i)) u v)).card ≤
      V.card * (2*d-1) := by
    simpa only [Q,Finset.filter_image,Finset.card_image_of_injective _ hf] using bound
  exact hcol.trans (Nat.mul_le_mul_right _ hVcard)

end Erdos66.RadicalColor
