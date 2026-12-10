import Submission.JetTC
import Submission.RawContacts
import Submission.JetTCInterface

/-! # From raw place contacts to mixed sheet tests on a concrete curve -/

open Finset Polynomial TauCeti Erdos104.FunctionHeight
open scoped Polynomial.Bivariate WithZero
namespace Erdos104.JetInterpolation.TC
noncomputable section
variable {k F I J : Type*} [Field k] [Field F] [Algebra k F] {hF : IsFunctionField k F}

/-- A uniformizer selected separately at a place. -/
def param (v : Place k F) : F := Classical.choose (v.exists_ne_zero_ord_eq 1)

theorem param_ne (v : Place k F) : param v ≠ 0 := (Classical.choose_spec (v.exists_ne_zero_ord_eq 1)).1
@[simp] theorem ord_param (v : Place k F) : v.ord (param v)=1 := (Classical.choose_spec (v.exists_ne_zero_ord_eq 1)).2

variable [Fintype I] [IsAlgClosed k] {H K X : ℕ} (T : ScalarContact.Raw hF I J H K)
attribute [local instance] Classical.decEq Classical.propDecidable
variable (D : JetField hF (T.marks.image T.place) X H)

/-- Scalar multiplier from the global derivation to the Euler derivation. -/
def multiplier (v : Place k F) := param v / D.D (param v)

omit [IsAlgClosed k] in
private theorem param_deriv (v : Place k F) (hv : v ∈ T.marks.image T.place) :
    D.D (param v) ≠ 0 ∧ v.ord (D.D (param v))=-(D.ram v : ℤ) := by
  have hg := D.positive v hv (param v) <| by simp
  rw [ord_param] at hg; exact ⟨hg.1,by omega⟩

omit [IsAlgClosed k] in
private theorem vOrd (v : Place k F) {f:F} {m : ℤ} (h : m ≤ v.ord f) :
    v.valuation f ≤ WithZero.exp (-m) := by
  rcases eq_or_ne f 0 with rfl|hf
  · simp
  rw [v.valuation_eq_exp_neg_ord hf,WithZero.exp_le_exp]; omega

omit [IsAlgClosed k] in
private theorem ord_reg (T : ScalarContact.Raw hF I J H K) {j : J} (hj : j ∈ T.marks)
    {i : I} (hi : i=T.l j ∨ i=T.r j) : 0≤ (T.place j).ord (T.x i) := by
  rcases hi with rfl|rfl; exact T.left_regular j hj; exact T.right_regular j hj

open scoped Classical in
/-- Construct the complete jet-event data from the original list of raw contacts
and global derivative; the mark, site and layer sets themselves are unchanged. -/
def events : Events (J := J) (places hF) T.x (fun i => D.D (T.x i)) K (K*H) where
  marks := T.marks
  l := T.l
  r := T.r
  place := T.place
  level := T.level
  multiplicity := fun j => ((T.place j).ord (T.x (T.r j)-T.x (T.l j))).toNat
  ram := D.ram
  lam := multiplier T D
  depth := by intro j hj; have := T.contact j hj; omega
  reg_x := by intro j hj i hi; simp only [mem_insert,mem_singleton] at hi; change (T.place j).valuation (T.x i) ≤ 1; simpa using vOrd _ (ord_reg T hj hi)
  reg_y := by
    intro j hj i hi; simp only [mem_insert,mem_singleton] at hi
    have hu := D.regular (T.place j) (mem_image_of_mem _ hj) _ (ord_reg T hj hi)
    change (T.place j).valuation (D.D (T.x i)) ≤ WithZero.exp ((D.ram (T.place j):ℕ):ℤ)
    simpa only [neg_neg] using vOrd _ hu
  diff_x := by
    intro j hj; change (T.place j).valuation _ = _
    rw [(T.place j).valuation_eq_exp_neg_ord (sub_ne_zero.mpr (T.injective.ne (T.distinct j hj).symm))]
    have := T.contact j hj; congr 2; omega
  diff_y := by
    intro j hj; change (T.place j).valuation (D.D (T.x (T.r j))-D.D (T.x (T.l j))) = _
    rw [← map_sub]; have hc := T.contact j hj
    have hh := D.positive (T.place j) (mem_image_of_mem _ hj) (T.x (T.r j)-T.x (T.l j)) (by omega)
    rw [(T.place j).valuation_eq_exp_neg_ord hh.1,hh.2]; congr 1; omega
  lam_val := by
    intro j hj; change (T.place j).valuation (param _ / D.D (param _)) = _
    have hp := param_deriv T D (T.place j) (mem_image_of_mem _ hj)
    rw [map_div₀,(T.place j).valuation_eq_exp_neg_ord (param_ne _),(T.place j).valuation_eq_exp_neg_ord hp.1,
      ord_param,hp.2,← WithZero.exp_sub]; congr 1; ring
  cap := T.incidence
  pair := T.pairCap

omit [IsAlgClosed k] in
private theorem along {j : J} (hj : j ∈ T.marks) {Q : F[X][Y]} {i : I} (he : T.l j=i ∨ T.r j=i)
    (hw : (T.place j).valuation (slope Q (multiplier T D (T.place j)) (T.x i) (D.D (T.x i)) - multiplier T D (T.place j)*
      rawSec (T.x (T.l j)) (D.D (T.x (T.l j))) (T.x (T.r j)) (D.D (T.x (T.r j)))) < 1) :
    ∃ t : F, t ≠ T.x i ∧ 0≤ (T.place j).ord t ∧ 2*((T.level j+1:ℕ):ℤ) ≤ (T.place j).ord (t-T.x i) ∧
      (T.place j).valuation (slope Q (multiplier T D (T.place j)) (T.x i) (D.D (T.x i)) - multiplier T D (T.place j)*(D.D (t-T.x i)/(t-T.x i))) < 1 := by
  rcases he with rfl | rfl
  · exact ⟨T.x (T.r j),T.injective.ne (T.distinct _ hj).symm,T.right_regular _ hj,T.contact _ hj,by simpa only [rawSec,map_sub] using hw⟩
  · have hc := T.contact j hj
    rw [← neg_sub (T.x (T.l j)) (T.x (T.r j)),(T.place j).ord_neg] at hc
    refine ⟨T.x (T.l j),T.injective.ne (T.distinct _ hj),T.left_regular _ hj,hc,?_⟩
    rw [rawSec_symm] at hw; simpa only [rawSec,map_sub] using hw

open scoped Classical in
/-- The single-place separated-site hypothesis transfers back to the actual
weighted list. -/
theorem packets_of_test {a b S₀ : ℕ} (test : PacketTest k F b S₀) : (events T D).LocalPackets S₀ a b := by
  classical
  intro Q hr dw dw' dy dy' p Z hz hsep
  rcases Z.eq_empty_or_nonempty with rfl|hZ
  · simp
  obtain ⟨i,hi⟩ := hZ; obtain ⟨j,hj,hp,-⟩ := hz i hi
  change j ∈ T.marks at hj; change (T.place j,T.level j)=p at hp
  subst p
  let v := T.place j
  let h := T.level j+1
  have hv : v ∈ T.marks.image T.place := mem_image_of_mem _ hj
  have hh := test v (param v) D.D (ord_param _) (param_deriv T D v hv).1 a h Q (Z.image T.x) (by dsimp [h];omega) hr dw dw' dy dy' ?_ ?_
  · rwa [card_image_of_injective Z T.injective] at hh
  · intro s hs t ht hne; obtain ⟨i,hi,rfl⟩ := mem_image.mp hs; obtain ⟨i',hi',rfl⟩ := mem_image.mp ht
    have ha := hsep i hi i' hi' (fun he => hne (congrArg _ he))
    change ¬v.valuation (T.x i-T.x i') ≤ WithZero.exp (-((T.level j:ℤ)+1)) at ha
    rw [v.valuation_eq_exp_neg_ord (sub_ne_zero.mpr hne),WithZero.exp_le_exp] at ha
    dsimp [h]; omega
  · intro s hs; obtain ⟨i,hi,rfl⟩ := mem_image.mp hs; obtain ⟨u,hu,hl,he,hS,hN,hW⟩ := hz i hi
    change u∈T.marks at hu; change (T.place u,T.level u)=(T.place j,T.level j) at hl
    have h₁ : T.place u=v := congrArg Prod.fst hl
    have h₂ : T.level u=T.level j := congrArg Prod.snd hl
    change T.l u=i ∨ T.r u=i at he
    refine ⟨h₁ ▸ ord_reg T hu (he.imp Eq.symm Eq.symm), hS,hN,?_⟩
    have hpw : (T.place u).valuation (slope Q (multiplier T D (T.place u)) (T.x i) (D.D (T.x i)) - multiplier T D (T.place u)*
      rawSec (T.x (T.l u)) (D.D (T.x (T.l u))) (T.x (T.r u)) (D.D (T.x (T.r u)))) < 1 := by rw [h₁]; exact hW
    simpa only [h₁,h₂,h,Nat.cast_add,Nat.cast_one,multiplier] using along T D hu he hpw

include D in
/-- The raw scalar-contact quota on a concrete function field. -/
theorem raw_count [Infinite k] [CharZero F] {q S₀ : ℕ} (hH : 0<H) (hK : 0<K) (hq : 0<q)
    (test : PacketTest k F (highB (2*K) (8*(3*q))) S₀)
    (hn : contactThreshold q (2*K) (4*(2*K)^3*S₀) 1*(X+1)^2 ≤ Fintype.card I) :
    q*T.marks.card ≤ (Fintype.card I)^2*H := by
  let := infinite_places hF
  obtain ⟨v⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨hd,he,bank⟩ := bank_at hF v
  refine (events T D).sparse_count_of_local (compatible hF) hH hK hq T.injective ?_ ?_ (he.le.trans D.genus_le)
    (by rw [hd]; decide) bank D.total_ram le_rfl T.layerCap hn (packets_of_test T D test)
  · intro i; exact_mod_cast (mass_poles hF (T.x i)).le.trans (T.height_le i)
  · intro i; exact_mod_cast (mass_poles hF _).le.trans (D.height_D _ (T.height_le i))

end
end Erdos104.JetInterpolation.TC
