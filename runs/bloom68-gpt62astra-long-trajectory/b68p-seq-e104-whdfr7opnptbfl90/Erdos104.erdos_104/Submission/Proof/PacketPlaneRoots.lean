import Submission.Proof.FieldPacket
import Submission.Proof.ThreeCarriersFlip

/-! # Seven actual roots over the marginal compositum
Real positions are ordinary complex numbers with their physical conjugates.
No automorphism of a packet field is assumed to preserve conjugation. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField PairRoots Finset
open scoped Classical ComplexConjugate

structure Proper {n : ℕ} (a b : Fin n → ℂ) (c : ℂ) (h : Fin n → ℂ) : Prop where
  sites : Function.Injective h
  ab : ∀ i, a i ≠ b i
  ac : ∀ i, a i ≠ c
  bc : ∀ i, b i ≠ c
  au : ∀ i, ‖a i-h i‖=1
  bu : ∀ i, ‖b i-h i‖=1
  cu : ∀ i, ‖c-h i‖=1

theorem dual_unit {z h : ℂ} (unit : ‖z-h‖=1) : (z-h)*(conj z-conj h)=1 := by
  rw [← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit]; norm_num

/-- A chosen signed square root, without making a generic sign choice. -/
def root (a b h : ℂ) := Complex.I*((2*h-a-b)/(a-b))

def disc {F : Type*} [Field F] (a A b B : F) := (4-(a-b)*(A-B))/((a-b)*(A-B))

theorem root_sq {a b h : ℂ} (ab : a≠b) (ha : ‖a-h‖=1) (hb : ‖b-h‖=1) :
    root a b h ^ 2 = disc a (conj a) b (conj b) := by
  have adj := (starRingEnd ℂ).injective.ne ab
  have e : (h-a)*(h-b)+(a-b)/(conj a-conj b)=0 := by
    simpa only [PairRoots.chord,Polynomial.IsRoot,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] using isRoot_chord_of_unit ab ha hb
  field_simp [sub_ne_zero.mpr adj] at e
  rw [root,mul_pow,Complex.I_sq,div_pow,disc]
  field_simp [sub_ne_zero.mpr ab,sub_ne_zero.mpr adj]
  linear_combination -4*e

abbrev Holds (K : Subfield ℂ) (a : ℂ) := a∈K ∧ conj a∈K

theorem dual_closed {K : Subfield ℂ} {z u : ℂ} (hu : Holds K u) (hz : z∈K) (e : ‖z-u‖=1) : Holds K z := by
  have h := eq_inv_of_mul_eq_one_right (dual_unit e)
  exact ⟨hz,(sub_eq_iff_eq_add.mp h) ▸ K.add_mem (K.inv_mem (K.sub_mem hz hu.1)) hu.2⟩

theorem decode_closed {K : Subfield ℂ} {a b d z : ℂ} (A : Holds K a) (B : Holds K b) (D : Holds K d)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) (az : ‖a-z‖=1) (bz : ‖b-z‖=1) (dz : ‖d-z‖=1) : Holds K z := by
  have e := ThreeCarriers.decode_eq ((starRingEnd ℂ).injective.ne ab) ((starRingEnd ℂ).injective.ne ad)
    bd (dual_unit az) (dual_unit bz) (dual_unit dz)
  apply dual_closed A _ ((norm_sub_rev ..).trans az)
  rw [← e,ThreeCarriers.decode]; exact K.add_mem A.1 (K.div_mem (K.sub_mem
    (K.div_mem (K.sub_mem A.1 B.1) (K.sub_mem A.2 B.2)) (K.div_mem (K.sub_mem A.1 D.1) (K.sub_mem A.2 D.2))) (K.sub_mem B.1 D.1))

theorem root_mem_iff {K : Subfield ℂ} (ii : Complex.I∈K) {a b z : ℂ} (A : a∈K) (B : b∈K) (ab : a≠b) :
    root a b z ∈ K ↔ z∈K := by
  constructor
  · intro r
    have e : z = (root a b z / Complex.I * (a-b)+a+b)/2 := by
      rw [root,mul_div_cancel_left₀ _ Complex.I_ne_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr ab)]; ring
    rw [e]; exact K.div_mem (K.add_mem (K.add_mem (K.mul_mem (K.div_mem r ii) (K.sub_mem A B)) A) B) (show (2:ℂ) ∈ K by norm_num)
  · exact fun hz ↦ K.mul_mem ii (K.div_mem (K.sub_mem (K.sub_mem (K.mul_mem (show (2:ℂ) ∈ K by norm_num) hz) A) B) (K.sub_mem A B))

theorem square_iff_selected {K : Subfield ℂ} (ii : Complex.I∈K) {a b z : ℂ} (A : Holds K a) (B : Holds K b)
    (ab : a≠b) (az : ‖a-z‖=1) (bz : ‖b-z‖=1) :
    IsSquare (disc (⟨a,A.1⟩ : K) ⟨conj a,A.2⟩ ⟨b,B.1⟩ ⟨conj b,B.2⟩) ↔ z ∈ K := by
  have e := root_sq ab az bz
  apply Iff.trans _ (root_mem_iff (z := z) ii A.1 B.1 ab); constructor
  · rintro ⟨w,wh⟩
    have wh' : root a b z ^2 = (w : ℂ)^2 := e.trans (by rw [sq]; exact congrArg Subtype.val wh)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp wh' with h|h
    · exact h ▸ w.2
    · exact h ▸ K.neg_mem w.2
  · intro hm; exact ⟨⟨_,hm⟩,Subtype.ext (by change disc a (conj a) b (conj b) = root a b z * root a b z; simpa only [sq] using e.symm)⟩

/-- Two square roots outside a degree-at-most-two base have a base-field ratio. -/
theorem quotient_in_base {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    [FiniteDimensional K E] (bound : Module.finrank K E ≤ 2) {x y : E}
    (nx : x ∉ Set.range (algebraMap K E)) (ny : y ∉ Set.range (algebraMap K E))
    (xx : x^2 ∈ Set.range (algebraMap K E)) (yy : y^2 ∈ Set.range (algebraMap K E)) :
    x/y ∈ Set.range (algebraMap K E) := by
  have non : (⊥ : IntermediateField K E) ≠ ⊤ := fun eq ↦ nx (mem_bot.mp (eq ▸ mem_top))
  have deg : Module.finrank K E = 2 := by
    have := Module.finrank_pos (R := K) (M := E)
    have := mt bot_eq_top_iff_finrank_eq_one.mpr non; omega
  let _ : Algebra.IsQuadraticExtension K E := { finrank_eq_two' := deg }
  let _ : IsSimpleOrder (Subalgebra K E) := Subalgebra.isSimpleOrder_of_finrank_prime K E (deg ▸ Nat.prime_two)
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  let S := AlgHom.equalizer σ.toAlgHom (AlgHom.id K E)
  rcases eq_bot_or_eq_top S with bot|top
  · have neg {r : E} (ne : r ∉ Set.range (algebraMap K E)) (rr : r^2 ∈ Set.range (algebraMap K E)) : σ r = -r := by
      obtain ⟨v,h⟩ := rr
      have e : (σ r)^2 = r^2 := by rw [← map_pow,← h,σ.commutes]
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
      intro er; exact ne (Algebra.mem_bot.mp (bot ▸ (show r∈S from er)))
    rw [map_div₀,neg nx xx,neg ny yy,neg_div_neg_eq]
  · exact show x/y ∈ S from top ▸ Algebra.mem_top

variable {a b h : Fin 7 → ℂ} {c : ℂ}

/-- The field budget simultaneously for ALL seven nominated physical sites. -/
theorem seven_field (K : Subfield ℂ) (M : Proper a b c h) (pins : ∀ i, Holds K (a i) ∧ Holds K (b i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ Module.finrank K E ≤ 2 ∧
      Holds E.toSubfield c ∧ ∀ i, Holds E.toSubfield (h i) := by
  let N : Matching a b c := ⟨⟨h,M.sites⟩,M.au,M.bu,M.cu⟩
  obtain ⟨E,fd,le,cc,cC,hh⟩ := PacketField.matching_field K N (by decide) M.ab M.ac M.bc
    (fun i ↦ ⟨(pins i).1.1,(pins i).1.2,(pins i).2.1,(pins i).2.2⟩)
  exact ⟨E,fd,le.trans (witnesses_le_two M.ab le_rfl),⟨cc,cC⟩,hh⟩

theorem seven_budget (K : Subfield ℂ) (ii : Complex.I∈K) (M : Proper a b c h)
    (pins : ∀ i, Holds K (a i) ∧ Holds K (b i)) :
    (Holds K c ∧ ∀ i, Holds K (h i)) ∨
      (5 ≤ (univ.filter (fun i ↦ h i ∉ K)).card ∧ ∀ i j, h i∉K → h j∉K → root (a i) (b i) (h i) / root (a j) (b j) (h j) ∈ K) := by
  classical
  have site {i} (he : h i∈K) := dual_closed (pins i).1 he ((norm_sub_rev ..).trans (M.au i))
  by_cases many : 2 < (univ.filter (fun i ↦ h i ∈ K)).card
  · obtain ⟨i,j,l,hi,hj,hl,ij,il,jl⟩ := two_lt_card_iff.mp many
    have hc := decode_closed (site (mem_filter.mp hi).2) (site (mem_filter.mp hj).2) (site (mem_filter.mp hl).2)
      (M.sites.ne ij) (M.sites.ne il) (M.sites.ne jl) ((norm_sub_rev ..).trans (M.cu i))
      ((norm_sub_rev ..).trans (M.cu j)) ((norm_sub_rev ..).trans (M.cu l))
    exact Or.inl ⟨hc,fun t ↦ decode_closed (pins t).1 (pins t).2 hc (M.ab t) (M.ac t) (M.bc t) (M.au t) (M.bu t) (M.cu t)⟩
  · refine Or.inr ⟨?_,?_⟩
    · have eq := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (fun i ↦ h i∈K)
      simp only [card_univ,Fintype.card_fin] at eq; omega
    · obtain ⟨E,fd,deg,_,sites⟩ := seven_field K M pins
      let up {x : ℂ} (hx : x∈K) : x∈E := E.algebraMap_mem (⟨x,hx⟩ : K)
      let r (i) : E := ⟨_,(root_mem_iff (K := E.toSubfield) (up ii) (up (pins i).1.1) (up (pins i).2.1) (M.ab i)).2 (sites i).1⟩
      have outside (i) (ne : h i ∉ K) : r i ∉ Set.range (algebraMap K E) := by
        rintro ⟨q,e⟩; apply ne ((root_mem_iff ii (pins i).1.1 (pins i).2.1 (M.ab i)).mp _)
        exact (show (q:ℂ) = root (a i) (b i) (h i) from congrArg Subtype.val e) ▸ q.2
      have square (i) : (r i)^2 ∈ Set.range (algebraMap K E) :=
        ⟨disc (⟨_,(pins i).1.1⟩ : K) ⟨_,(pins i).1.2⟩ ⟨_,(pins i).2.1⟩ ⟨_,(pins i).2.2⟩,Subtype.ext (root_sq (M.ab i) (M.au i) (M.bu i)).symm⟩
      intro i j hi hj
      obtain ⟨z,e⟩ := quotient_in_base deg (outside i hi) (outside j hj) (square i) (square j)
      exact (show (z:ℂ) = root (a i) (b i) (h i)/root (a j) (b j) (h j) from congrArg Subtype.val e) ▸ z.2

end
end Audit104.PacketPlane
