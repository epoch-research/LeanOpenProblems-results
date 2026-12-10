import Submission.Proof.PlaceAntiBox

/-! # Sharp parent-relative bills and the literal small/large cutoff
The equivalent inhomogeneous `ε W + M` convention is used in the assembly.
These forms expose the actual lists and the sharp multiplicity factors for
clients charging into a larger parent. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
variable {I : Type*} {T : Table} {K : Type*} [Field K] {C : Clock K} {B : Raw K T}

theorem signed_budget [CharZero C.k] (H : ZeroMarks C B) :
    ∑ u∈cells T (signature C B), (lists T (fiber T (signature C B) u)).W ≤ (lists T T.sites).W := by
  have ex := sig_exposure H; simpa [rt] using exposure_holder T _ ex.1 ex.2.1 ex.2.2

theorem coarse_budget [CharZero C.k] {s : K} {d : ℤ} (A : Anchor C B s d) :
    ∑ u∈cells T (boxKey C B s d), (lists T (fiber T (boxKey C B s d) u)).W ≤ (lists T T.sites).W := by
  have ex := A.boxes; simpa [rt] using exposure_holder T _ ex.1 ex.2.1 ex.2.2.1

theorem parabolic_budget (J : Jet K C T) :
    ∑ u∈cells T J.z, (lists T (fiber T J.z u)).W ≤ rt 2*(lists T T.sites).W := by
  have ex := quad_exposure J.reads J.unlike; simpa using exposure_holder T _ ex.1 ex.2.1 ex.2.2

/-- Cutoff precedes the table, point set, and all three physical lists.
Small children pay at most `2t` times the number of occupied readings;
large children pay only one relative error on the Hölder budget. -/
theorem child_bills {P : Table → Prop} (law : Law P) {ε : ℝ} (ep : 0<ε) : ∃ t : ℝ, 0<t ∧ ∀ (T : Table) (z : ℂ → I) {a b c : ℕ},
    Exposure T z 0 1 a → Exposure T z 0 2 b → Exposure T z 1 2 c → (∀ u∈cells T z,P (T.restrict (fiber T z u) (fiber_sub ..))) →
    let w u := (lists T (fiber T z u)).W
    (∑ u∈(cells T z).filter (fun u => w u<t), ((fiber T z u).card:ℝ)) ≤ 2*t*(cells T z).card ∧
    (∑ u∈(cells T z).filter (fun u => t≤w u), ((fiber T z u).card:ℝ)) ≤ ε*rt ((a:ℝ)*b*c)*(lists T T.sites).W := by
  obtain ⟨L,hL,cap⟩ := law.relative (ε/2) (half_pos ep); let t := 2*L/ε+1
  have tp : 0<t := by dsimp [t]; positivity
  refine ⟨t,tp,fun T z a b c ex ey ez cert => ?_⟩
  let w u := (lists T (fiber T z u)).W; let U := cells T z
  let S := U.filter (fun u => w u<t); let V := U.filter (fun u => t≤w u)
  constructor
  · have le := sum_le_card_nsmul S (fun u => ((fiber T z u).card:ℝ)) (2*t) (fun u hu => (marks_le T (fiber_sub ..)).trans (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2.le (by norm_num)))
    rw [nsmul_eq_mul,mul_comm] at le; exact le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le ..)) (by positivity))
  · have each (u) (hu:u∈V) : ((fiber T z u).card:ℝ)≤ε*w u := by
      obtain ⟨inU,hi⟩ := mem_filter.mp hu; have q := cap T _ _ (cert u inU); change _≤ε/2*w u+L at q
      have le : 2*L/ε≤w u := by change 2*L/ε+1≤w u at hi; linarith only [hi]
      linarith only [q,(div_le_iff₀ ep).mp le]
    have sm := sum_le_sum each; rw [←mul_sum] at sm
    have sub : V⊆U := filter_subset ..
    have le := (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => (lists T (fiber T z u)).W_nonneg)).trans (exposure_holder T z ex ey ez)
    exact sm.trans ((mul_le_mul_of_nonneg_left le ep.le).trans_eq (mul_assoc ..).symm)
end
end PlaceAnti
