import Submission.Proof.GuideDetector
import Submission.Proof.GuideDetectorRelativeCount
import Submission.Proof.GuideDetectorRelativeStrands

/-!
# Relative torus detector: balance on an independently specified cut mask

A secondary torus row supplies a possibly sparse set of slots. The same table
works regardless of its start and step and even if correlated perfectly with
the guide row. Only the external cuts and their Boolean readout are fixed.
-/

namespace Erdos138.GuideDetector

open Finset

/-- Bit on a secondary torus row with arbitrary coordinate cuts. Real lifts
are unrestricted; all comparisons include equality. -/
noncomputable def maskAt {r C : ℕ} (cut : Fin r → Fin C → ℝ)
    (R : (Fin r → Fin C → Ordering) → Fin 2) (z ω : Fin r → ℝ) (j : ℕ) : Fin 2 :=
  R fun i a ↦ compare (Int.fract (z i+(j:ℝ)*ω i)) (cut i a)

private theorem relative_blocks {n r C B l t : ℕ} (hB : 0<B)
    (cut : Fin r → Fin C → ℝ) (R : (Fin r → Fin C → Ordering) → Fin 2)
    (room : (((2*l*(l+1)*(B+1)+1)^(2*n)*(2*l*(l+1)*(C+1)+1)^(2*r):ℕ):ℝ)
      *2*(81/128:ℝ)^t < 1) :
    ∃ H : Box n B → Fin 2, ∀ x y : Fin n → ℝ, ∀ i : Fin n,
      1 ≤ (B:ℝ)*|y i| → (l:ℝ)*|y i| ≤ 1/2 → ∀ z ω : Fin r → ℝ, ∀ c : Fin 2,
      (univ.filter (fun j : Fin l ↦ maskAt cut R z ω j.val = 1)).card ≤
      4*(univ.filter (fun j : Fin l ↦ maskAt cut R z ω j.val = 1 ∧ H (trace hB l x y j) = c)).card + 4*t := by
  classical
  obtain ⟨L,hL,hm⟩ := trace_library (n:=n) hB l
  obtain ⟨P,hP,hpm⟩ := Torus.torus_readout_library (k:=l) (fun _ _ ↦ 0) cut (fun _ ↦ R)
  let I := (L.filter Function.Injective) ×ˢ P
  let take (b : (Fin l → Box n B) × (Fin l → Fin 2)) := (univ.filter (fun j ↦ b.2 j = 1)).image b.1
  let S := I.image take
  have hsize : S.card ≤ (2*l*(l+1)*(B+1)+1)^(2*n)*(2*l*(l+1)*(C+1)+1)^(2*r) := by
    calc S.card ≤ I.card := card_image_le
         _ = (L.filter Function.Injective).card*P.card := card_product ..
         _ ≤ _ := Nat.mul_le_mul ((card_filter_le ..).trans hL) hP
  obtain ⟨H,hH⟩ := relative_family S (t:=t) (lt_of_le_of_lt (by gcongr) room)
  refine ⟨H, fun x y i lo hi z ω c ↦ ?_⟩
  let m (j : Fin l) := maskAt cut R z ω j.val
  let p := trace hB l x y
  have hp : Function.Injective p := injective_trace i lo hi x
  have hm' : m∈P := by simpa [m,maskAt] using hpm z ω
  have htake : take (p,m) ∈ S := mem_image.mpr ⟨(p,m),mem_product.mpr ⟨mem_filter.mpr ⟨hm x y,hp⟩,hm'⟩,rfl⟩
  have hsmall : (take (p,m)).card ≤ 4*((take (p,m)).filter (H · = c)).card + 4*t := by
    by_cases h : 4*t ≤ (take (p,m)).card
    · exact (hH _ htake h c).trans (Nat.le_add_right ..)
    · omega
  simpa only [take,filter_image,card_image_of_injective _ hp,filter_filter,p,m] using hsmall

/-- Either a torus return occurs, or there is a single stride for all starts.
The integer span is small enough to lose at most `1/(4*M)` of the slots. -/
private theorem relative_stride {n B l k M : ℕ} (hn : 0<n) (hl : 0<l) (_hM : 0<M)
    (hB : B=4*l) (θ : TorusN n) :
    (∃ q : ℕ, 0<q ∧ q≤B^n ∧ (k:ℝ)*‖q • θ‖ ≤ ((2*M*B^n:ℕ):ℝ)) ∨
    ∃ d : ℕ, ∃ y : Fin n → ℝ, ∃ a : Fin n, 1 ≤ (B:ℝ)*|y a| ∧ (l:ℝ)*|y a| ≤ 1/2 ∧
      4*M*(d*l) ≤ k ∧ ∀ i, (y i : UnitAddCircle) = d • θ i := by
  classical
  let θ' (i : Fin n) := rep (θ i)
  obtain ⟨q,hq,hQ,z,hz⟩ := simultaneous (B:=B) (by omega) θ'
  let δ (i : Fin n) : ℝ := (q:ℝ)*θ' i-z i
  obtain ⟨a,_,hmax⟩ := univ.exists_max_image (fun i : Fin n ↦ |δ i|) ⟨⟨0,hn⟩,mem_univ _⟩
  let v := |δ a|
  by_cases res : (k:ℝ)*v ≤ ((2*M*B^n:ℕ):ℝ)
  · left; refine ⟨q,hq,hQ, (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α:=ℝ) k)).trans res⟩
    apply (pi_norm_le_iff_of_nonneg (show 0≤v from abs_nonneg _)).mpr; intro i
    change ‖q • θ i‖ ≤ v
    have e : (((q:ℝ)*θ' i : ℝ) : UnitAddCircle) = q • θ i := by
      dsimp [θ']; rw [←nsmul_eq_mul, AddCircle.coe_nsmul, coe_rep]
    rw [← e, UnitAddCircle.norm_eq]
    exact (round_le _ (z i)).trans (hmax i (mem_univ i))
  · right
    have hqa : ((2*M*q:ℕ):ℝ) < (k:ℝ)*v :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hQ)).trans_lt (lt_of_not_ge res)
    have hv : 0<v := by
      by_contra! he
      linarith only [hqa, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) he,
        Nat.cast_nonneg (α:=ℝ) (2*M*q)]
    obtain ⟨e,hlo,hhi,hspan⟩ := choose_stride hl hB hv (hz a).le hqa
    let y (i : Fin n) := (e:ℝ)*δ i
    have hy : |y a| = (e:ℝ)*v := by rw [show y a = (e:ℝ)*δ a from rfl,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine ⟨q*e,y,a,hy ▸ hlo,hy ▸ hhi, ?_, fun i ↦ ?_⟩
    · calc 4*M*((q*e)*l) = 2*((2*M*q*e)*l) := by ring
           _ ≤ _ := hspan
    · have hq' : (((q:ℝ)*θ' i : ℝ):UnitAddCircle) = q • θ i := by
        dsimp [θ']; rw [←nsmul_eq_mul,AddCircle.coe_nsmul,coe_rep]
      have hz' : (((z i:ℤ):ℝ):UnitAddCircle) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨z i,by simp⟩
      change (((e:ℝ)*((q:ℝ)*θ' i-z i) : ℝ):UnitAddCircle) = _
      rw [←nsmul_eq_mul,AddCircle.coe_nsmul,AddCircle.coe_sub,hq',hz',sub_zero,←mul_smul,Nat.mul_comm]

/-- All offsets and geometric lifts of one stride give genuine subrows. -/
private theorem eval_subrow {n B l : ℕ} (hB : 0<B) (H : Box n B → Fin 2) (x θ : TorusN n)
    (d u : ℕ) (y : Fin n → ℝ) (hy : ∀ i, (y i : UnitAddCircle) = d • θ i) (j : Fin l) :
    gridColor hB H (x+(u+j.val*d) • θ) = H (trace hB l (fun i ↦ rep (x i+u • θ i)) y j) := by
  apply congrArg H; funext i
  have he : ((rep (x i+u • θ i)+(j.val:ℝ)*y i:ℝ):UnitAddCircle) = x i+(u+j.val*d) • θ i := by
    rw [AddCircle.coe_add,←nsmul_eq_mul,AddCircle.coe_nsmul,coe_rep,hy,add_smul,mul_smul,add_assoc]
  change cell hB (rep (x i+(u+j.val*d) • θ i)) = _
  rw [←he,rep_coe]; exact Fin.ext (by simp only [cell,trace,Int.fract_fract])

private theorem mask_subrow {r C : ℕ} (cut : Fin r → Fin C → ℝ) (R : (Fin r → Fin C → Ordering) → Fin 2)
    (z ω : Fin r → ℝ) (d u j : ℕ) :
    maskAt cut R z ω (u+j*d) = maskAt cut R (fun i ↦ z i+(u:ℝ)*ω i) (fun i ↦ (d:ℝ)*ω i) j := by
  apply congrArg R; funext i a
  rw [show z i+((u+j*d:ℕ):ℝ)*ω i = z i+(u:ℝ)*ω i+(j:ℝ)*((d:ℝ)*ω i) by push_cast; ring]

/-- **Punctured detector.** A secondary `r`-torus with `C` cuts per coordinate
and any fixed joint readout selects the outside mask. Given the promised density
`1/M`, the two bits have at least `|outside|/8` occurrences *on the outside*,
unless the original step resonates. `Q=B^n`, `D=2*M*Q`. -/
theorem relative_torus_detector {n r C : ℕ} (hn : 0<n) (M : ℕ) (hM : 0<M) (B₀ : ℕ)
    (cut : Fin r → Fin C → ℝ) (R : (Fin r → Fin C → Ordering) → Fin 2) :
    ∃ B : ℕ, B₀ ≤ B ∧ ∃ hB : 0<B, ∃ H : Box n B → Fin 2,
      ∀ x θ : TorusN n, ∀ z ω : Fin r → ℝ, ∀ k : ℕ,
        k ≤ M*((range k).filter (fun j ↦ maskAt cut R z ω j=1)).card →
        (∀ c : Fin 2, ((range k).filter (fun j ↦ maskAt cut R z ω j=1)).card ≤
          8*((range k).filter (fun j ↦ maskAt cut R z ω j=1 ∧ gridColor hB H (x+j • θ)=c)).card) ∨
        (∃ q : ℕ, 0<q ∧ q≤B^n ∧ (k:ℝ)*‖q • θ‖ ≤ ((2*M*B^n:ℕ):ℝ)) := by
  classical
  obtain ⟨t,h₀,ht,hr⟩ := relative_scale (16*M) (64*M) C n r B₀
  let l := 16*M*t
  let B := 64*M*t
  have hl : 0<l := by dsimp [l]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hBl : B=4*l := by dsimp [B,l]; ring
  obtain ⟨H,hH⟩ := relative_blocks (n:=n) (l:=l) hB cut R hr
  refine ⟨B,h₀.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<64*M)),hB,H,fun x θ z ω k hd ↦ ?_⟩
  rcases relative_stride hn hl hM hBl θ (k:=k) with h | ⟨d,y,a,lo,hi,hspan,hstep⟩
  · exact Or.inr h
  left; intro c
  apply sliding_relative hM ht (show l=16*M*t from rfl) hspan _ _ hd
  intro u
  have hh := hH (fun i ↦ rep (x i+u • θ i)) y a lo hi (fun i ↦ z i+(u:ℝ)*ω i) (fun i ↦ (d:ℝ)*ω i) c
  simpa only [mask_subrow cut R z ω d u, eval_subrow hB H x θ d u y hstep] using hh

end Erdos138.GuideDetector
