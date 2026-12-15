import Submission.Envelope
import Submission.Arcs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Fourier compression to a fixed pair of masks, using the real Hilbert
space underlying a complex coordinate space. -/
namespace Erdos431.Chaos
open Finset Real
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
variable {t z N d : ℕ} {S U V : Finset ℕ} {ρ δ ε : ℝ}

abbrev Coord (S : Finset ℕ) := EuclideanSpace ℂ S
local instance (priority := 2500) (S : Finset ℕ) : InnerProductSpace ℝ (Coord S) :=
  InnerProductSpace.rclikeToReal ℂ (Coord S)

def vec (t : ℕ) (S : Finset ℕ) (j : Fin t) : Coord S :=
  WithLp.toLp 2 (fun s ↦ conj ((root t ^ (s:ℕ))^(j:ℕ)) / (√(t:ℝ):ℂ))

def basis (S : Finset ℕ) : (↥S ⊕ ↥S) → Coord S :=
  Sum.elim (fun s ↦ EuclideanSpace.single s 1) (fun s ↦ EuclideanSpace.single s Complex.I)

private theorem spans (ht : #S ≤ t) : Spanning (basis S) (2*(t:ℝ)) := by
  constructor
  · intro x
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    erw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [basis,EuclideanSpace.inner_single_right,sq]
  · simp [basis,Fintype.sum_sum_type]
    linarith [show (#S:ℝ) ≤ t by exact_mod_cast ht]

def atom (t : ℕ) (S : Finset ℕ) (j : Fin t) : Coord S →ₗ[ℝ] Coord S :=
  ((innerSL ℂ (vec t S j)).toLinearMap.smulRight (vec t S j)).restrictScalars ℝ

private theorem vec_norm (ht : 0 < t) (S : Finset ℕ) (j : Fin t) :
    ‖vec t S j‖^2 = (#S:ℝ)/t := by
  rw [EuclideanSpace.norm_sq_eq]
  have he (i : ↥S) : ‖(vec t S j) i‖^2 = 1/(t:ℝ) := by
    change ‖conj ((root t ^ (i:ℕ))^(j:ℕ)) / (√(t:ℝ):ℂ)‖ ^ 2 = _
    rw [norm_div,Complex.norm_conj,norm_pow,norm_pow,norm_root,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity),div_pow,sq_sqrt (by positivity)]
    simp
  simp [he,div_eq_mul_inv]

private theorem vec_iso (ht : 0 < t) (hs : S ⊆ range t) (x : Coord S) :
    ∑ j, ‖⟪vec t S j,x⟫_ℂ‖^2 = ‖x‖^2 := by
  let f (a : ℕ) := if ha : a ∈ S then x ⟨a,ha⟩ else 0
  have he (j : Fin t) : ⟪vec t S j,x⟫_ℂ = trig S f t j / (√(t:ℝ):ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,trig,sum_subtype S (fun a ↦ Iff.rfl),sum_div]
    unfold dotProduct
    refine sum_congr rfl fun a _ ↦ ?_
    change x a * conj (conj ((root t ^ (a:ℕ))^(j:ℕ)) / (√(t:ℝ):ℂ)) = _
    simp [f,mul_div_assoc]
  have hm : ∑ a ∈ S, ‖f a‖^2 = ‖x‖^2 := by
    rw [sum_subtype S (F := (inferInstance : Fintype ↥S)) (fun a ↦ Iff.rfl),EuclideanSpace.norm_sq_eq]
    simp [f]
  simp only [he,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (Nat.cast_nonneg t)]
  rw [← sum_div,Fin.sum_univ_eq_sum_range (fun j ↦ ‖trig S f t j‖^2),
    trig_parseval ht _ _ (fun a ha ↦ mem_range.mp (hs ha)),hm]
  field_simp

private theorem atoms_frame (ht : 0 < t) (hs : S ⊆ range t) (hr : 0 < ρ)
    (hr' : ρ ≤ 1) (h : (#S:ℝ) ≤ ρ*t) : Frame (atom t S) ρ := by
  refine ⟨hr,?_,?_,hr'⟩
  · intro i x y
    erw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
    change RCLike.re ⟪⟪vec t S i,x⟫_ℂ • vec t S i,y⟫_ℂ =
      RCLike.re ⟪x,⟪vec t S i,y⟫_ℂ • vec t S i⟫_ℂ
    rw [inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  · intro x
    have he (i : Fin t) : ‖atom t S i x‖^2 = ‖⟪vec t S i,x⟫_ℂ‖^2 * ((#S:ℝ)/t) := by
      change ‖⟪vec t S i,x⟫_ℂ • vec t S i‖^2 = _
      rw [norm_smul,mul_pow,vec_norm ht]
    simp_rw [he]
    rw [← sum_mul,vec_iso ht hs,mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) (sq_nonneg _)

def occupied (t : ℕ) [NeZero t] (U V : Finset ℕ) : Finset ℕ :=
  ((residues U t).image ZMod.val) ∪ ((residues V t).image fun y ↦ (-y).val)

private theorem occupied_range (t : ℕ) [NeZero t] (U V : Finset ℕ) : occupied t U V ⊆ range t := by
  intro n hn
  rcases mem_union.mp hn with h|h <;> obtain ⟨y,hy,rfl⟩ := mem_image.mp h <;>
    exact mem_range.mpr (ZMod.val_lt _)

private theorem occupied_size (t : ℕ) [NeZero t] (U V : Finset ℕ) :
    #(occupied t U V) ≤ #(residues U t) + #(residues V t) :=
  (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

private theorem reduce_root (t : ℕ) [NeZero t] (w : ℕ) :
    root t ^ (w:ZMod t).val = root t ^ w := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div w t,pow_add,pow_mul,root_period (NeZero.pos t),one_pow,mul_one]

private theorem neg_root (t : ℕ) [NeZero t] (w : ℕ) :
    root t ^ (-(w:ZMod t)).val = conj (root t ^ w) := by
  have hm : t ∣ (-(w:ZMod t)).val + w := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,ZMod.natCast_zmod_val,neg_add_cancel]
  have h1 := (show IsPrimitiveRoot (root t) t from Complex.isPrimitiveRoot_exp _ (NeZero.ne t))
    |>.pow_eq_one_iff_dvd _ |>.mpr hm
  rw [pow_add] at h1
  have h2 : root t ^ w * conj (root t ^ w) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,norm_root]; simp
  exact mul_left_cancel₀ (left_ne_zero_of_mul (h2 ▸ one_ne_zero)) ((mul_comm ..).trans
    (h1.trans h2.symm))

private theorem synth (ht : 0 < t) (W : Finset ℕ) (a : ℕ → ℕ) (c : ℕ → ℂ)
    (ha : ∀ w ∈ W, a w ∈ S) :
    ∃ x : Coord S, ∀ j : Fin t, ⟪vec t S j,x⟫_ℂ = ∑ w ∈ W, c w * (root t ^ a w)^(j:ℕ) := by
  let d (w : ℕ) : Coord S := if h : a w ∈ S then
    EuclideanSpace.single ⟨a w,h⟩ (c w * (√(t:ℝ):ℂ)) else 0
  refine ⟨∑ w ∈ W, d w,fun j ↦ ?_⟩
  rw [inner_sum]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [show d w = _ from dif_pos (ha w hw), EuclideanSpace.inner_single_right]
  change c w * (√(t:ℝ):ℂ) * conj (conj ((root t ^ a w)^(j:ℕ)) / (√(t:ℝ):ℂ)) = _
  simp only [map_div₀,starRingEnd_self_apply,Complex.conj_ofReal]
  have hne : (√(t:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'
  field_simp

theorem compressed (ht : 0 < t) [NeZero t] (hf : Frame (atom t (occupied t U V)) ρ)
    (h : Fin t → ℝ) (hh : ∀ i, |h i| ≤ 1) (d : ℕ) (F G : ℕ → ℂ) (hF : Sparse t z U F) (hG : Sparse t z V G) :
    ‖∑ j : Fin t, (h j:ℂ) * F j * G j‖ ≤
    envelope (atom t (occupied t U V)) (basis (occupied t U V)) h d * power t F * power t G := by
  let S := occupied t U V
  have hs : S ⊆ range t := occupied_range ..
  obtain ⟨c,hc⟩ := hF.2
  obtain ⟨b,hb⟩ := hG.2
  obtain ⟨x,hx⟩ := synth (S := S) ht U (fun w ↦ (w:ZMod t).val) c
    (fun w hw ↦ mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ hw)))
  obtain ⟨y,hy⟩ := synth (S := S) ht V (fun w ↦ (-(w:ZMod t)).val) (fun w ↦ conj (b w))
    (fun w hw ↦ mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ hw)))
  have h₁ (j : Fin t) : ⟪vec t S j,x⟫_ℂ = F j := by simp only [hx,hc,reduce_root]
  have h₂ (j : Fin t) : ⟪vec t S j,y⟫_ℂ = conj (G j) := by simp only [hy,hb,neg_root,map_sum,map_mul,map_pow]
  have hx' : power t F = ‖x‖ := by
    unfold power; rw [sum_range]; simp_rw [← h₁]; rw [vec_iso ht hs,sqrt_sq (norm_nonneg _)]
  have hy' : power t G = ‖y‖ := by
    have he := vec_iso ht hs y
    simp only [h₂,Complex.norm_conj] at he
    unfold power; rw [sum_range,he,sqrt_sq (norm_nonneg _)]
  have he : (∑ j : Fin t, (h j:ℂ) * F j * G j) = ⟪y,weighted (atom t S) h x⟫_ℂ := by
    rw [weighted,inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    change _ = ⟪y,h j • (⟪vec t S j,x⟫_ℂ • vec t S j)⟫_ℂ
    rw [← Complex.coe_smul,inner_smul_right,inner_smul_right,h₁,← inner_conj_symm,h₂,
      starRingEnd_self_apply,mul_assoc]
  rw [he,hx',hy']
  exact (norm_inner_le_norm ..).trans ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_right
    (envelope_controls hf (spans ((card_le_card hs).trans_eq (card_range _))) hh d x)
      (norm_nonneg _)))

/-- Correlations of distinct shifts give one envelope for all vectors on
the given pair of masks. -/
theorem compression {H : ℕ → Fin t → ℝ} (ht : 0 < t) (hd : 0 < d) (hδ : 0 < δ)
    (hu : (#(residues U t):ℝ) ≤ (2/3)^(z^2)*t) (hv : (#(residues V t):ℝ) ≤ (2/3)^(z^2)*t)
    (hr : ρ = 2*(2/3)^(z^2)) (hr' : ρ ≤ 1) (hc : Correlations H N (2^d) ε)
    (he : ((4*(↑(2^d:ℕ):ℝ)*ρ)^(2^d) + ε * (t:ℝ)^(2*2^d)) * (2*t) ≤ δ^(2*2^d)) :
    ∃ e : ℕ → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i ∈ range N, e i ^ 3) ≤ 2*N*δ^3 ∧
      ∀ a ∈ range N, ∀ F G : ℕ → ℂ, Sparse t z U F → Sparse t z V G →
        ‖∑ j : Fin t, (H a j:ℂ) * F j * G j‖ ≤ e a * power t F * power t G := by
  have : NeZero t := ⟨ht.ne'⟩
  let S := occupied t U V
  have hs : S ⊆ range t := occupied_range ..
  have hu' : (#S:ℝ) ≤ #(residues U t) + (#(residues V t):ℝ) := by
    exact_mod_cast occupied_size t U V
  have hr0 : 0 < ρ := by rw [hr]; positivity
  have hf : Frame (atom t S) ρ := atoms_frame ht hs hr0 hr' (by rw [hr]; linarith only [hu,hv,hu'])
  have hh := envelope_third hc hf (spans ((card_le_card hs).trans_eq (card_range _))) hd hδ
    (by simpa only [Fintype.card_fin] using he)
  let e (a : ℕ) := envelope (atom t S) (basis S) (H a) d
  refine ⟨fun i ↦ if i ∈ range N then e i else 0,?_,?_,?_⟩
  · intro i; dsimp only; split
    · rename_i hi; exact envelope_nonneg _ _ (hc.bounded i hi) d
    · exact le_rfl
  · refine le_trans ?_ hh
    exact sum_le_sum fun i hi ↦ by simp only [if_pos hi, e, le_refl]
  · intro a ha F G hF hG
    simp only [if_pos ha]
    exact compressed ht hf _ (hc.bounded _ ha) d F G hF hG
end
end Erdos431.Chaos
