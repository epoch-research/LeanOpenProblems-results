import Submission.GridHash
import Submission.CollisionRows
import Submission.RowParam

/-! # Radial quadratics on fibers of a non-injective compressed radix word -/

namespace Erdos138.GridProfile
open Finset GridHash Radial

/-- Finite codomain for the squared digit-radius, with a possibly enlarged bound. -/
theorem radius_bounds {p : ℕ} (hp : 0 < p) (D x : ℕ) :
    0 ≤ radius p D x ∧ radius p D x ≤ (D:ℤ)*p^2 := by
  constructor
  · exact sum_nonneg (s := range D) (fun i _ => sq_nonneg (digitVec p x i))
  · have hx (i:ℕ) : (dig p i x : ℤ)^2 ≤ (p:ℤ)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.mod_lt (x/p^i) hp).le) 2
    simpa [radius_eq_sum, nsmul_eq_mul] using
      (sum_le_card_nsmul (range D) (fun i => (dig p i x : ℤ)^2) (p^2) (fun i _ => hx i))

def radFin {p D H : ℕ} (hp : 0 < p) (hH : D*p^2 ≤ H) (n : ℕ) : Fin (H+1) :=
  ⟨(radius p D n).toNat, Nat.lt_succ_of_le (hH.trans' (by
    rw [Int.toNat_le]; exact_mod_cast (radius_bounds hp D n).2))⟩

@[simp] theorem radFin_cast {p D H : ℕ} (hp : 0 < p) (hH : D*p^2 ≤ H) (n : ℕ) :
    ((radFin hp hH n).val:ℤ) = radius p D n := Int.toNat_of_nonneg (radius_bounds hp D n).1

/-- The common positive energy exists *before* choosing any fiber. -/
theorem factor {p D k a d : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp:k<p)
    (hsep:10 * D * k^2 * (k^3)^D < p) (hd : 0<d)
    (hgrid : ∀ t : Fin k, a+t.val*d < p^D)
    (hni : ¬Function.Injective (word p D k a d)) :
    ∃ E q : ℕ, 0 < E ∧ E ≤ D*(k*p)^2 ∧ 0 < q ∧ Sample.Intervals (word p D k a d) q ∧
      ∀ s : Fin k, ∃ H : ℤ, ∀ t : Fin k, ∀ l : ℤ,
        word p D k a d t = word p D k a d s → (t.val:ℤ)=s.val+q*l →
        radius p D (a+t.val*d) = radius p D (a+s.val*d) + H*l + (E:ℤ)*l^2 := by
  classical
  let f := word p D k a d
  obtain ⟨s₀,t₀,hst,hcol⟩ : ∃ s₀ t₀ : Fin k, s₀ < t₀ ∧ f t₀ = f s₀ := by
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨s,t,he,hne⟩ := hni
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨_,_,h,he.symm⟩
    · exact ⟨_,_,h,he⟩
  let ρ (i : Fin D) (t:Fin k) := C p a d i.val t.val
  have ppos := Fact.out (p:=p.Prime) |>.pos
  obtain ⟨q,u,hq,hqgap,hu,hub,hrows,hcoll⟩ := CollisionRows.rows_of_collision f ρ
    (fun i => frac p i.val a) (fun i => frac p i.val d)
    (fun i t => by simpa [ρ,C,mul_comm (frac p i.val d) (t.val:ℝ)] using carry_eq_floor p a d i.val t.val)
    (fun i => ⟨(frac_mem ppos i.val d).1, (frac_mem ppos i.val d).2.le⟩) s₀ t₀ hst
    (fun s t => by rw [Nat.cast_sub (show s₀.val≤t₀.val from hst.le)]; exact collision_iff hk hkp hsep s₀ t₀ hst hcol s t)
  let u' (i:ℕ) : ℤ := if h:i<D then u ⟨i,h⟩ else 0
  have hu'D : u' D=0 := by simp [u']
  have hu'0 : u' 0=0 := by
    by_cases hz : 0<D
    · have h0 := hu ⟨0,hz⟩
      simp only [ρ,C,carry,pow_zero,Nat.mod_one,mul_zero,add_zero,Nat.zero_div,
        Nat.cast_zero, sub_self, mul_zero, mul_eq_zero] at h0
      simpa only [u', dif_pos hz] using h0.resolve_left (by exact_mod_cast (Nat.sub_pos_of_lt (show s₀.val<t₀.val from hst)).ne')
    · simp [u',hz]
  have hb (i : ℕ) : 0 ≤ u' i ∧ u' i ≤ q := by
    by_cases hi : i<D
    · simpa [u',hi] using hub ⟨i,hi⟩
    · simp [u',hi]
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  have ha' := hgrid ⟨0,by omega⟩
  simp only [zero_mul, add_zero] at ha'
  have hd' := hgrid ⟨1,by omega⟩
  simp only [one_mul] at hd'
  have hdD : d < p^D := by omega
  have hlast (t : Fin k) : carry p a d D t.val = 0 := by
    unfold carry
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hdD, Nat.div_eq_of_lt (hgrid t)]
  have hsame {t s : Fin k} (he : f t=f s) : SameResidual p D a d q u' s.val t.val := by
    intro i hi
    if hlt : i<D then
      have hr := (hcoll s t).mp he ⟨i,hlt⟩
      dsimp [ρ,C] at hr
      simp only [Radial.residual, u', dif_pos hlt]; linear_combination hr
    else
      obtain rfl : i = D := by omega
      simp [Radial.residual,hlast,hu'D]
  let B := stride p d q u'
  let E := energy D B
  have hE : 0 < E := stride_energy_pos hq' hd hdD hu'0 hu'D
  have hEmax : E ≤ (D:ℤ)*((k:ℤ)*p)^2 := calc
    _ ≤ (D:ℤ)*((q:ℤ)*p)^2 := stride_energy_le ppos hq'.le (fun i _ => hb i)
    _ ≤ _ := by gcongr; exact_mod_cast (hqgap.trans ((Nat.sub_le _ _).trans t₀.isLt.le))
  refine ⟨E.toNat,q,(by omega : 0<E.toNat),?_,hq,hrows,?_⟩
  · rw [Int.toNat_le]; exact_mod_cast hEmax
  intro s
  refine ⟨linearCoeff D (digitVec p (a+s.val*d)) B,?_⟩
  intro t l he ht
  simpa only [Int.toNat_of_nonneg hE.le, E, B] using radius_eq_quadratic ppos hq' ht (hsame he)

/-- Enumeration form: only the constant and linear terms are row-specific. -/
theorem profile {p D k a d : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp:k<p)
    (hsep:10 * D * k^2 * (k^3)^D < p) (hd : 0<d)
    (hgrid : ∀ t : Fin k, a+t.val*d < p^D)
    (hni : ¬Function.Injective (word p D k a d)) :
    ∃ E : ℕ, 0 < E ∧ E ≤ D*(k*p)^2 ∧ ∀ z ∈ univ.image (word p D k a d),
      let R := univ.filter (fun t : Fin k => word p D k a d t = z)
      ∃ T B : ℤ, ∃ e : Fin R.card ≃ ↥R, ∀ j,
        radius p D (a+(e j).val.val*d)=T+B*j.val+(E:ℤ)*(j.val:ℤ)^2 := by
  classical
  obtain ⟨E,q,hpos,hbound,hq,hrows,hpar⟩ := factor hk hkp hsep hd hgrid hni
  refine ⟨E,hpos,hbound,?_⟩
  intro z hz R
  obtain ⟨j',_,hj'⟩ := mem_image.mp hz
  let f := word p D k a d
  have hne : R.Nonempty := ⟨j', mem_filter.mpr ⟨mem_univ _,hj'⟩⟩
  obtain ⟨e,base,he⟩ := RowParam.row_equiv f hq hrows z
  let j0 : Fin R.card := ⟨0,card_pos.mpr hne⟩
  let s : Fin k := (e j0).val
  have hs : s.val = base := by simpa only [j0,Fin.val_mk,mul_zero,add_zero] using he j0
  obtain ⟨H,hH⟩ := hpar s
  refine ⟨radius p D (a+s.val*d),H,e,?_⟩
  intro j
  apply hH
  · exact ((mem_filter.mp (e j).property).2).trans ((mem_filter.mp (e j0).property).2).symm
  · exact_mod_cast (he j).trans (by rw [hs])

end Erdos138.GridProfile
