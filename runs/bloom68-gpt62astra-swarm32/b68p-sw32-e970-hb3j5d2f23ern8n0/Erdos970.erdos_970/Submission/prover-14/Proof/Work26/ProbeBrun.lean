import Submission.Proof.Work26.ProbeParity
import Submission.Proof.Work26.Window
import Submission.Proof.Work6.ProbeLower

/-! # Physical prime probes after the small off-prime sieve

The discrepancy input is an interval Bombieri–Vinogradov bound for a common multiplier `v`.
The candidate set consists exclusively of actual signed-integer sites, not of AP residue labels.
-/
namespace Erdos970.RationalProbe
open Finset Filter

/-- The small forbidden rows containing the physical site. -/
def hits (S : Finset ℕ) (a n : ℤ) := S.filter fun (p : ℕ) => n ≡ a [ZMOD (p:ℤ)]

private lemma subset_hits {S T : Finset ℕ} (hT : T ⊆ S) (a n : ℤ) :
    T ⊆ hits S a n ↔ onRow a T n := by
  constructor
  · intro hh p hp; exact (mem_filter.mp (hh hp)).2
  · intro hh p hp; exact mem_filter.mpr ⟨hT hp,hh p hp⟩

private lemma count_eq {S J : Finset ℕ} (hJ : J ⊆ S) (a : ℤ) (T : Finset ℤ) (w : ℤ → ℝ) :
    LocalBrun6.count T w (hits S a) ∅ J = ∑ n ∈ T.filter (onRow a J), w n := by
  classical
  rw [LocalBrun6.count,sum_filter]
  exact sum_congr rfl fun n _ => by simp [subset_hits hJ]

lemma wSite_eq {u b n : ℤ} {v t : ℕ} (hb : b ≠ 0) (he : (v:ℤ)*n-u=b*t) :
    wSite v u b n = Real.log t := by
  rw [wSite,he,Int.mul_ediv_cancel_left _ hb]; simp

/-- An arbitrary BV error budget transports to LocalBrun6's row-sum hypothesis without
multiplying its ℓ¹ norm by the number of compatible squarefree products. -/
theorem exists_row_error {u b a : ℤ} {v z X l h D : ℕ} {S : Finset ℕ}
    (hv : 0 < v) (hu : IsCoprime u (v:ℤ)) (hS : S ⊆ smallOff z v u a)
    (hb : b = (mult v u a:ℤ) ∨ b = -(mult v u a:ℤ))
    (hwin : ∀ t ∈ Ioc l h, (v:ℤ)-u ≤ b*t ∧ b*t ≤ (v:ℤ)*X-u)
    {E : ℝ} (hbv : ∀ c : (d : ℕ) → (ZMod (v*d))ˣ,
      (∑ d ∈ Icc 1 D, |thetaIoc _ (c d) l h - ((h:ℝ)-l)/(v*d).totient|) ≤ E) :
    ∃ err : ℕ → ℝ, (∀ d, 0 ≤ err d) ∧ (∑ d ∈ Icc 1 D, err d) ≤ E ∧
      ∀ J ⊆ S, LocalBrun6.modProd J ≤ D →
        |LocalBrun6.count (pSites v u b X l h) (wSite v u b) (hits S a) ∅ J -
          (((h:ℝ)-l)/v.totient)*LocalBrun6.mass (g v) J| ≤ err (LocalBrun6.modProd J) := by
  classical
  let C := S.powerset.filter (fun J => modulus J ≤ D)
  let f (J : Finset ℕ) := |rowError u b a v X l h J|
  have mem_iff (J : Finset ℕ) : J ∈ C ↔ J ⊆ S ∧ modulus J ≤ D := by simp [C]
  have hc (J : Finset ℕ) (hJ : J ∈ C) := (mem_iff J).mp hJ
  have hp (J : Finset ℕ) (hJ : J ∈ C) (p : ℕ) (hm : p ∈ J) := smallOff_prime (hS ((hc J hJ).1 hm))
  have hrepr (J : Finset ℕ) (hJ : J ∈ C) : (modulus J).primeFactors = J := Nat.primeFactors_prod (hp J hJ)
  have hsub : C.image modulus ⊆ Icc 1 D := by
    rintro d hd
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨modulus_pos (hp J hJ),(hc J hJ).2⟩
  have hinj : Set.InjOn modulus (C : Set (Finset ℕ)) := fun J hJ K hK h =>
    hrepr J hJ ▸ hrepr K hK ▸ congrArg Nat.primeFactors h
  let err (d : ℕ) : ℝ := if d ∈ C.image modulus then f d.primeFactors else 0
  refine ⟨err,fun d => by dsimp only [err]; split <;> (first | exact le_rfl | exact abs_nonneg _), ?_, ?_⟩
  · calc ∑ d ∈ Icc 1 D, err d
           = ∑ d ∈ (Icc 1 D).filter (· ∈ C.image modulus), f d.primeFactors := by rw [sum_filter]
         _ = ∑ d ∈ C.image modulus, f d.primeFactors := by congr 1; ext d; simp only [mem_filter]; exact and_iff_right_of_imp (fun hd => hsub hd)
         _ = ∑ J ∈ C, f (modulus J).primeFactors := sum_image hinj
         _ = ∑ J ∈ C, f J := sum_congr rfl fun J hJ => congrArg f (hrepr J hJ)
         _ ≤ E := sum_rowError_le u b a v X l h D C hv (signed_mult_ne_zero hb) hu
           (fun J hJ => ⟨(hc J hJ).2,signed_mult_isCoprime_modulus hb ((hc J hJ).1.trans hS),
             fun p hm => ⟨hp J hJ p hm,smallOff_off (hS ((hc J hJ).1 hm))⟩⟩) hwin E hbv
  · intro J hJ hD
    have hm := (mem_iff J).mpr ⟨hJ,hD⟩
    change _ ≤ err (modulus J)
    rw [count_eq hJ]; simp only [err, if_pos (mem_image_of_mem modulus hm), hrepr J hm]
    rfl

/-- A literal small-sieved site retains its prime certificate, and no chosen off row hits it. -/
private lemma support_cert {u b a n : ℤ} {v X z l h : ℕ} {S : Finset ℕ}
    (hz : z ≤ l)
    (hn : n ∈ LocalBrun6.support (pSites v u b X l h) (wSite v u b) (hits S a) S) :
    n ∈ Icc (1:ℤ) X ∧ ∃ t : ℕ, t.Prime ∧ z < t ∧ (v:ℤ)*n-u=b*t ∧
      ∀ p ∈ S, ¬ n ≡ a [ZMOD (p:ℤ)] := by
  obtain ⟨hsi,hndis,_⟩ := LocalBrun6.mem_support.mp hn
  obtain ⟨hi,t,ht,he⟩ := mem_filter.mp hsi
  obtain ⟨hth,hp⟩ := mem_filter.mp ht
  exact ⟨hi,t,hp,hz.trans_lt (mem_Ioc.mp hth).1,he,fun p hs hp =>
    Finset.disjoint_left.mp hndis hs (mem_filter.mpr ⟨hs,hp⟩)⟩

/-- Scale-uniform local distribution input, in physical relative coordinates. -/
def BVAt (K X : ℕ) : Prop := ∀ v D l h : ℕ, 0 < v → 0 < D →
    (v:ℝ) ≤ (Real.log X)^K → (D:ℝ) ≤ (X:ℝ)^(1/100:ℝ) → l ≤ h →
    (h:ℝ) ≤ (X:ℝ)*(Real.log X)^K → ∀ c : (d : ℕ) → (ZMod (v*d))ˣ,
    (∑ d ∈ Icc 1 D, |thetaIoc _ (c d) l h - ((h:ℝ)-l)/(v*d).totient|) ≤ (X:ℝ)/(Real.log X)^2

/-- Quantities given to the medium/large upper-sieve accumulation. -/
noncomputable def scale (X v : ℕ) (S : Finset ℕ) := (X:ℝ)*((v:ℝ)/v.totient)*LocalBrun6.volume (g v) S / Real.log X

def Supply (X z v : ℕ) (u a : ℤ) (S : Finset ℕ) : Prop :=
    ∃ (sig : ℤ) (B : Finset ℤ), (sig = 1 ∨ sig = -1) ∧ B ⊆ Icc (1:ℤ) X ∧
      (∀ n ∈ B, ∃ t : ℕ, t.Prime ∧ z < t ∧ (v:ℤ)*n-u = sig*(mult v u a)*t ∧ ∀p∈S, ¬n≡a [ZMOD (p:ℤ)]) ∧
      1/128 * scale X v S ≤ B.card

end Erdos970.RationalProbe
