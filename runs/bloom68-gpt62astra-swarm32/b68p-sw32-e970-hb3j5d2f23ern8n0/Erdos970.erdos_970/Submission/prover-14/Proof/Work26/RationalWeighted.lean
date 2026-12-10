import Submission.Proof.Work26.RationalProbe
/-! # Transporting a mean theorem on prime classes to the sparse-off prime sieve -/
namespace Erdos970.RationalProbe
open Finset

noncomputable def wSite (v : ℕ) (u b n : ℤ) : ℝ := Real.log (((v:ℤ)*n-u)/b).toNat
noncomputable def pSites (v : ℕ) (u b : ℤ) (X l h : ℕ) :=
  sites ((Ioc l h).filter Nat.Prime) (Icc (1:ℤ) X) v u b
noncomputable def thetaIoc (n : ℕ) (c : (ZMod n)ˣ) (l h : ℕ) : ℝ :=
  ∑ t ∈ (Ioc l h).filter (fun (t : ℕ) => (t : ZMod n) = c), if t.Prime then Real.log t else 0

theorem coe_unit_of_isCoprime {n : ℕ} {c : ℤ} (hc : IsCoprime c (n:ℤ)) :
    ∃ z : (ZMod n)ˣ, (z : ZMod n) = (c:ZMod n) := by
  obtain ⟨f,g,he⟩ := hc
  have h : ((f:ZMod n)*c)=1 := by
    have h := congrArg (Int.castRingHom (ZMod n)) he
    simpa using h
  exact ⟨⟨c,f,by simpa [mul_comm] using h,h⟩,rfl⟩

/-- The physical sieve counts can be read as prime log sums in reduced classes. -/
theorem weighted_class (u b a : ℤ) (v X l h : ℕ) (T : Finset ℕ)
    (hv : 0 < v) (hb' : b ≠ 0) (hu : IsCoprime u (v:ℤ)) (hb : IsCoprime b ((v:ℤ)*(modulus T:ℕ)))
    (hp : ∀ p ∈ T, p.Prime) (hoff : ∀ p ∈ T, ¬ (p:ℤ) ∣ (v:ℤ)*a-u)
    (hwin : ∀ t ∈ Ioc l h, (v:ℤ)-u ≤ b*t ∧ b*t ≤ (v:ℤ)*X-u) :
    ∃ z : (ZMod (v*modulus T))ˣ,
      (∑ n ∈ (pSites v u b X l h).filter (onRow a T), wSite v u b n) = thetaIoc _ z l h := by
  classical
  obtain ⟨c,hc,hh⟩ := exists_probe_class u b a 1 X v T hv hu hb hp hoff
  obtain ⟨z,hz⟩ := coe_unit_of_isCoprime (n := v * modulus T) (by simpa using hc)
  refine ⟨z,?_⟩
  let Z := v * modulus T
  have heq (t : ℕ) : (t:ZMod Z) = z ↔ (t:ℤ) ≡ c [ZMOD (v:ℤ)*(modulus T:ℕ)] := by
    rw [hz]; simpa [Z] using ZMod.intCast_eq_intCast_iff (t:ℤ) c Z
  have hθ : thetaIoc _ z l h =
      ∑ t ∈ (Ioc l h).filter (fun (t : ℕ) => t.Prime ∧ (t:ZMod Z)=z), Real.log t := by
    unfold thetaIoc; rw [sum_filter,sum_filter]; apply sum_congr rfl; intro t _
    by_cases h₁ : t.Prime <;> by_cases h₂ : (t:ZMod (v * modulus T)) = z <;> simp [Z,h₁,h₂]
  rw [hθ]; symm
  let idx (t : ℕ) := (u+b*(t:ℤ))/(v:ℤ)
  have hvz : (v:ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have id_eq (t : ℕ) {n : ℤ} (he : (v:ℤ)*n-u=b*t) : idx t = n := by
    unfold idx; rw [show u+b*t = (v:ℤ)*n by linarith, Int.mul_ediv_cancel_left n hvz]
  have hits (t : ℕ) (ht : t ∈ Ioc l h) (hZ : (t : ZMod Z)=z) : ∃ n ∈ Icc (1:ℤ) X,
      (v:ℤ)*n-u=b*t ∧ n ≡ a [ZMOD (modulus T:ℕ)] :=
    (hh t).1 ⟨by simpa using hwin t ht, (heq _).1 hZ⟩
  apply sum_bij (fun t _ => idx t)
  · intro t ht
    obtain ⟨hU,hp',hr⟩ := mem_filter.mp ht
    obtain ⟨n,hn,he,hm⟩ := hits t hU hr
    rw [id_eq t he]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn,t,mem_filter.mpr ⟨hU,hp'⟩,he⟩,(modEq_modulus hp n a).mp hm⟩
  · intro t ht s hs he
    obtain ⟨n,_,htn,_⟩ := hits t (mem_filter.mp ht).1 (mem_filter.mp ht).2.2
    obtain ⟨n',_,hsn,_⟩ := hits s (mem_filter.mp hs).1 (mem_filter.mp hs).2.2
    rw [id_eq t htn,id_eq s hsn] at he
    rw [he] at htn
    exact_mod_cast (mul_left_cancel₀ hb' (htn.symm.trans hsn))
  · intro n hn
    obtain ⟨hn,hm⟩ := mem_filter.mp hn
    obtain ⟨hn',t,ht,he⟩ := mem_filter.mp hn
    obtain ⟨htu,hp'⟩ := mem_filter.mp ht
    exact ⟨t,mem_filter.mpr ⟨htu,hp',(heq _).2 ((hh t).2 ⟨n,hn',he,(modEq_modulus hp n a).mpr hm⟩).2⟩,id_eq t he⟩
  · intro t ht
    obtain ⟨n,_,he,_⟩ := hits t (mem_filter.mp ht).1 (mem_filter.mp ht).2.2
    rw [id_eq t he,wSite,he,Int.mul_ediv_cancel_left _ hb']; simp

/-- Local normalized error of any actual squarefree class on the prime probes. -/
noncomputable def rowError (u b a : ℤ) (v X l h : ℕ) (T : Finset ℕ) :=
   (∑ n ∈ (pSites v u b X l h).filter (onRow a T), wSite v u b n) -
     (((h:ℝ)-l) / v.totient) * ∏ p ∈ T, g v p

/-- Summing exact physical discrepancies over ANY selected family, projected to distinct
natural squarefree moduli in the ordinary BV bound. -/
theorem sum_rowError_le (u b a : ℤ) (v X l h D : ℕ) (C : Finset (Finset ℕ))
    (hv : 0 < v) (hb' : b ≠ 0) (hu : IsCoprime u (v:ℤ))
    (hT : ∀ T ∈ C, modulus T ≤ D ∧ IsCoprime b ((v:ℤ)*(modulus T:ℕ)) ∧
      ∀ p ∈ T, p.Prime ∧ ¬ (p:ℤ) ∣ (v:ℤ)*a-u)
    (hwin : ∀ t ∈ Ioc l h, (v:ℤ)-u ≤ b*t ∧ b*t ≤ (v:ℤ)*X-u)
    (E : ℝ) (hbv : ∀ z : (d : ℕ) → (ZMod (v*d))ˣ,
      (∑ d ∈ Icc 1 D, |thetaIoc _ (z d) l h - ((h:ℝ)-l)/(v*d).totient|) ≤ E) :
    ∑ T ∈ C, |rowError u b a v X l h T| ≤ E := by
  classical
  let repr (d : ℕ) : Finset ℕ := d.primeFactors
  have hr (T : Finset ℕ) (ht : T ∈ C) : repr (modulus T) = T :=
    Nat.primeFactors_prod fun p hp => ((hT T ht).2.2 p hp).1
  have hc (d : ℕ) (hd : d ∈ C.image modulus) : ∃ z : (ZMod (v*d))ˣ,
     rowError u b a v X l h (repr d) = thetaIoc _ z l h - ((h:ℝ)-l)/(v*d).totient := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    have hp (p : ℕ) (h : p ∈ T) := ((hT T ht).2.2 p h).1
    have hf (p : ℕ) (h : p ∈ T) := ((hT T ht).2.2 p h).2
    obtain ⟨z,hz⟩ := weighted_class u b a v X l h T hv hb' hu (hT T ht).2.1 hp hf hwin
    have hvφ : (v.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hv).ne'
    refine ⟨z,?_⟩
    rw [hr T ht,rowError,hz,←totient_ratio v hv T hp]
    field_simp
  let z (d : ℕ) : (ZMod (v*d))ˣ := if hd : d ∈ C.image modulus then (hc d hd).choose else 1
  have hz (T : Finset ℕ) (ht : T ∈ C) : rowError u b a v X l h T =
      thetaIoc _ (z (modulus T)) l h - ((h:ℝ)-l)/(v*modulus T).totient := by
    have hm := Finset.mem_image_of_mem modulus ht
    simpa only [z,dif_pos hm,hr T ht] using (hc (modulus T) hm).choose_spec
  have hinj : Set.InjOn modulus (C : Set (Finset ℕ)) := fun A h B h' he =>
    hr A h ▸ hr B h' ▸ congrArg repr he
  calc _ = ∑ T ∈ C, |thetaIoc _ (z (modulus T)) l h - ((h:ℝ)-l)/(v*modulus T).totient| :=
             sum_congr rfl fun T ht => congrArg abs (hz T ht)
       _ = ∑ d ∈ C.image modulus, |thetaIoc _ (z d) l h - ((h:ℝ)-l)/(v*d).totient| := (sum_image (s := C) (g := modulus) (f := fun d : ℕ => |thetaIoc _ (z d) l h - ((h:ℝ)-l)/(v*d).totient|) hinj).symm
       _ ≤ ∑ d ∈ Icc 1 D, |thetaIoc _ (z d) l h - ((h:ℝ)-l)/(v*d).totient| :=
             sum_le_sum_of_subset_of_nonneg (fun d hd ↦ by
               obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
               exact mem_Icc.mpr ⟨modulus_pos (fun p h ↦ ((hT _ ht).2.2 p h).1),(hT _ ht).1⟩)
               (fun _ _ _ ↦ abs_nonneg _)
       _ ≤ _ := hbv z

end Erdos970.RationalProbe
