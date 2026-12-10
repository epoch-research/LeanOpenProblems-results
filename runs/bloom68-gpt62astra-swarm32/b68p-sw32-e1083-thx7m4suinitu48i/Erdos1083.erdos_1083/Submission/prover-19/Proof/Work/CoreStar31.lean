import Submission.Proof.Work.CoreBin31

/-!
.                                         

                                                                                  
                                                                              
                                                                                   
                                                                                    
                                                                                   
                        
-/

namespace Erdos1083.CoreStar31
open Finset QuadraticMap PolarClaims5 CoreSetup31
open Module (finrank)

/-- .                                                                                 
                                                                                  
                                                         -/
theorem star_bound {d e k L : ℕ} {ε : ℝ} (hk : k < d) (he : e < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (lower : ∀ t, t < d-k → t ≤ e → e ≤ t+k → SplitClaim RealCanon (d-k) t 0 L ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : Type) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      (Q : QuadraticForm ℝ A) (K : Space A), K ≤ H Q K → finrank ℝ A = 2*d+2 →
      sigPos Q = d+1 → sigNeg Q = d+1 → finrank ℝ K = k → ∀ R : ℕ, 1 ≤ R →
      ∀ (X Y : Finset (Space A)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d k R Y → (∀ V ∈ Y, K ≤ V ∧ Perp (associated Q) V V) →
        ((ordinary (associated Q) d e k R L X Y).card : ℝ) ≤ C₀ * price (d-e) (d-k) R ε := by
  classical
  let I := {t : Fin (d-k) // t.val ≤ e ∧ e ≤ t.val+k}
  have hb (i : I) := CoreBin31.low_price hk i.val.isLt i.property.2
    (lower i.val.val i.val.isLt i.property.1 i.property.2)
  choose C hC hem using hb
  let c := ((L*4+(2+max 2 L):ℕ):ℝ) + ∑ i:I, C i
  have hc : 0 < c := by
    dsimp only [c]
    apply add_pos_of_pos_of_nonneg
    · positivity
    · exact sum_nonneg fun i _ => (hC i).le
  refine ⟨c,hc,?_⟩
  intro A _ _ _ Q K hK hN hp hn hr R hR X Y hX hY hstar
  let E := ordinary (associated Q) d e k R L X Y
  obtain ⟨T,hTE,mask,pre⟩ := CoreMasks31.precharge Q hN hp hn he hk hR hL X Y hY E Subset.rfl
  let ord (U : Space A) := e-finrank ℝ (U ⊓ K : Space A)
  let high := T.filter fun z => z.1 ≤ K ∨ d-k ≤ ord z.1
  let bin (i : I) := T.filter fun z => ¬ z.1 ≤ K ∧ ord z.1 = i.val.val
  have props (z) (hz : z ∈ T) := mem_flags.mp (hTE hz)
  have hh (z) (hz : z ∈ T) : z.1 ≤ H Q K ∧ z.2 ≤ H Q K := by
    obtain ⟨_,hy,ox,_⟩ := props z hz
    obtain ⟨hkv,hnul⟩ := hstar z.2 hy
    exact ⟨fun u hu l hl => (associated_isSymm ℝ Q l u).trans (ox (hkv hl) u hu),
      fun v hv l hl => hnul hv l (hkv hl)⟩
  have hi := CoreHigh31.high_bill Q K hK hN hp hn hr hk he hR hX hY high
    (fun z hz => by
      obtain ⟨h1,h2,p,_⟩ := props z (mem_filter.mp hz).1
      exact mem_flags.mpr ⟨h1,h2,p⟩) (fun z hz => hh z (mem_filter.mp hz).1)
    (fun z hz => mask z (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have lo (i : I) : ((bin i).card : ℝ) ≤ C i * price (d-e) (d-k) R ε := by
    let Z := X.filter fun U => U ≤ H Q K ∧ ¬U ≤ K ∧ ord U = i.val.val
    apply hem i A Q K hK hN hp hn hr R hR Z Y (hX.mono (filter_subset ..)) hY hstar
      (fun _ hz => (mem_filter.mp hz).2) (bin i) _ (fun z hz => mask z (mem_filter.mp hz).1)
    intro z hz
    obtain ⟨hzT,hnot,ho⟩ := mem_filter.mp hz
    obtain ⟨h1,h2,p,_⟩ := props z hzT
    exact mem_flags.mpr ⟨mem_filter.mpr ⟨h1,(hh z hzT).1,hnot,ho⟩,h2,p⟩
  have cov : T ⊆ high ∪ univ.biUnion bin := by
    intro z hz
    rw [mem_union]
    by_cases h : z.1 ≤ K ∨ d-k ≤ ord z.1
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · have a : ¬ z.1 ≤ K := fun hc => h (Or.inl hc)
      have b : ord z.1 < d-k := lt_of_not_ge (fun hb => h (Or.inr hb))
      have hdim : finrank ℝ (z.1 ⊓ K : Space A) ≤ k := hr ▸ Submodule.finrank_mono inf_le_right
      let i : I := ⟨⟨ord z.1,b⟩,Nat.sub_le ..,by dsimp only [ord]; omega⟩
      exact Or.inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz,a,rfl⟩⟩)
  let power := R^((d-e)+(d-k)-1)
  have cnt : E.card ≤ (L*4+(2+max 2 L)) * power + ∑ i:I, (bin i).card := by
    have h := (card_le_card cov).trans (card_union_le ..)
    have hsum : (univ.biUnion bin).card ≤ ∑ i:I, (bin i).card := card_biUnion_le
    dsimp only [power]; rw [Nat.add_mul]
    omega
  have hrpow : (power:ℝ) ≤ price (d-e) (d-k) R ε := by
    unfold price
    dsimp only [power]
    rw [Nat.cast_pow,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR) (le_add_of_nonneg_right hε)
  have hcnt : (E.card:ℝ) ≤ ((L*4+(2+max 2 L):ℕ):ℝ)*power + ∑ i:I, ((bin i).card:ℝ) := by exact_mod_cast cnt
  calc
    _ ≤ _ := hcnt
    _ ≤ ((L*4+(2+max 2 L):ℕ):ℝ) * price (d-e) (d-k) R ε + ∑ i:I, (C i * price (d-e) (d-k) R ε) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)) (sum_le_sum fun i _ => lo i)
    _ = c * price (d-e) (d-k) R ε := by rw [←sum_mul, ←add_mul]

/-- .                                                                                 
                                                                                  
                                                                         -/
theorem star_selected {d e k L : ℕ} {ε : ℝ} (hk : k < d) (he : e < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (lower : ∀ t, t < d-k → t ≤ e → e ≤ t+k → SplitClaim RealCanon (d-k) t 0 L ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : Type) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      (Q : QuadraticForm ℝ A) (K : Space A), K ≤ H Q K → finrank ℝ A = 2*d+2 →
      sigPos Q = d+1 → sigNeg Q = d+1 → finrank ℝ K = k → ∀ R : ℕ, 1 ≤ R →
      ∀ (X Y : Finset (Space A)), Good (RealCanon (associated Q)) d e R X →
      Good (RealCanon (associated Q)) d k R Y → ∀ S, S ⊆ ordinary (associated Q) d e k R L X Y →
      (∀ z ∈ S, K ≤ z.2 ∧ Perp (associated Q) z.2 z.2) →
        (S.card:ℝ) ≤ C₀ * price (d-e) (d-k) R ε := by
  classical
  obtain ⟨C₀,hC,bill⟩ := star_bound hk he hL hε lower
  refine ⟨C₀,hC,?_⟩
  intro A _ _ _ Q K hK hN hp hn hr R hR X Y hX hY S hS hstar
  let F := S.image Prod.snd
  have hFY : F ⊆ Y := by
    rintro V hV
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hV
    exact (mem_flags.mp (hS hz)).2.1
  have starF (V) (hV : V ∈ F) : K ≤ V ∧ Perp (associated Q) V V := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hV
    exact hstar z hz
  have incl : S ⊆ ordinary (associated Q) d e k R L X F := by
    intro z hz
    obtain ⟨hx,_,hm,hnx⟩ := mem_flags.mp (hS hz)
    refine mem_flags.mpr ⟨hx,mem_image_of_mem Prod.snd hz,hm,?_⟩
    rintro ⟨M,hM,h1,h2,rx,ry⟩
    apply hnx
    refine ⟨M,hM,h1,h2,rx,?_⟩
    exact lt_of_lt_of_le ry (card_le_card (show inside F M ⊆ inside Y M from
      fun V hv => mem_inside.mpr ⟨hFY (mem_inside.mp hv).1,(mem_inside.mp hv).2⟩))
  exact (show (S.card:ℝ) ≤ ((ordinary (associated Q) d e k R L X F).card:ℝ) by exact_mod_cast card_le_card incl).trans
    (bill A Q K hK hN hp hn hr R hR X F hX (hY.mono hFY) starF)

end Erdos1083.CoreStar31
