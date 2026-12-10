import Submission.Proof.Work.CoreStar31

/-! .                                                         -/

namespace Erdos1083.CoreStar31
open Finset Module QuadraticMap PolarClaims5 CoreSetup31

/-- .                                                                         
                                                                                
                                                                                     -/
theorem star_selected_left {d k f L : ℕ} {ε : ℝ} (hk : k < d) (hf : f < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (lower : ∀ t, t < d-k → t ≤ f → f ≤ t+k → SplitClaim RealCanon (d-k) t 0 L ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : Type) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      (Q : QuadraticForm ℝ A) (K : Space A), Perp (associated Q) K K → finrank ℝ A = 2*d+2 →
      sigPos Q = d+1 → sigNeg Q = d+1 → finrank ℝ K = k → ∀ R : ℕ, 1 ≤ R →
      ∀ (X Y : Finset (Space A)), Good (RealCanon (associated Q)) d k R X →
      Good (RealCanon (associated Q)) d f R Y → ∀ S, S ⊆ ordinary (associated Q) d k f R L X Y →
      (∀ z ∈ S, K ≤ z.1 ∧ Perp (associated Q) z.1 z.1) →
        (S.card:ℝ) ≤ C₀ * price (d-k) (d-f) R ε := by
  classical
  obtain ⟨C₀,hC,bill⟩ := star_selected hk hf hL hε lower
  refine ⟨C₀,hC,?_⟩
  intro A _ _ _ Q K hK hN hp hn hr R hR X Y hX hY S hS hstar
  let T := S.image Prod.swap
  have incl : T ⊆ ordinary (associated Q) d f k R L Y X := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy,per,nx⟩ := mem_flags.mp (hS hz)
    refine mem_flags.mpr ⟨hy,hx,(perp_iff ..).mpr (fun v hv u hu =>
      (associated_isSymm ℝ Q ..).trans (per hv u hu)),?_⟩
    rintro ⟨M,hm,h1,h2,ry,rx⟩
    exact nx ⟨M,hm,h2,h1,rx,ry⟩
  have h := bill A Q K hK hN hp hn hr R hR Y X hY hX T incl (fun z hz => by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; exact hstar w hw)
  have hc : T.card = S.card := card_image_of_injective S Prod.swap_injective
  rwa [hc,price,Nat.add_comm (d-f) (d-k)] at h

/-- .                                                                              
                                                                                     -/
theorem red_bare_star {d k L : ℕ} {ε : ℝ} (hk : k < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (lower : SplitClaim RealCanon (d-k) 0 0 L ε) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (A : Type) [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
      (Q : QuadraticForm ℝ A), finrank ℝ A = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ K : Space A, finrank ℝ K = k → Perp (associated Q) K K → ∀ R : ℕ, 1 ≤ R →
      ∀ (X Y : Finset (Space A)), Good (RealCanon (associated Q)) d k R X →
      Good (RealCanon (associated Q)) d 0 R Y →
      (∀ U ∈ X, K ≤ U ∧ Perp (associated Q) U U ∧ finrank ℝ U = k+1) →
        ((ordinary (associated Q) d k 0 R L X Y).card:ℝ) ≤ C₀ * price (d-k) d R ε := by
  obtain ⟨C₀,hC,hs⟩ := star_selected_left hk (f := 0) (by omega) hL hε (fun t _ h0 _ => by
    simpa only [Nat.le_zero.mp h0] using lower)
  refine ⟨C₀,hC,?_⟩
  intro A _ _ _ Q hN hp hn K hr hK R hR X Y hX hY pages
  simpa only [Nat.sub_zero] using hs A Q K hK hN hp hn hr R hR X Y hX hY _ Subset.rfl
    (fun z hz => ⟨(pages _ (mem_flags.mp hz).1).1, (pages _ (mem_flags.mp hz).1).2.1⟩)

end Erdos1083.CoreStar31
