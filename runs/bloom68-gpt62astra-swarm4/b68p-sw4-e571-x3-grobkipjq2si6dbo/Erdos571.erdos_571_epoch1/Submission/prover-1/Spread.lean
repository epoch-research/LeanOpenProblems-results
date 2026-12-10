import Submission.SpreadFiber
/-! The spread case of the two-short-hub transformation (no long hub arms). -/
namespace Erdos571.Spread
open Heavy Template Function Finset
open scoped Classical
/-- If all short path lengths are globally light up to negligible exceptions, some two-hub
projection into a host of degree between `d` and `K*d` supplies many disjoint route interiors. -/
theorem spread_main (h K : ℕ) : ∃ L d₀ : ℕ, ∀ B : ℕ, ∃ Aconst : ℕ,
    ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → (∀ w, d ≤ G.degree w) → (∀ w, G.degree w ≤ K*d) →
      Heavy.LightFamilies G (h+1) (K*d) B L →
      ∃ (A I : Type) (_ : Fintype A) (_ : Fintype I) (P : Template.Model A I),
        Fintype.card A ≤ 2*K*d ∧ d^(h+3) ≤ Aconst * Fintype.card W * Fintype.card I ∧
        Nonempty (P.Bundle G h) := by
  classical
  refine ⟨lossFactor (h+3) K, 2*(h+3), fun B ↦ ⟨2^(h+4)*(h+4)^(h+4)*(B+h*B^2),?_⟩⟩
  intro W _ _ G _ d hd hmin hmax lh
  obtain ⟨light,hfiber,hnum⟩ := count_good hmin hmax hd lh
  let good := goodPaths G (h+3) (h+1) light
  let N := Fintype.card W
  have hg : N * d^(h+3) ≤ 2^(h+4)*good.card := hnum
  have good_info (p) (hp : p ∈ good) : (Follows G p ∧ Injective p) ∧ AllLight p (h+1) light :=
    ⟨mem_paths.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  obtain ⟨c,hc⟩ := choose_role_colors good (fun p hp ↦ (good_info p hp).1.2)
  let colored := good.filter fun p ↦ ∀ i, c (p i) = i
  have hgc : good.card ≤ (h+4)^(h+4)*colored.card := by
    dsimp only [colored]; simp only [Fintype.card_fin] at hc
    convert hc using 2; apply congrArg card; ext p; simp only [mem_filter]
  let ends (p : Seq W (h+3)) := (p 0, p (last h))
  obtain ⟨⟨x,y⟩,hxy⟩ := max_fiber colored ends
  let S := colored.filter fun p ↦ ends p = (x,y)
  have hcs : colored.card ≤ (N*N)*S.card := by
    dsimp only [S,N]; simp only [Fintype.card_prod] at hxy
    convert hxy using 2; apply congrArg card; ext p; simp only [mem_filter]
  have sf (p) (hp : p ∈ S) : p 0 = x ∧ p (last h) = y ∧ p ∈ colored := by
    rcases mem_filter.mp hp with ⟨h₁,h₂⟩; exact ⟨congrArg Prod.fst h₂, congrArg Prod.snd h₂, h₁⟩
  obtain ⟨T,hTS,hm,he,hthin⟩ := thin_interior hfiber S (fun p hp ↦
    ⟨(sf p hp).1,(sf p hp).2.1,(good_info _ (mem_filter.mp (sf p hp).2.2).1).2⟩)
  have hbound : N * d^(h+3) ≤ 2^(h+4)*((h+4)^(h+4)*((N*N)*((B+h*B^2)*T.card))) := by
    calc _ ≤ _ := hg
         _ ≤ _ := Nat.mul_le_mul_left _ hgc
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcs)
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hthin))
  have hN : 0 < N := Fintype.card_pos
  have hn : d^(h+3) ≤ 2^(h+4)*(h+4)^(h+4)*(B+h*B^2)*N*T.card := by
    apply Nat.le_of_mul_le_mul_left _ hN; convert hbound using 1 <;> ring
  have hT : 0 < T.card := by
    by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hn
    have : 0 < d := by omega
    have := pow_pos this (h+3); omega
  obtain ⟨p₀,h₀⟩ := card_pos.mp hT
  have XY (p) (hp : p ∈ T) : p 0 = x ∧ p (last h) = y := ⟨(sf p (hTS hp)).1,(sf p (hTS hp)).2.1⟩
  have col (p) (hp : p ∈ T) : ∀ i, c (p i) = i := (mem_filter.mp (sf p (hTS hp)).2.2).2
  have fol (p) (hp : p ∈ T) : Follows G p := (good_info _ (mem_filter.mp (sf p (hTS hp)).2.2).1).1.1
  obtain ⟨A,I,fA,fI,P,hV,hI,HB⟩ := make_bundle x y c
    (by rw [← (XY _ h₀).1]; exact col _ h₀ _) (by rw [← (XY _ h₀).2]; exact col _ h₀ _)
    T XY col fol hm he hmax
  exact ⟨A,I,fA,fI,P,by simpa [mul_assoc] using hV,by rwa [hI],HB⟩
end Erdos571.Spread
