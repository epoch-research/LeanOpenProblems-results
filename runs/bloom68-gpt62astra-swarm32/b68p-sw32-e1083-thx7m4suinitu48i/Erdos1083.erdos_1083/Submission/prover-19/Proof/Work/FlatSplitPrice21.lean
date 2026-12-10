import Submission.Proof.Work.FlatMaskPrice21
import Submission.Proof.Work.PolarCanonical5

/-! .                                                                  

                                                                              
                                                                               
                                                                           
                                                                               
-/
noncomputable section
namespace Erdos1083.FlatSplitPrice21
open Module (finrank)
open Finset PolarClaims5 FlatCorePackages21 FlatMaskPrice21 QuadraticMap
open scoped Classical

/-- .                                                         -/
abbrev SelectedStar (d e f L : ℕ) (ε C : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (K : Space V), let B := (associated Q : LinearMap.BilinForm ℝ V)
    Perp B K K → finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 → finrank ℝ K = f →
    ∀ R : ℕ, 1 ≤ R → ∀ X Y : Finset (Space V),
      Good (RealCanon B) d e R X → Good (RealCanon B) d f R Y →
      ∀ Z : Finset (Space V × Space V), Z ⊆ ordinary B d e f R L X Y →
      (∀ z ∈ Z, K ≤ z.2 ∧ Perp B z.2 z.2) → (Z.card:ℝ) ≤ C * price (d-e) (d-f) R ε

/-- .                                                                          
                                                                          -/
theorem split_flat_blue {d e f L h D F : ℕ} {ε : ℝ} (hf : f < d) (hε : 0 ≤ ε)
    (single : ∃ C, 0 < C ∧ SelectedStar d e f L ε C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), let B := (associated Q : LinearMap.BilinForm ℝ V)
      finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (R : ℕ), 1 ≤ R → ∀ X Y : Finset (Space V),
      Good (RealCanon B) d e R X → Good (RealCanon B) d f R Y →
      ∀ Xc ⊆ X, ∀ Yc ⊆ Y, ∀ (σ : Type) [Fintype σ] (g : Scene D F h f Xc Yc σ)
      (Z : Finset (Space V × Space V)), Z ⊆ Xc ×ˢ Yc → Z ⊆ ordinary B d e f R L X Y →
      (∀ a : Xc, ∀ i : Yc, (a.val,i.val) ∈ Z → g.x a ∈ flat g.A i.val) →
      (Z.card:ℝ) ≤ C * price (d-e) (d-f) R ε := by
  obtain ⟨c,hc,run⟩ := single
  refine ⟨D + (packageBound h f F : ℝ)*c + 1, by positivity, ?_⟩
  intro V _ _ _ Q B dim hp hn R hR X Y hX hY Xc hxc Yc hyc σ _ g Z hsub ho hit
  have p0 := Real.rpow_nonneg (Nat.cast_nonneg R) (((d-e+(d-f)-1:ℕ):ℝ)+ε)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) p0)
  apply g.price Z hsub hit hc.le p0 (size_le_price (Nat.sub_pos_of_lt hf) hR hε ((card_le_card hxc).trans hX.size))
  have null (U) (hU : U ∈ Yc) : Perp B U U := by
    obtain h | h := hY.mem_carrier U (hyc hU)
    · exact (perp_iff B U U).mpr h.1
    · have h1 : finrank ℝ U = f+1 := g.rankY ⟨U,hU⟩
      have h2 := h.2
      omega
  rintro K hK ⟨U,hU,hle⟩
  have hKK : Perp B K K := (perp_iff B K K).mpr <| fun x hx y hy ↦
    (perp_iff B U U).mp (null U hU) x (hle hx) y (hle hy)
  apply run V Q K hKK dim hp hn hK R hR X Y hX hY (through Z K) (Subset.trans (filter_subset ..) ho)
  intro z hz
  exact ⟨(mem_through.mp hz).2, null z.2 (mem_product.mp (hsub (mem_through.mp hz).1)).2⟩

/-- .                                                                         
                                 -/
theorem swap_mem_ordinary {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hs : B.IsSymm) {d e f R L : ℕ} {X Y : Finset (Space V)}
    {z : Space V × Space V} : z.swap ∈ ordinary B d f e R L Y X ↔ z ∈ ordinary B d e f R L X Y := by
  have perp {U S : Space V} : Perp B S U → Perp B U S := fun h ↦
    (perp_iff B U S).mpr fun u hu s hs' ↦ (hs.eq u s).trans ((perp_iff B S U).mp h s hs' u hu)
  have exc {d e f R L : ℕ} {X Y : Finset (Space V)} {U S : Space V} :
      Exempt B d e f R L X Y U S → Exempt B d f e R L Y X S U := by
    rintro ⟨M,hm,h1,h2,h3,h4⟩
    exact ⟨M,hm,h2,h1,h4,h3⟩
  simp only [ordinary, mem_flags, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun ⟨hy,hx,h,n⟩ ↦ ⟨hx,hy,perp h, fun q ↦ n (exc q)⟩,
    fun ⟨hx,hy,h,n⟩ ↦ ⟨hy,hx,perp h, fun q ↦ n (exc q)⟩⟩

/-- .                                                                          
                                                              -/
theorem split_flat_red {d e f L h D F : ℕ} {ε : ℝ} (he : e < d) (hε : 0 ≤ ε)
    (single : ∃ C, 0 < C ∧ SelectedStar d f e L ε C) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Q : QuadraticForm ℝ V), let B := (associated Q : LinearMap.BilinForm ℝ V)
      finrank ℝ V = 2*d+2 → sigPos Q = d+1 → sigNeg Q = d+1 →
      ∀ (R : ℕ), 1 ≤ R → ∀ X Y : Finset (Space V),
      Good (RealCanon B) d e R X → Good (RealCanon B) d f R Y →
      ∀ Xc ⊆ X, ∀ Yc ⊆ Y, ∀ (σ : Type) [Fintype σ] (g : Scene D F h e Yc Xc σ)
      (Z : Finset (Space V × Space V)), Z ⊆ Xc ×ˢ Yc → Z ⊆ ordinary B d e f R L X Y →
      (∀ a : Yc, ∀ i : Xc, (i.val,a.val) ∈ Z → g.x a ∈ flat g.A i.val) →
      (Z.card:ℝ) ≤ C * price (d-e) (d-f) R ε := by
  obtain ⟨C,hC,run⟩ := split_flat_blue (h:=h) (D:=D) (F:=F) he hε single
  refine ⟨C,hC,?_⟩
  intro V _ _ _ Q B dim hp hn R hR X Y hX hY Xc hxc Yc hyc σ _ g Z hsub ho hit
  let Z' := Z.map (Equiv.prodComm _ _).toEmbedding
  have mem {z : Space V × Space V} : z ∈ Z' ↔ z.swap ∈ Z := by
    obtain ⟨u,v⟩ := z
    simp [Z']
  have sub : Z' ⊆ Yc ×ˢ Xc := fun _ h ↦ mem_product.mpr
    ⟨(mem_product.mp (hsub (mem.mp h))).2,(mem_product.mp (hsub (mem.mp h))).1⟩
  have hsw : Z' ⊆ ordinary B d f e R L Y X := fun z h ↦
    (swap_mem_ordinary ⟨associated_isSymm ℝ Q⟩).mp (ho (mem.mp h))
  have bill := run V Q dim hp hn R hR Y X hY hX Yc hyc Xc hxc σ g Z' sub hsw
    (fun a i hz ↦ hit a i (mem.mp hz))
  simpa only [Z', card_map, price, Nat.add_comm (d-f) (d-e)] using bill

end Erdos1083.FlatSplitPrice21
