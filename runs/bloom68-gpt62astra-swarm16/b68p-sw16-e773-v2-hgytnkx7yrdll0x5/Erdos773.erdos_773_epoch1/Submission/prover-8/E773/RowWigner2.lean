import Submission.E773.ReciprocalRowsFinish
import Submission.E773.PhysicalRows

/-!
# From reciprocal readings to Wigner peaks on exact affine lines

`of_wigner_line` refines the common intercept at scale `1/N` *before* transferring any
height. Its last thin-out is only polynomial in the inverse signal-to-mass ratio, not
in `N`. The wave (including its parity or sign selection) is unchanged throughout.
-/
noncomputable section
namespace E773.RowWigner2
open Finset E773.Reciprocal E773.ReciprocalRows E773.ReciprocalRowsGrid
  E773.ReciprocalRowsFinish

/-- The translated increment has normalized ℓ¹ mass at most the normalized ℓ² mass
of the original, zero-extended wave, for all signed shifts and all finite supports. -/
theorem increment_mass_le (B : Finset ℤ) (a : Wave) (ha : ∀ z ∉ B, a z = 0)
    (h : ℤ) {N : ℝ} (hN : 0 < N) :
    (∑ z ∈ B, ‖increment a h z‖)/N ≤ (∑ z ∈ B, ‖a z‖^2)/N := by
  classical
  let F (z : ℤ) := ‖a z‖^2
  let U := B.image (·+h)
  have hmap : ∑ z ∈ B, F (z+h) = ∑ z ∈ U, F z :=
    (sum_image (fun _ _ _ _ e => add_right_cancel e)).symm
  have hinter : ∑ z ∈ U ∩ B, F z = ∑ z ∈ U, F z := by
    apply sum_subset inter_subset_left
    intro z hz hz'
    have hzb : z ∉ B := fun h₀ => hz' (mem_inter.mpr ⟨hz,h₀⟩)
    simp [F,ha z hzb]
  have hshift : ∑ z ∈ B, F (z+h) ≤ ∑ z ∈ B, F z := by
    rw [hmap,←hinter]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
  have h₂ (z : ℤ) : 2*‖increment a h z‖ ≤ F (z+h)+F z := by
    simp only [increment,norm_mul,Complex.norm_conj,F]
    nlinarith [sq_nonneg (‖a (z+h)‖-‖a z‖)]
  have hs := sum_le_sum (s:=B) (fun z _ => h₂ z)
  rw [←mul_sum,sum_add_distrib] at hs
  apply (div_le_div_iff_of_pos_right hN).mpr
  change _ ≤ ∑ z ∈ B, F z
  linarith only [hs,hshift]

/-- The fine frequency tolerance used for transfer, expressed in inverse mesh units `D`. -/
def mesh (N D : ℕ) : ℝ := 1 / ((N:ℝ)*D)

/-- Both original and on-line peaks, with a common fine frequency tolerance. -/
def Hit (B : Finset ℤ) (N : ℕ) (a : Wave) (x : ℤ) (s : ℤ → ℝ)
    (θ b η δ : ℝ) (m : ℤ) : Prop :=
  AlmostInt δ (s m-((m:ℝ)*θ+b)) ∧ η ≤ ‖wigner B N a (m*x) (s m)‖ ∧
    η/2 ≤ ‖wigner B N a (m*x) ((m:ℝ)*θ+b)‖

/-- Bin the actual signed, lifted offset on the interval `[-1/N,1/N]`, not the
unbounded frequency nor just its sign. A single common bin shifts `b` for the whole set. -/
theorem refine_intercept (A : Finset ℤ) (s : ℤ → ℝ) (θ b : ℝ) (N D : ℕ)
    (hN : 0<N) (hD : 0<D) (hA : A.Nonempty)
    (hnear : ∀ m∈A, AlmostInt (1/(N:ℝ)) (s m-(m:ℝ)*θ-b)) :
    ∃ b' : ℝ, ∃ L ⊆ A, A.card ≤ gridCost 1 D * L.card ∧
      ∀ m∈L, AlmostInt (mesh N D) (s m-((m:ℝ)*θ+b')) := by
  classical
  let δ := mesh N D
  let tags := rationalGrid 1 D δ
  have hδ : 0<δ := by dsimp [δ,mesh]; positivity
  have he : (D:ℝ)*δ = 1/(N:ℝ) := by dsimp [δ,mesh]; field_simp
  have hcovers : ∀ m∈A, ∃ c∈tags, AlmostInt δ (s m-(m:ℝ)*θ-b-c) := by
    intro m hm
    apply rationalGrid_cover (d:=1) (by decide) (by decide) hδ
    simpa only [Nat.cast_one,one_mul,he] using hnear m hm
  choose! c hc using hcovers
  let F (k : ℝ) := A.filter (fun m => c m=k)
  obtain ⟨m₀,hm₀⟩ := hA
  obtain ⟨k,_,hmax⟩ := tags.exists_max_image (fun j => (F j).card) ⟨c m₀,(hc m₀ hm₀).1⟩
  have hcard := card_le_mul_card_image_of_maps_to (fun m hm => (hc m hm).1)
    (F k).card hmax
  refine ⟨b+k,F k,filter_subset _ _,?_,?_⟩
  · calc A.card ≤ (F k).card*tags.card := hcard
         _ ≤ (F k).card*gridCost 1 D := Nat.mul_le_mul_left _ (card_rationalGrid_le ..)
         _ = _ := Nat.mul_comm ..
  · intro m hm
    obtain ⟨ha,heq⟩ := mem_filter.mp hm
    have h := (hc m ha).2
    rwa [heq,sub_sub,sub_sub] at h

/-- Pointwise transfer only at fine mesh, using the *mass* of the wave, not any
assumption that its increment has small squared energy at the row shift. -/
theorem transfer (B : Finset ℤ) (a : Wave) (N D : ℕ) (h : ℤ) (u v C η : ℝ)
    (hN : 0<N) (hD : 0<D) (hB : B ⊆ Icc (-(N:ℤ)) (N:ℤ))
    (ha : ∀ z ∉ B, a z=0) (hmass : (∑ z ∈ B, ‖a z‖^2)/(N:ℝ) ≤ C)
    (hmesh : 16*C ≤ η*D) (hne : AlmostInt (mesh N D) (u-v))
    (hh : η ≤ ‖wigner B N a h u‖) : η/2 ≤ ‖wigner B N a h v‖ := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hd : (0:ℝ)<D := by exact_mod_cast hD
  have hbox (z : ℤ) (hz : z ∈ B) : |(z:ℝ)| ≤ N := by
    exact_mod_cast abs_le.mpr (mem_Icc.mp (hB hz))
  have hi := (increment_mass_le B a ha h hn).trans hmass
  have hdif : ‖wigner B N a h u - wigner B N a h v‖ ≤ η/2 := calc
    _ ≤ _ := wigner_modulus B N N a h hn hn.le hbox hne
    _ ≤ (2*4*(N:ℝ))*(mesh N D)*C := by
      have hδ : 0 ≤ mesh N D := by unfold mesh; positivity
      gcongr
      exact Real.pi_lt_four.le
    _ = 8*C/D := by unfold mesh; field_simp; ring
    _ ≤ _ := (div_le_iff₀ hd).mpr (by linarith)
  linarith only [hh,hdif,norm_sub_norm_le (wigner B N a h u) (wigner B N a h v)]

/-- Uniform refinement loss for the row population. -/
def lineCost (P G T Q W D : ℕ) : ℕ :=
  8*P*interceptCost P (listCost G T) Q W*gridCost 1 D

lemma lineCost_mono {P G T Q Q₀ W W₀ D : ℕ} (hq : Q≤Q₀) (hw : W≤W₀) :
    lineCost P G T Q W D ≤ lineCost P G T Q₀ W₀ D := by
  unfold lineCost interceptCost gridCost errorCost
  gcongr

/-- Actual one-row line from `of_wigner`: input is the explicit capacity inequality,
not any affine placement, collinearity or high-frequency bin callback. -/
theorem of_wigner_line (B M : Finset ℤ) (a : Wave) (x : ℤ) (s : ℤ → ℝ)
    (N Y P Q W G T D : ℕ) (C η θ β : ℝ) (hN : 0<N) (hY : 0<Y) (hP : 0<P)
    (hQ : 0<Q) (hT : 0<T) (hD : 0<D) (hC : 0<C) (hη : 0≤η)
    (htest : 1/(T:ℝ) ≤ η^2/(2*C)) (hmesh : 16*C ≤ η*D)
    (hB : B ⊆ Icc (-(N:ℤ)) (N:ℤ)) (ha : ∀ z ∉ B, a z = 0)
    (hmass : (∑ z ∈ B, ‖a z‖^2)/(N:ℝ) ≤ C) (hM : M ⊆ Icc (0:ℤ) (Y:ℤ))
    (hh : ∀ m∈M, η ≤ ‖wigner B N a (m*x) (s m)‖)
    (hrow : ∀ m∈M, AlmostInt ((W:ℝ)*Y/N) ((Q:ℝ)*m*(s m-(m:ℝ)*θ)-β))
    (hroom : (Y:ℝ)^2+(P:ℝ)*(excluded B N a M x G).card ≤
      (P:ℝ)*(η^2*(M.card:ℝ)^2/(2*C^2)))
    (hlarge : 8*richInv P (listCost G T) ≤ Y)
    (hnoise : 1024*(richInv P (listCost G T))^3*(2*W+Q)*Y^4 ≤ N) :
    ∃ b : ℝ, ∃ L ⊆ M, Y < lineCost P G T Q W D * L.card ∧
      ∀ m∈L, Hit B N a x s θ b η (mesh N D) m := by
  obtain ⟨b,A,hAM,hAc,hAn⟩ := of_wigner B M a x s N Y P Q W G T C η θ β hN hY hP
    hQ hT hC hη htest hB ha hmass hM hh hrow hroom hlarge hnoise
  obtain ⟨v,L,hLA,hLc,hLn⟩ := refine_intercept A s θ b N D hN hD
    (card_pos.mp (Nat.zero_lt_of_lt hAc)) (fun m hm => (hAn m hm).1)
  let V := 8*P*interceptCost P (listCost G T) Q W
  have hV : 0<V := by
    dsimp [V,interceptCost,gridCost,denCost,richInv,listCost]; positivity
  change Y / V < A.card at hAc
  refine ⟨v,L,hLA.trans hAM,?_,?_⟩
  · calc Y < A.card*V := (Nat.div_lt_iff_lt_mul hV).mp hAc
         _ ≤ (gridCost 1 D*L.card)*V := Nat.mul_le_mul_right _ hLc
         _ = lineCost P G T Q W D * L.card := by change _ = V*_*_; ac_rfl
  · intro m hm
    have hh' := (hAn m (hLA hm)).2
    exact ⟨hLn m hm,hh',transfer B a N D _ _ _ C η hN hD hB ha hmass hmesh (hLn m hm) hh'⟩

/-- In particular the representative `r`, hence the original slope, wave and set of
indices, are chosen *once* for each `x`, outside the universal quantifier over `m`. -/
def Lines {ι : Type*} (B : Finset ℤ) (N Y H D : ℕ) (a : Wave) (S : Finset ι)
    (xof : ι → ℤ) (M : ι → Finset ℤ) (s : ι → ℤ → ℝ) (θ : ι → ℝ)
    (η : ℝ) (X : Finset ℤ) : Prop :=
  ∀ x∈X, ∃ r∈S, xof r=x ∧ ∃ b : ℝ, ∃ L ⊆ M r, Y < H*L.card ∧
    ∀ m∈L, Hit B N a x (s r) (θ r) b η (mesh N D) m

/-- Generic labeled version for selected indices with row room; labels need not be
products or be unique. Only the common bounds, not the per-row parameters, enter the loss. -/
theorem selected_lines {ι : Type*} (B X : Finset ℤ) (a : Wave) (S : Finset ι)
    (xof : ι → ℤ) (M : ι → Finset ℤ) (s : ι → ℤ → ℝ) (θ β : ι → ℝ) (Q W : ι → ℕ)
    (N Y P Q₀ W₀ G T D : ℕ) (C η : ℝ) (hN : 0<N) (hY : 0<Y) (hP : 0<P)
    (hT : 0<T) (hD : 0<D) (hC : 0<C) (hη : 0≤η)
    (htest : 1/(T:ℝ) ≤ η^2/(2*C)) (hmesh : 16*C ≤ η*D)
    (hB : B ⊆ Icc (-(N:ℤ)) (N:ℤ)) (ha : ∀ z ∉ B, a z = 0)
    (hmass : (∑ z ∈ B, ‖a z‖^2)/(N:ℝ) ≤ C)
    (hQ : ∀ r∈S, 0<Q r ∧ Q r≤Q₀) (hW : ∀ r∈S, W r≤W₀)
    (hM : ∀ r∈S, M r ⊆ Icc (0:ℤ) (Y:ℤ))
    (hh : ∀ r∈S, ∀ m∈M r, η ≤ ‖wigner B N a (m*xof r) (s r m)‖)
    (hrow : ∀ r∈S, ∀ m∈M r,
      AlmostInt ((W r:ℝ)*Y/N) ((Q r:ℝ)*m*(s r m-(m:ℝ)*θ r)-β r))
    (hlarge : 8*richInv P (listCost G T) ≤ Y)
    (hnoise : 1024*(richInv P (listCost G T))^3*(2*W₀+Q₀)*Y^4 ≤ N)
    (hrooms : ∀ x∈X, ∃ r∈S, xof r=x ∧ (Y:ℝ)^2+(P:ℝ)*(excluded B N a (M r) (xof r) G).card ≤
      (P:ℝ)*(η^2*((M r).card:ℝ)^2/(2*C^2))) :
    Lines B N Y (lineCost P G T Q₀ W₀ D) D a S xof M s θ η X := by
  intro x hx
  obtain ⟨r,hr,rfl,hl⟩ := hrooms x hx
  have hq := hQ r hr
  have hw := hW r hr
  have hno : 1024*(richInv P (listCost G T))^3*(2*W r+Q r)*Y^4 ≤ N :=
    le_trans (b:=1024*(richInv P (listCost G T))^3*(2*W₀+Q₀)*Y^4) (by gcongr; omega) hnoise
  obtain ⟨b,L,hLM,hLc,hhit⟩ := of_wigner_line B (M r) a (xof r) (s r) N Y P (Q r) (W r)
    G T D C η (θ r) (β r) hN hY hP hq.1 hT hD hC hη htest hmesh hB ha hmass
    (hM r hr) (hh r hr) (hrow r hr) hl hlarge hno
  exact ⟨r,hr,rfl,b,L,hLM,hLc.trans_le (Nat.mul_le_mul_right _ (lineCost_mono hq.2 hw)),hhit⟩

/-- Deterministic polynomial fine-mesh parameter when `C≤K` and `1≤η*K`. -/
def bins (K : ℕ) : ℕ := 16*K^2

theorem bins_ok {K : ℕ} {C η : ℝ} (hc : C ≤ K) (hη : 1 ≤ η*K) :
    16*C ≤ η*(bins K:ℝ) := by
  calc 16*C ≤ 16*(K:ℝ) := by gcongr
       _ ≤ 16*(K:ℝ)*(η*K) := le_mul_of_one_le_right (by positivity) hη
       _ = _ := by unfold bins; push_cast; ring


/-- A convenient all-integer choice for the pair-height test in `of_wigner`. -/
theorem test_ok {K T : ℕ} {C η : ℝ} (hK : 0<K) (hC : 0<C) (hc : C≤K)
    (hη : 1≤η*K) (hT : 2*K^3≤T) : 1/(T:ℝ) ≤ η^2/(2*C) := by
  have ht : 0<T := lt_of_lt_of_le (by positivity : 0<2*K^3) hT
  apply (div_le_div_iff₀ (by exact_mod_cast ht) (by positivity)).mpr
  calc 1*(2*C) ≤ 2*(K:ℝ) := by linarith
       _ ≤ 2*(K:ℝ)*(η*K)^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hη)
       _ = η^2*(2*(K:ℝ)^3) := by ring
       _ ≤ η^2*T := by gcongr; exact_mod_cast hT

/-- Convenient dual-facing consequence: slopes, intercepts and sets are all functions of
`x` alone. The stronger `Lines` predicate retains the row in `S` for every original reading. -/
theorem Lines.rays {ι : Type*} {B X : Finset ℤ} {N Y H D : ℕ} {a : Wave} {S : Finset ι}
    {xof : ι → ℤ} {M : ι → Finset ℤ} {s : ι → ℤ → ℝ} {θ : ι → ℝ} {η : ℝ}
    (lines : Lines B N Y H D a S xof M s θ η X) (hM : ∀r∈S, M r ⊆ Icc (0:ℤ) (Y:ℤ)) :
    ∃ (t b : ℤ → ℝ) (L : ℤ → Finset ℤ), ∀ x∈X,
      L x ⊆ Icc (0:ℤ) (Y:ℤ) ∧ Y < H*(L x).card ∧
      ∀ m∈L x, η/2 ≤ ‖wigner B N a (m*x) ((m:ℝ)*t x+b x)‖ := by
  classical
  have pts (x : ℤ) (hx : x∈X) : ∃ t b : ℝ, ∃ L : Finset ℤ,
      L ⊆ Icc (0:ℤ) (Y:ℤ) ∧ Y < H*L.card ∧
      ∀ m∈L, η/2 ≤ ‖wigner B N a (m*x) ((m:ℝ)*t+b)‖ := by
    obtain ⟨r,hr,_,b,L,hl,hcount,hits⟩ := lines x hx
    exact ⟨θ r,b,L,hl.trans (hM r hr),hcount,fun m hm => (hits m hm).2.2⟩
  choose! t b L hs using pts
  exact ⟨t,b,L,hs⟩

open E773.PhysicalRows

/-- Significant prime-product rows, with one *aggregate* excluded-pair budget, produce
many distinct signed physical indices and a true affine Wigner ray at each index.
There is no row-room hypothesis. The column loss uses only `Q₀` and `W₀`.
`2*P*(∑ cost) ≤ Y²*#S` is the denominator-cleared natural-number budget. -/
theorem physical_lines (B : Finset ℤ) (a : Wave) (S : Finset (ℤ×ℤ))
    (M : ℤ×ℤ → Finset ℤ) (s : ℤ×ℤ → ℤ → ℝ) (θ β : ℤ×ℤ → ℝ) (Q W : ℤ×ℤ → ℕ)
    (N Y K P Q₀ W₀ G T : ℕ) (C η : ℝ) (hN : 0<N) (hY : 17≤Y) (hK : 0<K)
    (hP : 4*K^6≤P) (hT : 0<T) (hC : 0<C) (hc : C≤K) (hη : 1≤η*K)
    (htest : 1/(T:ℝ) ≤ η^2/(2*C))
    (hB : B ⊆ Icc (-(N:ℤ)) (N:ℤ)) (ha : ∀ z ∉ B, a z = 0)
    (hmass : (∑ z ∈ B, ‖a z‖^2)/(N:ℝ) ≤ C)
    (hr : ∀ r∈S, 0≤r.1 ∧ r.1.natAbs.Prime ∧ (Y:ℤ)≤2*r.1)
    (hx : ∀ r∈S, physical r ≠ 0 ∧ (physical r).natAbs ≤ 16*Y^99)
    (hQ : ∀ r∈S, 0<Q r ∧ Q r≤Q₀) (hW : ∀ r∈S, W r≤W₀)
    (hM : ∀ r∈S, M r ⊆ Icc (0:ℤ) (Y:ℤ)) (hd : ∀ r∈S, Y ≤ K*(M r).card)
    (hh : ∀ r∈S, ∀ m∈M r, η ≤ ‖wigner B N a (m*physical r) (s r m)‖)
    (hrow : ∀ r∈S, ∀ m∈M r,
      AlmostInt ((W r:ℝ)*Y/N) ((Q r:ℝ)*m*(s r m-(m:ℝ)*θ r)-β r))
    (hlarge : 8*richInv P (listCost G T) ≤ Y)
    (hnoise : 1024*(richInv P (listCost G T))^3*(2*W₀+Q₀)*Y^4 ≤ N)
    (hs : 2*P*(∑ r∈S, (excluded B N a (M r) (physical r) G).card) ≤ Y^2*S.card) :
    ∃ X : Finset ℤ, S.card ≤ 400*X.card ∧ X ⊆ (intBox (16*longU Y)).erase 0 ∧
      Lines B N Y (lineCost P G T Q₀ W₀ (bins K)) (bins K) a S physical M s θ η X := by
  obtain ⟨X,hX,hXB,hRm⟩ := pruned_physical Y K P S (fun r => (M r).card)
    (fun r => (excluded B N a (M r) (physical r) G).card) C η hY hK hC hc hη hd hP hr hx hs
  have hη' : 0≤η := nonneg_of_mul_nonneg_left (zero_le_one.trans hη) (by exact_mod_cast hK)
  refine ⟨X,hX,?_,selected_lines B X a S physical M s θ β Q W N Y P Q₀ W₀ G T (bins K) C η
    hN (by omega) (lt_of_lt_of_le (by positivity) hP) hT (by unfold bins; positivity)
    hC hη' htest (bins_ok hc hη) hB ha hmass hQ hW hM hh hrow hlarge hnoise hRm⟩
  intro x hm
  obtain ⟨hx₀,hbound⟩ := hXB x hm
  have hh' : (x.natAbs:ℤ) ≤ ((16*longU Y:ℕ):ℤ) := by exact_mod_cast hbound
  rw [Int.natCast_natAbs] at hh'
  exact mem_erase.mpr ⟨hx₀,mem_Icc.mpr (abs_le.mp hh')⟩

end E773.RowWigner2
