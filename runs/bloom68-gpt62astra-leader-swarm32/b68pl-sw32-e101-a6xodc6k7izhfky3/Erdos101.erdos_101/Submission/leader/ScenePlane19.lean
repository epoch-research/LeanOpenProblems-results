import Submission.SceneBase4

/-! # Planar layer branch for the scene direction graph -/

namespace Scene4
open Finset
open scoped Classical BigOperators

private lemma plane19_delta {x y : V} (h : x.2 ≠ y.2) :
    y-x=(y.2-x.2) • (dir x y, (1:ℝ)) := by
  have hn := sub_ne_zero.mpr h
  apply Prod.ext
  · change y.1-x.1=(y.2-x.2) • ((x.2-y.2)⁻¹ • (x.1-y.1))
    rw [smul_smul, ← neg_sub x.2 y.2, neg_mul, mul_inv_cancel₀ hn, neg_one_smul, neg_sub]
  · simp

private lemma plane19_scalar (ℓ : V→ₗ[ℝ]ℝ) {x y : V} (h : x.2 ≠ y.2) :
    ℓ y-ℓ x=(y.2-x.2)*ℓ (dir x y,(1:ℝ)) := by
  simpa only [map_sub, map_smul, smul_eq_mul] using congrArg ℓ (plane19_delta h)

private lemma plane19_row (Y : Finset V) (B : Finset P) (ℓ : V→ₗ[ℝ]ℝ) (c : ℝ)
    (hc : Cap Y) (hB : (B.filter fun d ↦ ℓ (d,(1:ℝ))=0).card≤4) (hY : ∀y∈Y, ℓ y=c)
    {x : V} (hx : ℓ x=c) : (Y.filter (Adj B x)).card ≤16 := by
  let Y' := Y.filter (Adj B x)
  let B' := B.filter fun d ↦ ℓ (d,(1:ℝ))=0
  have hmap (y) (hy : y∈Y') : dir x y∈B' := by
    obtain ⟨hy,hadj⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hadj.2,?_⟩
    have hs := plane19_scalar ℓ hadj.1
    rw [hY y hy, hx, sub_self] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (sub_ne_zero.mpr hadj.1.symm)
  have hcard := Finset.card_le_mul_card_image_of_maps_to hmap 4 fun d hd ↦ by
    refine le_trans (Finset.card_le_card ?_) (hc x (d,(1:ℝ)))
    intro y hy
    obtain ⟨hy',hd'⟩ := mem_filter.mp hy
    obtain ⟨hyY,hadj⟩ := mem_filter.mp hy'
    refine mem_filter.mpr ⟨hyY,y.2-x.2,?_⟩
    change dir x y = d at hd'
    rw [← hd', ← plane19_delta hadj.1]
    abel
  exact hcard.trans (Nat.mul_le_mul_left 4 hB)

private noncomputable def normDir19 (ℓ : V→ₗ[ℝ]ℝ) (d : P) : V := (ℓ (d,(1:ℝ)))⁻¹ • (d, (1:ℝ))

private lemma map_normDir19 {x y : V} (ℓ : V→ₗ[ℝ]ℝ) (h : x.2≠y.2)
    {c : ℝ} (hy : ℓ y=c) (hx : ℓ x ≠ c) :
    mapH (x,c-ℓ x) (normDir19 ℓ (dir x y)) = y := by
  have hs := plane19_scalar ℓ h
  rw [hy] at hs
  have hn : ℓ (dir x y,(1:ℝ)) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hs
    exact hx (sub_eq_zero.mp hs).symm
  simp only [mapH, normDir19, smul_smul, hs, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [← plane19_delta h]
  abel

private lemma plane19_matches (Y : Finset V) (B : Finset P) (ℓ : V→ₗ[ℝ]ℝ)
    {c : ℝ} (hY : ∀y∈Y, ℓ y=c) {x : V} (hx : ℓ x≠c) :
    (Y.filter (Adj B x)).card ≤ ((B.image (normDir19 ℓ)).filter
      (fun t ↦ mapH (x,c-ℓ x) t ∈ Y)).card := by
  have hrep (y) (hy : y ∈ Y.filter (Adj B x)) := map_normDir19 ℓ (mem_filter.mp hy).2.1
    (hY y (mem_filter.mp hy).1) hx
  apply card_le_card_of_injOn (fun y ↦ normDir19 ℓ (dir x y))
  · intro y hy
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hy).2.2,?_⟩
    rw [hrep y hy]
    exact (mem_filter.mp hy).1
  · intro y hy z hz he
    calc y = mapH (x,c-ℓ x) _ := (hrep y hy).symm
         _ = _ := congrArg (mapH (x,c-ℓ x)) he
         _ = z := hrep z hz

private lemma plane19_rows {ι κ : Type*} (X : Finset ι) (Y : Finset κ) (r : ι → κ → Prop) :
    ((X×ˢY).filter fun xy ↦ r xy.1 xy.2).card = ∑ x∈X, (Y.filter (r x)).card := by
  simp only [card_filter]
  exact sum_product' X Y (fun x y ↦ if r x y then (1:ℕ) else 0)

private lemma plane19_many {ι : Type*} {n K : ℕ} (hn : 0<n) (X : Finset ι) (hx : X.card≤n)
    (d : ι→ℕ) (hd : ∀ x∈X, d x ≤ n) (hm : n^2≤K*∑ x∈X, d x) :
    n ≤ (2*K)*(X.filter fun x ↦ n≤(2*K)*d x).card := by
  let R := X.filter fun x ↦ n≤(2*K)*d x
  have ht : ∑ x∈R, d x ≤ R.card*n := by
    calc _ ≤ ∑ _x∈R, n := sum_le_sum fun x hx' ↦ hd x (mem_filter.mp hx').1
         _ = _ := by simp
  have hb : (2*K)*∑ x∈X \ R, d x ≤ n*n := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _x∈X \ R, n := by
        apply sum_le_sum
        intro x hx'
        have h := mem_sdiff.mp hx'
        exact le_of_lt (lt_of_not_ge (fun hh ↦ h.2 (mem_filter.mpr ⟨h.1,hh⟩)))
      _ ≤ n*n := by simpa using Nat.mul_le_mul_right n ((card_le_card sdiff_subset).trans hx : (X \ R).card ≤ n)
  have hscaled := Nat.mul_le_mul_left 2 hm
  rw [←sum_sdiff (filter_subset _ _ : R⊆X), ←Nat.mul_assoc, Nat.mul_add] at hscaled
  change 2*n^2 ≤ (2*K)*(∑ x∈X \ R, d x) + (2*K)*∑ x∈R, d x at hscaled
  apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
  change n*n≤ (2*K)*R.card*n
  nlinarith [Nat.mul_le_mul_left (2*K) ht]

/-- Few allowed-direction pairs into a cap contained in a plane, assuming the rich-homothety
and restricted-difference inputs. -/
theorem plane_sparse (RH : RichHom V) (ND : NoDiff V) :
    ∀ K : ℕ, 0<K → ∃ N : ℕ, ∀ n ≥ N, ∀ (X Y : Finset V) (B : Finset P),
    X.card≤n → Y.card≤n → B.card≤n → Cap X → Cap Y →
    ∀ (ℓ : V→ₗ[ℝ]ℝ) (c:ℝ), (B.filter fun d ↦ ℓ (d,(1:ℝ))=0).card≤4 →
    (∀y∈Y, ℓ y=c) → K*((X×ˢY).filter fun xy ↦ Adj B xy.1 xy.2).card<n^2 := by
  intro K hK
  let L := 2*K
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨C,N₀,hC,hHom⟩ := RH L hL
  have hCL : 0<C*L := by positivity
  obtain ⟨N₁,hDiff⟩ := ND (C*L) hCL
  refine ⟨N₀+N₁+16*L+4*C+1, ?_⟩
  intro n hn X Y B hXn hYn hBn hcX hcY ℓ c hB hY
  by_contra! h
  let d := fun x : V ↦ (Y.filter (Adj B x)).card
  let R := X.filter fun x ↦ n≤L*d x
  have hn' : 0<n := by omega
  have hmass : n^2≤K*∑ x∈X, d x := by simpa only [d, plane19_rows] using h
  have hr : n ≤ L*R.card := plane19_many hn' X hXn d (fun _ _ ↦ (card_filter_le _ _).trans hYn) hmass
  have hnot (x) (hx : x∈R) : ℓ x ≠ c := by
    intro hz
    have hu : d x ≤16 := plane19_row Y B ℓ c hcY hB hY hz
    have hh : n ≤ L*d x := (mem_filter.mp hx).2
    have hh' := Nat.mul_le_mul_left L hu
    omega
  let T := B.image (normDir19 ℓ)
  let f := fun x : V ↦ (x,c-ℓ x)
  have hf : Function.Injective f := fun _ _ he ↦ congrArg Prod.fst he
  have hR : R.card≤n := (card_filter_le _ _).trans hXn
  have hT : T.card≤n := card_image_le.trans hBn
  have hmL : n ≤ L*n := Nat.le_mul_of_pos_left n hL
  let F := R.image f
  have hF : F.card=R.card := card_image_of_injective R hf
  rcases hHom n (by omega) F T Y (hF ▸ hR.trans hmL) (hT.trans hmL) (hYn.trans hmL)
    (hF ▸ hr) (by
      intro h hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      refine ⟨sub_ne_zero.mpr (hnot x hx).symm, (mem_filter.mp hx).2.trans (Nat.mul_le_mul_left _ ?_)⟩
      convert (plane19_matches Y B ℓ hY (hnot x hx)) using 1; congr 1
      ext t; simp [T,f]) with ⟨a,ha⟩ | ⟨t,q,hq⟩
  · let U := R.filter fun x ↦ c-ℓ x=a
    have hc : (F.filter (fun h ↦ h.2=a)).card=U.card := by
      dsimp only [F]
      rw [filter_image, card_image_of_injective _ hf]
    rw [hc] at ha
    let T' := T.image fun p ↦ a • p
    have hs : U ⊆ R := filter_subset ..
    have hrow (x) (hx : x∈U) : n≤L*(Y.filter fun y ↦ y-x∈T').card := by
      have hxR := hs hx
      apply (mem_filter.mp hxR).2.trans (Nat.mul_le_mul_left L (card_le_card ?_))
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hy, mem_image.mpr ⟨normDir19 ℓ (dir x y), mem_image_of_mem _ hxy.2, ?_⟩⟩
      have he := map_normDir19 ℓ hxy.1 (hY y hy) (hnot x hxR)
      simp only [mapH] at he
      rw [(mem_filter.mp hx).2] at he
      exact eq_sub_of_add_eq' he
    have hrows : U.card*n ≤ L*((U×ˢY).filter fun xy ↦ xy.2-xy.1∈T').card := by
      calc U.card*n = ∑ _x∈U, n := by simp
           _ ≤ ∑ x∈U, L*(Y.filter (fun y ↦ y-x∈T')).card := sum_le_sum hrow
           _ = _ := by
             rw [←mul_sum]
             congr 1
             symm
             convert plane19_rows U Y (fun x y ↦ y-x∈T') using 1
             · congr 1; ext xy; simp only [mem_filter]
             · apply sum_congr rfl
               intro x hx
               congr 1; ext y; simp only [mem_filter]
    have hnCL := Nat.le_mul_of_pos_left n hCL
    have hd := hDiff n (by omega) U Y T' (((card_le_card hs).trans hR).trans hnCL) (hYn.trans hnCL)
      ((card_image_le.trans hT).trans hnCL) hcY
    refine (not_le_of_gt hd) ?_
    calc n^2 = n*n := by ring
         _ ≤ (C*U.card)*n := Nat.mul_le_mul_right n ha
         _ ≤ _ := by
           simp only [Nat.mul_assoc]
           convert Nat.mul_le_mul_left C hrows using 1; congr 3
           ext xy; simp only [mem_filter]
  · have hsmall : (F.filter fun h ↦ mapH h t=q).card ≤ 4 := by
      dsimp only [F]
      rw [filter_image, card_image_of_injective _ hf]
      refine le_trans (card_le_card ?_) (hcX q t)
      intro x hx
      obtain ⟨hxR,hxq⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨(mem_filter.mp hxR).1,-(c-ℓ x),?_⟩
      change x+(c-ℓ x)•t=q at hxq
      rw [←hxq, neg_smul]; abel
    have hq' : n ≤ C*4 := hq.trans (Nat.mul_le_mul_left C (by convert hsmall using 1; congr 1; ext h; simp only [mem_filter]))
    omega

end Scene4

#print axioms Scene4.plane_sparse
