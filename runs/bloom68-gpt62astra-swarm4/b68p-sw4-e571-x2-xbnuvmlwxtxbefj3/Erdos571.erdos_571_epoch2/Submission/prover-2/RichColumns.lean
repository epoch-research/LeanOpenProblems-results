import Submission.RichPaths
import Submission.Boxes
namespace Erdos571.Routing
open Function Finset SimpleGraph
open scoped Classical in
private theorem exists_pin {P V : Type*} [Fintype V] [Nonempty V] (T : Finset P) (f : P → V)
    {scale t : ℕ} (h : Fintype.card V * scale ≤ t * #T) :
    ∃ v, scale ≤ t * #(T.filter fun p ↦ f p = v) := by
  classical
  obtain ⟨v,_,hv⟩ := univ.exists_max_image (fun v ↦ #(T.filter fun p ↦ f p = v)) univ_nonempty
  have ht : #T ≤ #(T.filter fun p ↦ f p = v) * (univ : Finset V).card :=
    card_le_mul_card_image_of_maps_to (f := f) (fun _ _ ↦ mem_univ _) _ (fun x hx ↦ hv _ hx)
  rw [card_univ] at ht
  exact ⟨v,Nat.le_of_mul_le_mul_left ((h.trans (Nat.mul_le_mul_left t ht)).trans_eq (by ring)) Fintype.card_pos⟩
private theorem pow_pred_scale (K d j : ℕ) : (K*d)^(j-1) ≤ (K+1)^j * d^(j-1) := by
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  calc
    K^(j-1) ≤ (K+1)^(j-1) := by gcongr <;> omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
private theorem split_last_adj {V : Type*} {G : SimpleGraph V} {j : ℕ} (hj : 2 ≤ j)
    {p : Word V j} (hp : Word.Valid G p) : G.Adj (p ⟨j-1, by omega⟩) (p (Fin.last j)) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  exact hp.2 (Fin.last i)
open scoped Classical in
theorem rich_columns (K z j r Hcap hmax b : ℕ) (hj : 2 ≤ j) (hK : 0 < K) (hz : 0 < z) (hb : 0 < b) :
    ∃ C M₀ d₀ : ℕ, 0<C ∧ ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d M : ℕ) (A : Finset (Word V j)), d₀ ≤ d → M₀ ≤ M → (∀ x, G.degree x ≤ K*d) →
      (∀ p ∈ A, Word.Valid G p) → Fintype.card V*d^j ≤ z*#A →
      (∀ e ∈ A.image Word.ends, M ≤ #(A.filter fun q ↦ q.ends = e)) →
      (∀ e z', #(A.filter fun q ↦ q.ends = e ∧ q.Through z') ≤ b) →
      ∃ (v : V) (S X : Finset V), #S = r ∧ d^(j-1) ≤ C*#X ∧ (∀ y ∈ S, G.Adj v y) ∧
        (∀ x ∈ X, x ≠ v) ∧ ∀ x ∈ X, ∀ y ∈ S, x ≠ y ∧ M ≤ #(A.filter fun q ↦ q.ends=(x,y)) ∧
          ∀ h ≤ hmax, ∀ W : Finset V, #W ≤ Hcap → Fresh G (j+2*h) x y W := by
  classical
  obtain ⟨M₀,d₀,hpaths⟩ := rich_paths K z j Hcap hmax b hj hK
  let K' := (K+1)^j
  let Z := 2*z*b
  have hkpos : (0 : ℝ) < K' := by dsimp [K']; positivity
  have hzpos : (0 : ℝ) < Z := by dsimp [Z]; positivity
  obtain ⟨c,hc,D,hD,hbox⟩ := exists_codegree_box_pow r hkpos (inv_pos.mpr hzpos)
  let C := ⌈1/c⌉₊ + 1
  refine ⟨C,M₀,max d₀ ⌈D⌉₊,by dsimp [C];omega,?_⟩
  intro V _ _ G _ d M A hd hM hdeg hv hden hocc hp
  obtain ⟨T,hTA,hT,hr⟩ := hpaths G d M A (le_trans (le_max_left ..) hd) hM hdeg hv hden hocc hp
  let idx : Fin (j+1) := ⟨j-1,by omega⟩
  have hidx0 : idx ≠ 0 := fun h ↦ by have := congrArg Fin.val h; dsimp [idx] at this;omega
  have hidx1 : idx.val<j := by dsimp [idx];omega
  let pin (p : Word V j) := p idx
  obtain ⟨v,hvpin⟩ := exists_pin T pin hT
  let P := T.filter (fun p ↦ pin p = v)
  let X := P.image (fun p ↦ p 0)
  let Y := G.neighborFinset v
  let E := P.image Word.ends
  let rel := fun (x y : V) ↦ (x,y) ∈ E
  have toA {p} (h : p ∈ P) := hTA (mem_filter.mp h).1
  have hxv {x : V} (hx : x ∈ X) : x ≠ v := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hv' := (mem_filter.mp hp).2
    exact fun e ↦ hidx0 (((hv _ (toA hp)).1 (e.trans hv'.symm)).symm)
  let hpref (p : Word V j) : Word V (j-1) := p.seg 0 (j-1) (by omega)
  have hX : #X ≤ K' * d^(j-1) := by
    have hi := Word.card_le_of_last G hdeg (P.image hpref) v (by
      rintro q h; obtain ⟨p,hm,rfl⟩ := mem_image.mp h; exact (hv _ (toA hm)).seg ..) (by
      rintro q h; obtain ⟨p,hm,rfl⟩ := mem_image.mp h; simpa [hpref,Word.seg,pin,idx] using (mem_filter.mp hm).2)
    have hsub : X ⊆ (P.image hpref).image (fun s ↦ s 0) := by
      rintro x hx; obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨hpref p,mem_image_of_mem _ hp', by simp [hpref,Word.seg]⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hi.trans (pow_pred_scale K d j)))
  have hY : #Y ≤ K'*d := by
    refine (hdeg v).trans (Nat.mul_le_mul_right _ ?_)
    exact (show K ≤ K+1 by omega).trans ((by simpa using Nat.pow_le_pow_right (by omega : 0<K+1) (show 1≤j by omega)) : K+1 ≤ K')
  have hEP : #P ≤ b * #E := by
    apply card_le_mul_card_image
    intro e he
    apply le_trans _ (hp e v)
    apply card_le_card
    intro p h
    obtain ⟨hpP,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨toA hpP,he,idx,Fin.pos_iff_ne_zero.mpr hidx0,hidx1,(mem_filter.mp hpP).2⟩
  have hEsub : E ⊆ X ×ˢ Y := by
    rintro e he
    obtain ⟨p,hm,rfl⟩ := mem_image.mp he
    refine mem_product.mpr ⟨mem_image_of_mem _ hm, ?_⟩
    apply (G.mem_neighborFinset v _).mpr
    rw [← (mem_filter.mp hm).2]
    exact split_last_adj hj (hv _ (toA hm))
  have hsum : #E = ∑ x∈X, #(Y.filter (rel x)) := by
    have he : E = (X ×ˢ Y).filter fun p ↦ rel p.1 p.2 := by
      ext e; simp only [mem_filter]; exact ⟨fun h ↦ ⟨hEsub h,h⟩,fun h ↦ h.2⟩
    conv_lhs => rw [he]
    simp_rw [card_eq_sum_ones, sum_filter, sum_product]
  have hE : d^j ≤ Z * ∑ x∈X, #(Y.filter (rel x)) := by
    rw [← hsum]; exact (hvpin.trans (Nat.mul_le_mul_left _ hEP)).trans_eq (by dsimp [Z];ring)
  have hd' : D ≤ (d : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hd))
  have hEr : (Z:ℝ)⁻¹ * (d:ℝ)^j ≤ ∑ x∈X, (#(Y.filter (rel x)) : ℝ) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hzpos]; rw [mul_comm]; exact_mod_cast hE
  obtain ⟨S,hSY,hSr,X',hX'X,hlarge,hall⟩ := hbox hd' (show 1≤j by omega) X Y rel (by exact_mod_cast hX) (by exact_mod_cast hY) hEr
  have hCd : d^(j-1) ≤ C*#X' := by
    have hcC : 1/c ≤ (C:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hcC' : 1 ≤ (C:ℝ)*c := (div_le_iff₀ hc).mp hcC
    have hh : (d:ℝ)^(j-1) ≤ (C:ℝ)*(#X':ℝ) := calc
      _ = 1*(d:ℝ)^(j-1) := (one_mul _).symm
      _ ≤ ((C:ℝ)*c)*(d:ℝ)^(j-1) := by gcongr
      _ = (C:ℝ)*(c*(d:ℝ)^(j-1)) := mul_assoc ..
      _ ≤ _ := by gcongr
    exact_mod_cast hh
  refine ⟨v,S,X',hSr,hCd,fun y hy ↦ (G.mem_neighborFinset v y).mp (hSY hy),fun x hx ↦ hxv (hX'X hx),?_⟩
  intro x hx y hy
  obtain ⟨p,hpP,hep⟩ := mem_image.mp (hall x hx y hy)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hep
  exact ⟨(hv _ (toA hpP)).1.ne (ne_of_lt (by change 0<j;omega)), hocc _ (mem_image_of_mem _ (toA hpP)), hr _ (mem_filter.mp hpP).1⟩
end Erdos571.Routing
