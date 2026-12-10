import Submission.E773.Reciprocal

/-!
# Ending a reciprocal row

Everything here is finite. `QuadReturn` is the *one* external arithmetic step:
collinear returns of a quadratic progression on a dense subset of one dyad.
Neither the intercept nor its existence is an input.
-/
noncomputable section
namespace E773.ReciprocalRows
open Finset E773.Reciprocal

/-- Contract for the quadratic-return lemma. Both ends of every pair must be
in `M`; in particular a caller can use the lower as well as the upper dyadic bound. -/
def QuadReturn (M : Finset ℤ) (L D : ℕ) (V A : ℝ) : Prop :=
  ∀ (r : ℤ) (S : Finset ℤ) (α c : ℝ), S ⊆ M → (∀ m ∈ S, m-r ∈ M) → L ≤ S.card →
    (∀ m ∈ S, AlmostInt V (α * (m : ℝ) * ((m-r : ℤ) : ℝ) - c)) →
    ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ AlmostInt A ((q : ℝ) * α)

/-- Cancel two reciprocal readings. No division by either moving row index. -/
theorem quadratic_reading {m l : ℤ} {Q : ℕ} {Y w ε u v T β : ℝ}
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hmY : (m : ℝ) ≤ Y) (hlY : (l : ℝ) ≤ Y)
    (hw : 0 ≤ w) (hε : 0 ≤ ε)
    (hu : AlmostInt w ((Q : ℝ) * m * u - β)) (hv : AlmostInt w ((Q : ℝ) * l * v - β))
    (hd : AlmostInt ε (u-v-T)) :
    AlmostInt (2*Y*w+(Q:ℝ)*Y^2*ε) (((Q:ℝ)*T)*m*l + ((m-l:ℤ):ℝ)*β) := by
  have h := ((hu.zmul l).sub (hv.zmul m)).sub (hd.zmul ((Q : ℤ)*m*l))
  have hm' : 0 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl' : 0 ≤ (l:ℝ) := by exact_mod_cast hl
  push_cast at h ⊢
  rw [abs_of_nonneg hm', abs_of_nonneg hl', abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ)*m*l)] at h
  have hY := hm'.trans hmY
  rw [show (l:ℝ)*((Q:ℝ)*m*u-β)-(m:ℝ)*((Q:ℝ)*l*v-β) - (Q:ℝ)*m*l*(u-v-T) = ((Q:ℝ)*T)*m*l+((m:ℝ)-l)*β by ring] at h
  apply h.mono
  calc
    _ ≤ Y*w + Y*w + (Q:ℝ)*Y*Y*ε := by gcongr
    _ = _ := by ring

/-- The numerator is reduced modulo its denominator, and the remaining real
error is quantized separately. In particular the cardinality is independent of `1/δ`. -/
def rationalGrid (D K : ℕ) (δ : ℝ) : Finset ℝ :=
  ((range (D+1)) ×ˢ (Ico (0:ℤ) (D:ℤ)) ×ˢ (Icc (-(K:ℤ)) (K:ℤ))).image
    (fun p => (p.2.1:ℝ) / (p.1:ℝ) + (p.2.2:ℝ)*δ)

def gridCost (D K : ℕ) : ℕ := (D+1)*D*(2*K+1)

lemma card_rationalGrid_le (D K : ℕ) (δ : ℝ) : (rationalGrid D K δ).card ≤ gridCost D K := by
  refine card_image_le.trans ?_
  simp only [card_product,card_range,Int.card_Ico,Int.card_Icc,sub_zero,Int.toNat_natCast]
  have : ((K : ℤ)+1- -(K:ℤ)).toNat = 2*K+1 := by omega
  simp only [gridCost, this, Nat.mul_assoc, le_refl]

/-- Approximate any reading of a small divisor by this same finite grid. -/
lemma rationalGrid_cover {d D K : ℕ} {δ x : ℝ} (hd : 0 < d) (hdD : d ≤ D) (hδ : 0 < δ)
    (hx : AlmostInt ((d:ℝ)*((K:ℝ)*δ)) ((d:ℝ)*x)) :
    ∃ c ∈ rationalGrid D K δ, AlmostInt δ (x-c) := by
  obtain ⟨z,hz⟩ := hx
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let u := x - (z:ℝ)/d
  have hu : |u| ≤ (K:ℝ)*δ := by
    have he : (d:ℝ)*u = (d:ℝ)*x-z := by dsimp [u]; field_simp
    rw [← he, abs_mul, abs_of_pos hd'] at hz
    exact (mul_le_mul_iff_right₀ hd').mp hz
  let j : ℤ := ⌊u/δ⌋
  have hlo : -(K:ℤ) ≤ j := by
    apply Int.le_floor.mpr
    rw [le_div_iff₀ hδ,Int.cast_neg,Int.cast_natCast]
    linarith [(abs_le.mp hu).1]
  have hfloor : (j:ℝ) ≤ u/δ := Int.floor_le _
  have hhi : j ≤ (K:ℤ) := by
    have hle := hfloor.trans ((div_le_iff₀ hδ).mpr (abs_le.mp hu).2)
    exact_mod_cast hle
  have herr : |u-(j:ℝ)*δ| ≤ δ := by
    have h₁ := (le_div_iff₀ hδ).mp hfloor
    have h₂ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (u/δ))
    rw [abs_of_nonneg (by linarith)]
    dsimp [j] at *
    linarith
  let a := z % (d:ℤ)
  let k := z / (d:ℤ)
  have ha : a ∈ Ico (0:ℤ) (D:ℤ) := by
    rw [mem_Ico]; exact ⟨Int.emod_nonneg _ (by omega), (Int.emod_lt_of_pos _ (by omega : 0<(d:ℤ))).trans_le (by exact_mod_cast hdD)⟩
  have hza : (a : ℝ) + (d : ℝ)*(k : ℝ) = z := by exact_mod_cast Int.emod_add_mul_ediv z (d:ℤ)
  refine ⟨(a:ℝ)/d+(j:ℝ)*δ, mem_image.mpr ⟨(d,a,j),mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_product.mpr ⟨ha,mem_Icc.mpr ⟨hlo,hhi⟩⟩⟩,rfl⟩,k,?_⟩
  convert herr using 2
  dsimp [u]; field_simp; linear_combination -hza

private lemma small_fiber_budget {α κ : Type*} [DecidableEq κ] (E : Finset α)
    (tags : Finset κ) (f : α → κ) (L : ℕ) (hf : ∀ x ∈ E, f x ∈ tags) :
    E.card ≤ tags.card*L + (E.filter fun x => L ≤ (E.filter (fun y => f y = f x)).card).card := by
  classical
  let good (x : α) := L ≤ (E.filter (fun y => f y = f x)).card
  let bad := E.filter fun x => ¬good x
  have hbad : bad.card ≤ tags.card*L := by
    calc
      bad.card = ∑ k ∈ tags, (bad.filter (fun x => f x = k)).card :=
        card_eq_sum_card_fiberwise fun x hx => hf x (mem_filter.mp hx).1
      _ ≤ ∑ _k ∈ tags, L := by
        apply sum_le_sum; intro k hk
        by_cases h : L ≤ (E.filter (fun y => f y = k)).card
        · have : bad.filter (fun x => f x = k) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            obtain ⟨hx,he⟩ := mem_filter.mp hx
            exact (mem_filter.mp hx).2 (by simpa [good,he] using h)
          simp [this]
        · refine (card_le_card ?_).trans (Nat.le_of_not_ge h)
          exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
      _ = _ := by simp
  have hc := card_filter_add_card_filter_not (s:=E) good
  change (E.filter fun x => ¬good x).card ≤ _ at hbad
  change E.card ≤ _ + (E.filter good).card
  omega

private lemma diff_on_grid {Q D q K : ℕ} {ε A δ T x : ℝ}
    (hQ : 0 < Q) (hq : 0 < q) (hD : q ≤ D) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hres : ε+A ≤ (K:ℝ)*δ) (hdiff : AlmostInt ε (x-T))
    (hT : AlmostInt A ((q:ℝ)*((Q:ℝ)*T))) :
    ∃ c ∈ rationalGrid (Q*D) K δ, AlmostInt δ (x-c) := by
  let d := Q*q
  have hd : 0 < d := Nat.mul_pos hQ hq
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h := (hdiff.zmul (d:ℤ)).add hT
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))] at h
  rw [show (d:ℝ)*(x-T)+(q:ℝ)*((Q:ℝ)*T) = (d:ℝ)*x by dsimp [d]; push_cast; ring] at h
  apply rationalGrid_cover hd (Nat.mul_le_mul_left Q hD) hδ (h.mono ?_)
  calc
    _ ≤ (d:ℝ)*(ε+A) := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hA]
    _ ≤ _ := by gcongr

private theorem pairs_on_grid {M : Finset ℤ} {E : Finset (ℤ × ℤ)} {C : Finset ℝ}
    {H : ℕ} {δ : ℝ} {t : ℤ → ℝ} (he : E ⊆ M ×ˢ M)
    (hgrid : ∀ p ∈ E, ∃ c ∈ C, AlmostInt δ (t p.1 - t p.2 - c))
    (hsize : M.card*C.card*H < E.card) :
    ∃ b : ℝ, ∃ S ⊆ M, H < S.card ∧ ∀ m ∈ S, AlmostInt δ (t m - b) := by
  classical
  choose! c hc using hgrid
  let key (p : ℤ × ℤ) := (p.2,c p)
  have hmap : ∀ p ∈ E, key p ∈ M ×ˢ C := fun p hp =>
    mem_product.mpr ⟨(mem_product.mp (he hp)).2,(hc p hp).1⟩
  obtain ⟨k,_,hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap
    (by simpa only [card_product] using hsize)
  let F := E.filter fun p => key p = k
  let S := F.image Prod.fst
  have hf : ∀ p ∈ F, p.2 = k.1 ∧ c p = k.2 := by
    intro p hp; have h := (mem_filter.mp hp).2
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hcard : S.card = F.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact Prod.ext hab ((hf a ha).1.trans (hf b hb).1.symm)
  refine ⟨t k.1+k.2,S,?_,by simpa only [hcard] using hk,?_⟩
  · intro m hm; obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact (mem_product.mp (he (mem_filter.mp hp).1)).1
  · intro m hm; obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    have h := (hc p (mem_filter.mp hp).1).2
    rw [(hf p hp).1,(hf p hp).2,sub_sub] at h
    exact h

/-- End a reciprocal row with an intercept of radius `δ` (take `δ=1/N`).
The budget counts light `(gap,center)` cells, an anchor `l`, bounded rational
residues, and bins of the residual. The set `E` need not contain all row pairs. -/
theorem reciprocal_rows (M : Finset ℤ) (E : Finset (ℤ × ℤ)) (bins : ℤ → Finset ℝ)
    (Y Q J L D K H : ℕ) (s : ℤ → ℝ) (θ β w ε A δ : ℝ)
    (hM : M ⊆ Icc (0:ℤ) (Y:ℤ)) (he : E ⊆ M ×ˢ M)
    (hQ : 0 < Q) (hw : 0 ≤ w) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hres : ε+A ≤ (K:ℝ)*δ)
    (hrow : ∀ m ∈ M, AlmostInt w ((Q:ℝ)*m*(s m-(m:ℝ)*θ)-β))
    (hb : ∀ r ∈ Icc (-(Y:ℤ)) (Y:ℤ), (bins r).card ≤ J)
    (hcover : ∀ p ∈ E, ∃ T ∈ bins (p.1-p.2),
      AlmostInt ε ((s p.1-(p.1:ℝ)*θ)-(s p.2-(p.2:ℝ)*θ)-T))
    (hquad : QuadReturn M L D (2*(Y:ℝ)*w+(Q:ℝ)*(Y:ℝ)^2*ε) A)
    (hbudget : (2*Y+1)*J*L + M.card*gridCost (Q*D) K*H < E.card) :
    ∃ b : ℝ, ∃ S ⊆ M, H < S.card ∧ ∀ m ∈ S, AlmostInt δ (s m-(m:ℝ)*θ-b) := by
  classical
  let t (m : ℤ) : ℝ := s m-(m:ℝ)*θ
  choose! T hT using hcover
  let key (p : ℤ × ℤ) := (p.1-p.2,T p)
  let R := Icc (-(Y:ℤ)) (Y:ℤ)
  let tags := R.biUnion fun r => (bins r).image (fun c => (r,c))
  let F (k : ℤ × ℝ) := E.filter fun p => key p = k
  let G := E.filter fun p => L ≤ (F (key p)).card
  have hbounds (m : ℤ) (hm : m ∈ M) := mem_Icc.mp (hM hm)
  have hmap : ∀ p ∈ E, key p ∈ tags := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_product.mp (he hp)
    have h₁ := hbounds _ hm; have h₂ := hbounds _ hl
    apply mem_biUnion.mpr; exact ⟨p.1-p.2,mem_Icc.mpr (by omega),mem_image.mpr ⟨T p,(hT p hp).1,rfl⟩⟩
  have htags : tags.card ≤ (2*Y+1)*J := by
    calc
      tags.card ≤ ∑ r ∈ R, ((bins r).image (fun c => (r,c))).card := card_biUnion_le
      _ ≤ ∑ _ ∈ R, J := sum_le_sum fun r hr => card_image_le.trans (hb r hr)
      _ = _ := by
        have hc : (Y:ℤ)+1- -(Y:ℤ) = ((2*Y+1:ℕ):ℤ) := by push_cast; ring
        simp only [sum_const,nsmul_eq_mul,R,Int.card_Icc,hc,Int.toNat_natCast,Nat.cast_id]
  have hsmall := small_fiber_budget E tags key L hmap
  change E.card ≤ tags.card*L + G.card at hsmall
  have hcost : M.card*(rationalGrid (Q*D) K δ).card*H ≤ M.card*gridCost (Q*D) K*H := by
    gcongr; exact card_rationalGrid_le ..
  have hsize : M.card*(rationalGrid (Q*D) K δ).card*H < G.card := by
    have := Nat.mul_le_mul_right L htags; omega
  refine pairs_on_grid (t:=t) (fun _ hp => he (mem_filter.mp hp).1) ?_ hsize
  intro p hp
  obtain ⟨hpE,hrich⟩ := mem_filter.mp hp
  let r := (key p).1
  let B := F (key p)
  let S := B.image Prod.fst
  have hcell (a : ℤ × ℤ) (ha : a ∈ B) : a ∈ E ∧ a.1-a.2 = r ∧ T a = T p := by
    obtain ⟨ha',hh⟩ := mem_filter.mp ha
    exact ⟨ha',congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  have hstar : ∀ m ∈ S, (m,m-r) ∈ B := by
    intro m hm; obtain ⟨⟨i,j⟩,hh,rfl⟩ := mem_image.mp hm
    have hv : i-j = r := (hcell _ hh).2.1
    simpa only [Prod.fst,show i-r=j by omega] using hh
  have hSm : S ⊆ M := fun m hm => (mem_product.mp (he (hcell _ (hstar m hm)).1)).1
  have hSl : ∀ m ∈ S, m-r ∈ M := fun m hm => (mem_product.mp (he (hcell _ (hstar m hm)).1)).2
  have hcr : S.card = B.card := by
    apply card_image_of_injOn; intro a ha b hb hab
    have ha' := (hcell _ ha).2.1; have hb' := (hcell _ hb).2.1
    exact Prod.ext hab (by omega)
  have hread : ∀ m ∈ S, AlmostInt (2*(Y:ℝ)*w+(Q:ℝ)*(Y:ℝ)^2*ε)
        (((Q:ℝ)*T p)*m*((m-r:ℤ):ℝ) - (-(r:ℝ)*β)) := by
    intro m hm
    have ha := hcell _ (hstar m hm)
    have hm' := hbounds _ (hSm hm); have hl' := hbounds _ (hSl m hm)
    have hd := (hT _ ha.1).2
    rw [ha.2.2] at hd
    have h := quadratic_reading hm'.1 hl'.1 (by exact_mod_cast hm'.2 : (m:ℝ) ≤ Y)
      (by exact_mod_cast hl'.2 : ((m-r:ℤ):ℝ) ≤ Y) hw hε (hrow _ (hSm hm)) (hrow _ (hSl m hm)) hd
    convert h using 2; push_cast; ring
  obtain ⟨q,hq,hqD,hh⟩ := hquad r S ((Q:ℝ)*T p) (-(r:ℝ)*β) hSm hSl (hcr.symm ▸ hrich) hread
  exact diff_on_grid hQ hq hqD hA hδ hres (hT _ hpE).2 hh

/-- An explicit polynomial choice of a density threshold: one eighth of the
average count per possible label (rounded down). -/
def cut (Y P c : ℕ) : ℕ := Y / (8*P*c)

/-- Arithmetic for the two consecutive selections. If the input pair density
is at least `1/P`, use `cut Y P J` for richness and keep *more* than
`cut Y P C` rows, where `C` is the rational/error grid size bound. -/
theorem dense_budget {Y P J C nM nE : ℕ} (hY : 0 < Y) (hcard : nM ≤ Y+1)
    (hdense : Y^2 ≤ P*nE) :
    (2*Y+1)*J*cut Y P J + nM*C*cut Y P C < nE := by
  have h₁ : 8*P*J*cut Y P J ≤ Y := Nat.mul_div_le ..
  have h₂ : 8*P*C*cut Y P C ≤ Y := Nat.mul_div_le ..
  have h₃ : 2*Y+1 ≤ 3*Y := by omega
  have h₄ : nM ≤ 2*Y := by omega
  have hb : 8*P*((2*Y+1)*J*cut Y P J + nM*C*cut Y P C) ≤ 5*Y^2 := by
    calc
      _ = (2*Y+1)*(8*P*J*cut Y P J) + nM*(8*P*C*cut Y P C) := by ring
      _ ≤ (3*Y)*Y + (2*Y)*Y := Nat.add_le_add (Nat.mul_le_mul h₃ h₁) (Nat.mul_le_mul h₄ h₂)
      _ = _ := by ring
  by_contra! h
  have h' := Nat.mul_le_mul_left (8*P) h
  nlinarith [Nat.mul_pos hY hY]

/-- Row with polynomially many hits at a prescribed resolution. For instance
`δ=1/N`, `ε+A ≤ K/N`. Counts are relative to the ambient integer box, even
when the retained indices are all primes. -/
theorem reciprocal_rows_dense (M : Finset ℤ) (E : Finset (ℤ × ℤ)) (bins : ℤ → Finset ℝ)
    (Y P Q J D K : ℕ) (s : ℤ → ℝ) (θ β w ε A δ : ℝ)
    (hM : M ⊆ Icc (0:ℤ) (Y:ℤ)) (he : E ⊆ M ×ˢ M) (hY : 0 < Y) (hdense : Y^2 ≤ P*E.card)
    (hQ : 0 < Q) (hw : 0 ≤ w) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hres : ε+A ≤ (K:ℝ)*δ)
    (hrow : ∀ m ∈ M, AlmostInt w ((Q:ℝ)*m*(s m-(m:ℝ)*θ)-β))
    (hb : ∀ r ∈ Icc (-(Y:ℤ)) (Y:ℤ), (bins r).card ≤ J)
    (hcover : ∀ p ∈ E, ∃ T ∈ bins (p.1-p.2),
      AlmostInt ε ((s p.1-(p.1:ℝ)*θ)-(s p.2-(p.2:ℝ)*θ)-T))
    (hquad : QuadReturn M (cut Y P J) D (2*(Y:ℝ)*w+(Q:ℝ)*(Y:ℝ)^2*ε) A) :
    ∃ b : ℝ, ∃ S ⊆ M, cut Y P (gridCost (Q*D) K) < S.card ∧
      ∀ m ∈ S, AlmostInt δ (s m-(m:ℝ)*θ-b) := by
  have hMcard : M.card ≤ Y+1 := (card_le_card hM).trans (by simp)
  exact reciprocal_rows M E bins Y Q J _ D K _ s θ β w ε A δ hM he hQ hw hε hA hδ hres hrow
    hb hcover hquad (dense_budget hY hMcard hdense)

/- ## The direct ℓ² argument for the pair list

We use the actual integer-shift ambiguity coefficient, with the plus sign in
the exponential. The auxiliary Hilbert space allows *full* shifts on ℤ rather
than truncating already shifted packets to the input box. -/
open scoped ComplexConjugate

/-- Phase-aligned Gram inequality, before any translation identities. -/
theorem gram_cs {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : Finset ι) (a : V) (v : ι → V) :
    (∑ m ∈ M, ‖inner ℂ a (v m)‖)^2 ≤
      ‖a‖^2 * ∑ p ∈ M ×ˢ M, ‖inner ℂ (v p.2) (v p.1)‖ := by
  let u (m : ι) := inner ℂ a (v m)
  let c (m : ι) := conj (u m) / (‖u m‖:ℂ)
  have hc (m : ι) : ‖c m‖ ≤ 1 := by
    simpa only [c,norm_div,Complex.norm_conj,Complex.norm_real,norm_norm] using div_self_le_one ‖u m‖
  have halign (m : ι) : c m * inner ℂ a (v m) = (‖u m‖:ℂ) := by
    change (conj (u m) / (‖u m‖:ℂ))*u m = _
    by_cases h : u m = 0
    · simp [h]
    · rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀]
      exact_mod_cast norm_ne_zero_iff.mpr h
  let z := ∑ m ∈ M, c m • v m
  have hal : ‖inner ℂ a z‖ = ∑ m ∈ M, ‖u m‖ := by
    simp only [z,inner_sum,inner_smul_right,halign,← Complex.ofReal_sum]
    apply Complex.norm_of_nonneg; positivity
  have hself : ‖z‖^2 ≤ ∑ p ∈ M ×ˢ M, ‖inner ℂ (v p.2) (v p.1)‖ := by
    rw [sum_product]
    calc
      ‖z‖^2 = ‖inner ℂ z z‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow]; change ‖z‖^2 = ‖(‖z‖:ℂ)‖^2
        rw [Complex.norm_of_nonneg (norm_nonneg _)]
      _ = ‖∑ i ∈ M, ∑ j ∈ M, inner ℂ (c i • v i) (c j • v j)‖ := by
        simp only [z,sum_inner,inner_sum]; rw [sum_comm]
      _ ≤ ∑ i ∈ M, ∑ j ∈ M, ‖inner ℂ (c i • v i) (c j • v j)‖ :=
        (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)
      _ ≤ _ := by
        apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
        rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,Complex.norm_conj,← norm_inner_symm (v i) (v j)]
        calc
          _ ≤ 1*(1*‖inner ℂ (v i) (v j)‖) := by gcongr <;> exact hc _
          _ = _ := by simp
  change (∑ m ∈ M, ‖u m‖)^2 ≤ _
  rw [←hal]
  calc
    _ ≤ (‖a‖*‖z‖)^2 := by gcongr; exact norm_inner_le_norm ..
    _ = ‖a‖^2 * ‖z‖^2 := mul_pow ..
    _ ≤ _ := by gcongr

private lemma norm_e (y : ℝ) : ‖E773.e y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma e_add (y z : ℝ) : E773.e (y+z) = E773.e y * E773.e z := by
  unfold E773.e; rw [←Complex.exp_add]; congr 1; push_cast; ring

private lemma conj_e (y : ℝ) : conj (E773.e y) = E773.e (-y) := by
  unfold E773.e; rw [←Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

private abbrev Signal : Type := lp (fun _ : ℤ => ℂ) 2

private def packet (a : Signal) (h : ℤ) (s : ℝ) : Signal :=
  ⟨fun z : ℤ => a (z+h) * E773.e (s*z), by
    apply memℓp_gen
    simp only [norm_mul,norm_e,mul_one]
    let f := fun z : ℤ => ‖a z‖ ^ (2:ENNReal).toReal
    have hf : Summable f := (lp.memℓp a).summable (by norm_num)
    exact (Equiv.summable_iff (f:=f) (Equiv.addRight h)).2 hf⟩

private lemma packet_apply (a : Signal) (h z : ℤ) (s : ℝ) :
    packet a h s z = a (z+h) * E773.e (s*z) := rfl

private lemma norm_packet (a : Signal) (h : ℤ) (s : ℝ) : ‖packet a h s‖ = ‖a‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal) a]
  simp only [packet_apply,norm_mul,norm_e,mul_one]
  exact congrArg (fun t : ℝ => t ^ (1/(2:ENNReal).toReal))
    ((Equiv.addRight h).tsum_eq (fun z : ℤ => ‖a z‖ ^ (2:ENNReal).toReal))

private lemma packet_gram (a : Signal) (h k : ℤ) (s t : ℝ) :
    inner ℂ (packet a k t) (packet a h s) =
      E773.e (-((s-t)*(k:ℝ))) * inner ℂ a (packet a (h-k) (s-t)) := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,←tsum_mul_left]
  rw [←(Equiv.addRight k).tsum_eq (fun y : ℤ => E773.e (-((s-t)*(k:ℝ))) *
    inner ℂ (a y) ((packet a (h-k) (s-t)) y))]
  apply tsum_congr; intro z
  change inner ℂ ((packet a k t) z) ((packet a h s) z) =
    E773.e (-((s-t)*(k:ℝ))) * inner ℂ (a (z+k)) ((packet a (h-k) (s-t)) (z+k))
  simp only [RCLike.inner_apply,packet_apply,map_mul,conj_e]
  rw [show z+k+(h-k)=z+h by omega]
  have hph : E773.e (s*z) * E773.e (-(t*z)) =
      E773.e (-((s-t)*(k:ℝ))) * E773.e ((s-t)*((z+k:ℤ):ℝ)) := by
    rw [←e_add,←e_add]; congr 1; push_cast; ring
  linear_combination a (z+h) * conj (a (z+k)) * hph

/-- The actual plus-sign Wigner coefficient, on the integer line, divided by
`N` rather than by the cardinality of the signed support. -/
def wigner (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (h : ℤ) (s : ℝ) : ℂ :=
  (∑ z ∈ B, a (z+h) * conj (a z) * E773.e (s*z)) / (N:ℂ)

private def ofWave (B : Finset ℤ) (a : E773.Wave) (ha : ∀ z ∉ B, a z = 0) : Signal :=
  ⟨a, (memℓp_zero (B.finite_toSet.subset (fun z hz => by by_contra h; exact hz (ha z h)))).of_exponent_ge (by norm_num)⟩

private lemma norm_sq_ofWave (B : Finset ℤ) (a : E773.Wave) (ha : ∀ z ∉ B, a z = 0) :
    ‖ofWave B a ha‖^2 = ∑ z ∈ B, ‖a z‖^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ENNReal).toReal) (ofWave B a ha)
  simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
  rw [h]; apply tsum_eq_sum
  intro z hz; change ‖a z‖^2 = 0; simp [ha z hz]

private lemma inner_packet_eq (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (ha : ∀ z ∉ B, a z = 0)
    (hN : 0 < N) (h : ℤ) (s : ℝ) :
    inner ℂ (ofWave B a ha) (packet (ofWave B a ha) h s) = (N:ℂ) * wigner B N a h s := by
  rw [lp.inner_eq_tsum,wigner, mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)]
  simp only [RCLike.inner_apply,packet_apply]
  change (∑' z : ℤ, a (z+h) * E773.e (s*z) * conj (a z)) = _
  rw [tsum_eq_sum (s:=B) (fun z hz => by simp [ha z hz])]
  apply sum_congr rfl; intro z _; ring

/-- Every ambiguity coefficient is at most the normalized squared ℓ² mass. -/
theorem norm_wigner_le (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (ha : ∀ z ∉ B, a z = 0)
    (hN : 0 < N) (h : ℤ) (s : ℝ) :
    ‖wigner B N a h s‖ ≤ (∑ z ∈ B, ‖a z‖^2)/N := by
  have hh := norm_inner_le_norm (𝕜:=ℂ) (ofWave B a ha) (packet (ofWave B a ha) h s)
  rw [inner_packet_eq B N a ha hN,norm_mul,Complex.norm_of_nonneg hN.le,norm_packet,
    ← sq,norm_sq_ofWave] at hh
  apply (le_div_iff₀ hN).2; rwa [mul_comm]

/-- Direct CS at a fixed physical step `x`. The RHS features true pair
*differences*, not the correlation of a truncated packet or a translated list. -/
theorem wigner_cs (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (ha : ∀ z ∉ B, a z = 0)
    (hN : 0 < N) (M : Finset ℤ) (x : ℤ) (s : ℤ → ℝ) :
    (∑ m ∈ M, ‖wigner B N a (m*x) (s m)‖)^2 ≤
      ((∑ z ∈ B, ‖a z‖^2)/N) * ∑ p ∈ M ×ˢ M, ‖wigner B N a ((p.1-p.2)*x) (s p.1-s p.2)‖ := by
  let u := ofWave B a ha
  let v (m : ℤ) := packet u (m*x) (s m)
  have hcs := gram_cs M u v
  have hone (m : ℤ) : ‖inner ℂ u (v m)‖ = N*‖wigner B N a (m*x) (s m)‖ := by
    rw [inner_packet_eq B N a ha hN,norm_mul,Complex.norm_of_nonneg hN.le]
  have htwo (p : ℤ × ℤ) : ‖inner ℂ (v p.2) (v p.1)‖ =
      N * ‖wigner B N a ((p.1-p.2)*x) (s p.1-s p.2)‖ := by
    dsimp only [v,u]; rw [packet_gram,norm_mul,norm_e,one_mul,←sub_mul,
      inner_packet_eq B N a ha hN,norm_mul,Complex.norm_of_nonneg hN.le]
  simp_rw [hone,htwo,←mul_sum] at hcs
  rw [norm_sq_ofWave] at hcs
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  apply (mul_le_mul_iff_right₀ hN).mp
  nlinarith only [hcs]

/-- Actual pairs at threshold `τ`, including diagonals. -/
def strongPairs (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (M : Finset ℤ)
    (x : ℤ) (s : ℤ → ℝ) (τ : ℝ) : Finset (ℤ × ℤ) :=
  (M ×ˢ M).filter fun p => τ ≤ ‖wigner B N a ((p.1-p.2)*x) (s p.1-s p.2)‖

private lemma light_heavy {ι : Type*} (P : Finset ι) (F : ι → ℝ) (C τ : ℝ)
    (hτ : 0 ≤ τ) (hf : ∀ p ∈ P, F p ≤ C) :
    ∑ p ∈ P, F p ≤ (P.card:ℝ)*τ + ((P.filter fun p => τ ≤ F p).card:ℝ)*C := by
  calc
    _ ≤ ∑ p ∈ P, (τ + if τ ≤ F p then C else 0) := by
      apply sum_le_sum; intro p hp; split_ifs <;> linarith [hf p hp]
    _ = _ := by rw [sum_add_distrib,←sum_filter]; simp

/-- From actual height `η` at all original peaks to many actual difference
peaks at height `η²/(2C)`, where `C` bounds normalized mass. In particular
*both* density and height losses are quadratic at `C=1`. -/
theorem wigner_pairs (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (ha : ∀ z ∉ B, a z = 0)
    (hN : 0 < N) (M : Finset ℤ) (x : ℤ) (s : ℤ → ℝ) (C η : ℝ)
    (hC : 0 < C) (hη : 0 ≤ η) (hmass : (∑ z ∈ B, ‖a z‖^2)/N ≤ C)
    (hh : ∀ m ∈ M, η ≤ ‖wigner B N a (m*x) (s m)‖) :
    η^2 * (M.card:ℝ)^2 ≤ 2*C^2 * ((strongPairs B N a M x s (η^2/(2*C))).card:ℝ) := by
  let τ := η^2/(2*C)
  let P := M ×ˢ M
  let F (p : ℤ × ℤ) := ‖wigner B N a ((p.1-p.2)*x) (s p.1-s p.2)‖
  have hF : ∀ p ∈ P, F p ≤ C := fun p _ => (norm_wigner_le B N a ha hN _ _).trans hmass
  have hs : (M.card:ℝ)*η ≤ ∑ m ∈ M, ‖wigner B N a (m*x) (s m)‖ := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hh
  have hsum : 0 ≤ ∑ p ∈ P, F p := sum_nonneg fun _ _ => norm_nonneg _
  have hcount : (P.card:ℝ) = (M.card:ℝ)^2 := by simp [P,pow_two]
  have hbound : ((M.card:ℝ)*η)^2 ≤ (M.card:ℝ)^2*η^2/2 + C^2*((strongPairs B N a M x s τ).card:ℝ) := by
    calc
      _ ≤ (∑ m ∈ M, ‖wigner B N a (m*x) (s m)‖)^2 := by gcongr
      _ ≤ ((∑ z ∈ B, ‖a z‖^2)/N) * ∑ p ∈ P, F p := wigner_cs B N a ha hN M x s
      _ ≤ C * ∑ p ∈ P, F p := by gcongr
      _ ≤ C * ((P.card:ℝ)*τ + ((P.filter fun p => τ ≤ F p).card:ℝ)*C) :=
        mul_le_mul_of_nonneg_left (light_heavy _ _ _ _ (by dsimp [τ]; positivity) hF) hC.le
      _ = _ := by rw [hcount]; dsimp only [τ,P,F,strongPairs]; field_simp
  nlinarith only [hbound]

/-- Compose the analytic and arithmetic steps. `bad` can include diagonals
and any pairs deleted by an external gap-energy sieve. The lists `bins` here
are for the *physical* Wigner frequencies, before the `rθ` shear. -/
theorem wigner_reciprocal_rows (B : Finset ℤ) (N : ℝ) (a : E773.Wave)
    (ha : ∀ z ∉ B, a z = 0) (hN : 0 < N) (M : Finset ℤ) (x : ℤ) (s : ℤ → ℝ)
    (C η : ℝ) (hC : 0 < C) (hη : 0 ≤ η) (hmass : (∑ z ∈ B, ‖a z‖^2)/N ≤ C)
    (hh : ∀ m ∈ M, η ≤ ‖wigner B N a (m*x) (s m)‖)
    (bad : Finset (ℤ × ℤ)) (bins : ℤ → Finset ℝ) (Y P Q J D K : ℕ) (θ β w ε A δ : ℝ)
    (hM : M ⊆ Icc (0:ℤ) (Y:ℤ)) (hY : 0 < Y)
    (hroom : (Y:ℝ)^2 + (P:ℝ)*bad.card ≤
      (P:ℝ)*(η^2*(M.card:ℝ)^2/(2*C^2)))
    (hQ : 0 < Q) (hw : 0 ≤ w) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hδ : 0 < δ)
    (hres : ε+A ≤ (K:ℝ)*δ)
    (hrow : ∀ m ∈ M, AlmostInt w ((Q:ℝ)*m*(s m-(m:ℝ)*θ)-β))
    (hb : ∀ r ∈ Icc (-(Y:ℤ)) (Y:ℤ), (bins r).card ≤ J)
    (hbins : ∀ p ∈ M ×ˢ M, p ∉ bad → η^2/(2*C) ≤ ‖wigner B N a ((p.1-p.2)*x) (s p.1-s p.2)‖ →
       ∃ T ∈ bins (p.1-p.2), AlmostInt ε (s p.1-s p.2-T))
    (hquad : QuadReturn M (cut Y P J) D (2*(Y:ℝ)*w+(Q:ℝ)*(Y:ℝ)^2*ε) A) :
    ∃ b : ℝ, ∃ S ⊆ M, cut Y P (gridCost (Q*D) K) < S.card ∧
      ∀ m ∈ S, AlmostInt δ (s m-(m:ℝ)*θ-b) ∧ η ≤ ‖wigner B N a (m*x) (s m)‖ := by
  classical
  let τ := η^2/(2*C)
  let G := strongPairs B N a M x s τ
  let E := G \ bad
  let sheared (r : ℤ) := (bins r).image (fun T => T-(r:ℝ)*θ)
  have hE : E ⊆ M ×ˢ M := fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).1
  have hden : Y^2 ≤ P*E.card := by
    have h₁ : η^2*(M.card:ℝ)^2/(2*C^2) ≤ (G.card:ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      rw [mul_comm (G.card:ℝ)]; exact wigner_pairs B N a ha hN M x s C η hC hη hmass hh
    have h₂ : (G.card:ℝ) ≤ (E.card:ℝ)+bad.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=G) (t:=bad))
    have h₃ := hroom.trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg P))
    have hf : (Y:ℝ)^2 ≤ (P:ℝ)*E.card := by linarith
    exact_mod_cast hf
  have hs : ∀ p ∈ E, ∃ T ∈ sheared (p.1-p.2),
      AlmostInt ε ((s p.1-(p.1:ℝ)*θ)-(s p.2-(p.2:ℝ)*θ)-T) := by
    intro p hp
    obtain ⟨T,hT,ht⟩ := hbins p (hE hp) (mem_sdiff.mp hp).2 (mem_filter.mp (mem_sdiff.mp hp).1).2
    refine ⟨T-((p.1-p.2:ℤ):ℝ)*θ,mem_image_of_mem _ hT,?_⟩
    convert ht using 1; push_cast; ring
  obtain ⟨b,S,hS,hcard,h⟩ := reciprocal_rows_dense M E sheared Y P Q J D K s θ β w ε A δ hM hE hY hden
    hQ hw hε hA hδ hres hrow (fun r hr => card_image_le.trans (hb r hr)) hs hquad
  exact ⟨b,S,hS,hcard,fun m hm => ⟨h m hm,hh m (hS hm)⟩⟩

end E773.ReciprocalRows
