import Submission.E773.AnchoredRows

/-! # Rich triad labels yield many actual reciprocal rows

All indices and their multiplicities are retained. The density hypothesis refers
to original triples, not to an unrelated set of frequency bins. -/
noncomputable section
namespace E773.SliceRows
open Finset Reciprocal AnchoredRows

/-- Raw prime-prime-gap labels, in the same order as the ternary chart. -/
abbrev Label := ℕ × ℕ × ℤ

/-- Lift the two axes and put the gap last so that each fixed-gap fiber is a graph. -/
def pack : Label ↪ ((ℤ × ℤ) × ℤ) where
  toFun z := ((z.1,z.2.1),z.2.2)
  inj' := by rintro ⟨m,n,d⟩ ⟨p,q,h'⟩ h; simpa [and_assoc] using h

def DBox (Y : ℕ) := intBox (8*gapH Y)
def ABox (Y : ℕ) := Icc (0:ℤ) Y
def slice (Y : ℕ) (F : Finset Label) (d : ℤ) :=
  (ABox Y ×ˢ ABox Y).filter fun p => (p,d) ∈ F.map pack

/-- Casting the signed axes of a selected cell back to the original naturals is exact. -/
lemma mem_slice {Y : ℕ} {F : Finset Label} {m n d : ℤ} (h : (m,n) ∈ slice Y F d) :
    0 ≤ m ∧ 0 ≤ n ∧ (m.toNat,n.toNat,d) ∈ F := by
  obtain ⟨_,c⟩ := mem_filter.mp h
  obtain ⟨⟨p,q,k⟩,hf,h⟩ := mem_map.mp c
  change (((p:ℤ),(q:ℤ)),k) = ((m,n),d) at h
  cases h
  simpa using hf

/-- Count with unit multiplicity rather than bounding the sum of the degrees. -/
lemma sum_slice {Y : ℕ} (F : Finset Label)
    (hb : ∀ m n d, (m,n,d) ∈ F → m ∈ palette Y ∧ n ∈ palette Y ∧ d ∈ DBox Y) :
    (∑ d ∈ DBox Y, (slice Y F d).card) = F.card := by
  classical
  have hsub : F.map pack ⊆ (ABox Y ×ˢ ABox Y) ×ˢ DBox Y := by
    intro z hz
    obtain ⟨⟨m,n,d⟩,h,hz⟩ := mem_map.mp hz
    subst z
    obtain ⟨hm,hn,hd⟩ := hb m n d h
    have hmem {p : ℕ} (hp : p ∈ palette Y) : (p:ℤ) ∈ ABox Y := by
      apply mem_Icc.mpr
      obtain ⟨_,h⟩ := mem_Icc.mp (mem_filter.mp hp).1
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast h⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨hmem hm,hmem hn⟩,hd⟩
  have he : (((ABox Y ×ˢ ABox Y) ×ˢ DBox Y).filter (fun z => z ∈ F.map pack)) = F.map pack := by
    ext z; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hsub h,h⟩⟩
  calc
    _ = (((ABox Y ×ˢ ABox Y) ×ˢ DBox Y).filter (fun z => z ∈ F.map pack)).card := by
      simp only [slice,card_filter]; rw [sum_comm]; exact (sum_product (ABox Y ×ˢ ABox Y) (DBox Y) (fun z => if z ∈ F.map pack then (1:ℕ) else 0)).symm
    _ = _ := by rw [he,card_map]

lemma dbox_card {Y : ℕ} (hY : 1 ≤ Y) : (DBox Y).card ≤ 17*gapH Y := by
  have hpos : 0 < gapH Y := pow_pos hY _
  simp only [DBox,intBox,Int.card_Icc,Nat.cast_mul,Nat.cast_ofNat]; omega

/-- There are many distinct nonempty gap slices with full two-dimensional density. -/
theorem gap_slices {Y K : ℕ} (hY : 0 < Y) (F : Finset Label)
    (hb : ∀ m n d, (m,n,d) ∈ F → m ∈ palette Y ∧ n ∈ palette Y ∧ d ∈ DBox Y)
    (hd : rootN Y ≤ K*F.card) :
    ∃ I ⊆ DBox Y, gapH Y ≤ (8*K)*I.card ∧ ∀ d ∈ I, Y^2 ≤ (34*K)*(slice Y F d).card := by
  classical
  let a := fun d => (slice Y F d).card
  let I := (DBox Y).filter fun d => Y^2 ≤ (34*K)*a d
  refine ⟨I,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have hA := FromTriads.card_box (Y:=Y) hY (Subset.rfl (s:=ABox Y))
  have ha (d : ℤ) : a d ≤ 4*Y^2 := calc
    _ ≤ (ABox Y ×ˢ ABox Y).card := card_le_card (filter_subset ..)
    _ = (ABox Y).card*(ABox Y).card := card_product ..
    _ ≤ (2*Y)*(2*Y) := Nat.mul_le_mul hA hA
    _ = _ := by ring
  have hsum : ∑ d ∈ DBox Y, ((34*K)*a d) ≤ ∑ d ∈ DBox Y, ((if d ∈ I then 34*K*(4*Y^2) else 0)+Y^2) := by
    apply sum_le_sum; intro d hd
    by_cases h : d ∈ I
    · simp only [if_pos h]; exact (Nat.mul_le_mul_left _ (ha d)).trans (Nat.le_add_right ..)
    · have h' : ¬ Y^2 ≤ (34*K)*a d := fun hi => h (mem_filter.mpr ⟨hd,hi⟩)
      simp only [if_neg h,zero_add]; omega
  have hi : (DBox Y).filter (fun d => d ∈ I) = I := by
    ext d; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [sum_add_distrib,←sum_filter,hi,←mul_sum] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  change 34*K*(∑ d ∈ DBox Y,(slice Y F d).card) ≤ _ at hsum
  rw [sum_slice F hb] at hsum
  have hN : rootN Y = Y^2*gapH Y := by dsimp [rootN,gapH]; ring
  rw [hN] at hd
  apply Nat.le_of_mul_le_mul_left (c:=Y^2) _ (pow_pos hY _)
  nlinarith only [hsum,Nat.mul_le_mul_right (Y^2) (dbox_card hY),Nat.mul_le_mul_left 34 hd]

/-- One bound for every loss in this intermediate. -/
def cost (K : ℕ) := (8*K)*rowCost (34*K)
/-- Sufficient (polynomial) size of the prime scale to use the rectangle lock. -/
def threshold (K : ℕ) := 8*lockCost (34*K)

/-- Unary spectrum readings on the three shifts of an odd triad. -/
def TruePeaks (Y K : ℕ) (F : Finset Label) (a fp fm : Wave) (u : Label → ℝ) : Prop :=
  ∀ m n d, (m,n,d) ∈ F →
    1/(K:ℝ) ≤ ‖WigCut.W Y a (2*(m:ℤ)*n*d) ((m:ℝ)*n*u (m,n,d))‖ ∧
    1/(K:ℝ) ≤ ‖WigCut.W Y fp (((m:ℤ)^2+(n:ℤ)^2)*d) ((-(((m:ℤ)^2+(n:ℤ)^2)/2):ℤ)*u (m,n,d))‖ ∧
    1/(K:ℝ) ≤ ‖WigCut.W Y fm (((n:ℤ)^2-(m:ℤ)^2)*d) ((-(((m:ℤ)^2-(n:ℤ)^2)/2):ℤ)*u (m,n,d))‖

/-- The original labels, axis palette, density and height all survive on the
*same* local `m` sets. All local scale ``costs'' use a single polynomial. -/
abbrev RowOutput (Y K : ℕ) (F : Finset Label) (a : Wave) (u : Label → ℝ) : Prop :=
  ∃ R : Finset (ℤ × ℤ), longU Y ≤ cost K * R.card ∧
    ∃ (M : ℤ×ℤ → Finset ℤ) (Q : ℤ×ℤ → ℕ) (θ β : ℤ×ℤ → ℝ), ∀ r ∈ R,
      0 ≤ r.1 ∧ r.1.natAbs ∈ palette Y ∧ r.2 ≠ 0 ∧ r.2 ∈ DBox Y ∧
      M r ⊆ ABox Y ∧ Y ≤ cost K * (M r).card ∧ 0<Q r ∧ Q r ≤ cost K ∧
      ∀ m ∈ M r, (m.toNat,r.1.toNat,r.2) ∈ F ∧
        1/(K:ℝ) ≤ ‖WigCut.W Y a (m*(2*r.1*r.2)) ((m:ℝ)*r.1*u (m.toNat,r.1.toNat,r.2))‖ ∧
        AlmostInt ((cost K:ℝ)*Y/rootN Y)
          ((Q r:ℝ)*m*((m:ℝ)*r.1*u (m.toNat,r.1.toNat,r.2)-(m:ℝ)*θ r)-β r)

private lemma intOdd {Y m : ℕ} (hY : 5 ≤ Y) (hm : m ∈ palette Y) : Odd (m:ℤ) := by
  obtain ⟨-,hp,hy⟩ := mem_filter.mp hm
  exact_mod_cast hp.odd_of_ne_two (by omega)

private lemma scale_pos {K : ℕ} (hK : 0 < K) : 5 ≤ threshold K := by
  have hp := FromTriadsCross.crossCost_pos (by omega : 1 ≤ 34*K)
  have hl : 0 < lockCost (34*K) := by unfold lockCost; positivity
  dsimp [threshold]; omega

set_option maxHeartbeats 1000000 in
/-- Aggregate the anchored inverse over genuine, sufficiently populated gap slices.
The chosen incoming `u` can vary arbitrarily through the label set. -/
theorem of_true {Y K : ℕ} (F : Finset Label) (a fp fm : Wave) (u : Label → ℝ)
    (hK : 0 < K) (hlarge : threshold K ≤ Y)
    (hb : ∀ m n d, (m,n,d) ∈ F → m ∈ palette Y ∧ n ∈ palette Y ∧ d ≠ 0 ∧ d ∈ DBox Y)
    (hd : rootN Y ≤ K*F.card) (hfp : Supported Y fp) (hfm : Supported Y fm)
    (hup : UnitBound fp) (hum : UnitBound fm) (hpeaks : TruePeaks Y K F a fp fm u) :
    RowOutput Y K F a u := by
  classical
  have hY := (scale_pos hK).trans hlarge
  let k := 34*K
  let B := rowCost k
  have hk : 1 ≤ k := by dsimp [k]; omega
  obtain ⟨I,hI,hdi,hden⟩ := gap_slices (by omega) F
    (fun m n d h => ⟨(hb m n d h).1,(hb m n d h).2.1,(hb m n d h).2.2.2⟩) hd
  let U d m n := u ((m:ℤ).toNat,(n:ℤ).toNat,d)
  have castback {m : ℤ} (hm : 0 ≤ m) : (m.toNat:ℤ) = m := Int.toNat_of_nonneg hm
  have hrec : 1/(k:ℝ) ≤ 1/(K:ℝ) := by
    apply one_div_le_one_div_of_le (by positivity); exact_mod_cast (show K ≤ k by dsimp [k]; omega)
  have hrows (d : ℤ) (hdI : d ∈ I) : Rows Y k (ABox Y) (slice Y F d) (U d) := by
    have hdB : |d| ≤ 8*(gapH Y:ℤ) := by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hI hdI)
      apply abs_le.mpr; constructor <;> first | exact_mod_cast h₁ | exact_mod_cast h₂
    have hodd (m n : ℤ) (h : (m,n) ∈ slice Y F d) : Odd m ∧ Odd n := by
      obtain ⟨hm,hn,h⟩ := mem_slice h
      obtain ⟨hp,hq,-⟩ := hb _ _ _ h
      exact ⟨castback hm ▸ intOdd hY hp,castback hn ▸ intOdd hY hq⟩
    have hpe {m n : ℤ} (h : (m,n) ∈ slice Y F d) := (hpeaks _ _ _ (mem_slice h).2.2).2
    apply of_crossed hlarge hk Subset.rfl Subset.rfl (filter_subset ..)
    apply FromTriadsCross.of_odd_chart (by omega) hk Subset.rfl Subset.rfl (filter_subset ..) (hden d hdI)
      hfp hfm hup hum hdB hodd
    · intro m n h; obtain ⟨hm,hn,_⟩ := mem_slice h
      simpa only [castback hm, castback hn,U] using hrec.trans (hpe h).1
    · intro m n h; obtain ⟨hm,hn,_⟩ := mem_slice h
      simpa only [castback hm, castback hn,U] using hrec.trans (hpe h).2
  choose! Q hQ hQB S hS hSd M θ β hM using hrows
  let R := (ABox Y ×ˢ I).filter fun r => r.1 ∈ S r.2
  have hmem (r : ℤ×ℤ) (hr : r ∈ R) : r.2 ∈ I ∧ r.1 ∈ S r.2 :=
    ⟨(mem_product.mp (mem_filter.mp hr).1).2,(mem_filter.mp hr).2⟩
  have hsize : R.card = ∑ d ∈ I, (S d).card := by
    dsimp [R]; rw [card_filter,sum_product,sum_comm]; apply sum_congr rfl
    intro d hd; rw [←card_filter]; congr 1; ext n
    simp only [mem_filter]; exact ⟨And.right,fun hn => ⟨hS d hd hn,hn⟩⟩
  have hvol : I.card*Y ≤ B*R.card := by
    rw [hsize,mul_sum,show I.card*Y = ∑ _d ∈ I, Y by simp]; exact sum_le_sum hSd
  have hnum : B ≤ cost K := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨R,?_,fun r => M r.2 r.1,fun r => Q r.2,fun r => θ r.2 r.1,fun r => β r.2 r.1,?_⟩
  · have hu : longU Y = gapH Y * Y := by dsimp [longU,gapH]; ring
    rw [hu]; change _ ≤ (8*K*B)*R.card
    nlinarith only [Nat.mul_le_mul_right Y hdi,Nat.mul_le_mul_left (8*K) hvol]
  · intro r hr
    obtain ⟨hdr,hnS⟩ := hmem r hr
    obtain ⟨hdM,hreads⟩ := hM _ hdr _ hnS
    have hg (m : ℤ) (hm : m ∈ M r.2 r.1) := (hreads m hm).1
    have hsub : M r.2 r.1 ⊆ ABox Y := fun m hm => (mem_product.mp (mem_filter.mp (hg m hm)).1).1
    have hex : (M r.2 r.1).Nonempty := by
      apply card_pos.mp; by_contra! hn
      have hz : (M r.2 r.1).card = 0 := by omega
      rw [hz,mul_zero] at hdM; omega
    obtain ⟨m',hm'⟩ := hex
    obtain ⟨_,hn,hmel⟩ := mem_slice (hg m' hm')
    obtain ⟨_,hpr,hdn,hdB⟩ := hb _ _ _ hmel
    have hNat : r.1.natAbs = r.1.toNat := by omega
    refine ⟨hn,hNat ▸ hpr,hdn,hdB,hsub,hdM.trans (Nat.mul_le_mul_right _ hnum),hQ _ hdr,
      (hQB _ hdr).trans hnum,?_⟩
    intro m hm
    obtain ⟨hm₀,hn₀,hF⟩ := mem_slice (hg m hm)
    refine ⟨hF,?_,((hreads m hm).2).mono ?_⟩
    · have hh := (hpeaks _ _ _ hF).1
      have hc (t : ℤ) (ht : 0 ≤ t) : (t.toNat:ℝ) = t := by exact_mod_cast castback ht
      simpa only [hc _ hm₀,hc _ hn₀,castback hm₀,castback hn₀,
        show 2*m*r.1*r.2 = m*(2*r.1*r.2) by ring] using hh
    · gcongr

set_option exponentiation.threshold 65000 in
/-- A pure power of the incoming label cost bounds both outgoing budgets;
this is convenient at a cofinal family of chart parameters. -/
theorem poly {K : ℕ} (hK : 2 ≤ K) : threshold K ≤ K^60000 ∧ cost K ≤ K^60000 := by
  let k := 34*K
  let J := FromTriadsCross.crossCost k
  let L := lockCost k
  have hk₁ : 1 ≤ K := by omega
  have h34 : 34 ≤ K^6 := (by decide : 34 ≤ 2^6).trans (Nat.pow_le_pow_left hK _)
  have hk : k ≤ K^7 := calc
    _ ≤ K^6*K := Nat.mul_le_mul_right K h34
    _ = _ := by ring
  have hj : J ≤ K^691 := calc
    _ = 2^236*k^65 := FromTriadsCross.crossCost_poly _
    _ ≤ K^236*(K^7)^65 := Nat.mul_le_mul (Nat.pow_le_pow_left hK _) (Nat.pow_le_pow_left hk _)
    _ = _ := by rw [←pow_mul, ←pow_add]
  have hL : L ≤ K^5584 := calc
    _ ≤ (K^14*(K^691)^2)^4 := Nat.pow_le_pow_left (Nat.mul_le_mul
      ((by decide : 9216 ≤ 2^14).trans (Nat.pow_le_pow_left hK _)) (Nat.pow_le_pow_left hj _)) _
    _ = _ := by rw [←pow_mul,←pow_add,←pow_mul]
  have h8 : 8 ≤ K^3 := Nat.pow_le_pow_left hK 3
  constructor
  · calc
      _ ≤ K^3*K^5584 := Nat.mul_le_mul h8 hL
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right hk₁ (by decide)
  · calc
      _ ≤ (K^3*K) * (K^12*(K^5584)^10) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h8)
        (Nat.mul_le_mul (show 4096 ≤ K^12 from Nat.pow_le_pow_left hK 12) (Nat.pow_le_pow_left hL _))
      _ ≤ _ := by rw [←pow_succ,←pow_mul,←pow_add,←pow_add]; exact Nat.pow_le_pow_right hk₁ (by decide)

end E773.SliceRows
