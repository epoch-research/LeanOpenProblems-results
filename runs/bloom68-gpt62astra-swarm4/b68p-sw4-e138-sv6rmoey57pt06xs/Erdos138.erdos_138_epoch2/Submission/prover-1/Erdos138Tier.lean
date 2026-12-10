import Submission.Selection
import Submission.Erdos138Quadratic

/-! # Three tiers of color selection for quadratic signature tracks -/

namespace Erdos138.Tier
open Finset
open scoped BigOperators
open Quadratic

abbrev Track (k : ℕ) := Fin k → ℕ × ℕ
def first {k : ℕ} (w : Track k) : Fin k → ℕ := fun i => (w i).1
def second {k : ℕ} (w : Track k) : Fin k → ℕ := fun i => (w i).2
def labels {k : ℕ} (f : Fin k → ℕ) : Finset ℕ := univ.image f
def mult {k : ℕ} (f : Fin k → ℕ) (s : ℕ) : ℕ := (univ.filter (fun i => f i = s)).card
def inds {k : ℕ} (f : Fin k → ℕ) (S : Finset ℕ) : Finset (Fin k) := univ.filter (fun i => f i ∈ S)
def mass {k : ℕ} (f : Fin k → ℕ) (S : Finset ℕ) := (inds f S).card

def light {k : ℕ} (W1 : ℕ) (f : Fin k → ℕ) := (labels f).filter (fun s => mult f s ≤ W1)
def middle {k : ℕ} (W0 W1 : ℕ) (f : Fin k → ℕ) := (labels f).filter (fun s => W1 < mult f s ∧ mult f s ≤ W0)
def heavy {k : ℕ} (W0 : ℕ) (f : Fin k → ℕ) := (labels f).filter (fun s => W0 < mult f s)

def full {k : ℕ} (w : Track k) : Finset (ℕ × ℕ) := univ.image w
def reduce (p : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1, x.2 % p x.1)
def coarse {k : ℕ} (p : ℕ → ℕ) (w : Track k) : Finset (ℕ × ℕ) := (full w).image (reduce p)

def countColor {X : Type*} (S : Finset X) (c : X → Bool) (b : Bool) := (S.filter (fun x => c x = b)).card
def countDiff {X : Type*} (S : Finset X) (c c₀ : X → Bool) := (S.filter (fun x => c x ≠ c₀ x)).card

variable {k : ℕ}
lemma mem_labels (f : Fin k → ℕ) (i : Fin k) : f i ∈ labels f := mem_image_of_mem f (mem_univ _)
lemma mass_eq_sum (f : Fin k → ℕ) (S : Finset ℕ) : mass f S = ∑ s ∈ S, mult f s :=
  (sum_card_fiberwise_eq_card_filter univ S f).symm
lemma mass_le (f : Fin k → ℕ) (S : Finset ℕ) : mass f S ≤ k := by
  simpa [mass] using (inds f S).card_le_univ
lemma mass_labels (f : Fin k → ℕ) : mass f (labels f) = k := by simp [mass, inds, mem_labels]
lemma mass_total {W0 W1 : ℕ} (hW : W1 ≤ W0) (f : Fin k → ℕ) :
    mass f (light W1 f) + mass f (middle W0 W1 f) + mass f (heavy W0 f) = k := by
  refine Eq.trans (b := mass f (labels f)) ?_ (mass_labels f)
  simp only [mass_eq_sum, light, middle, heavy, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  split_ifs <;> omega

lemma card_heavy_le {W r : ℕ} (hW : 0 < W) (h : k ≤ r*W) (f : Fin k → ℕ) : (heavy W f).card ≤ r := by
  apply Nat.le_of_mul_le_mul_right (c := W) _ hW
  calc
    (heavy W f).card * W = ∑ _s ∈ heavy W f, W := by simp
    _ ≤ ∑ s ∈ heavy W f, mult f s := sum_le_sum fun _ hs => (mem_filter.mp hs).2.le
    _ = mass f (heavy W f) := (mass_eq_sum _ _).symm
    _ ≤ _ := (mass_le ..).trans h
lemma card_middle_le {W0 W1 r : ℕ} (hW : 0 < W1) (h : k ≤ r*W1) (f : Fin k → ℕ) : (middle W0 W1 f).card ≤ r := by
  refine (card_le_card ?_).trans (card_heavy_le hW h f)
  intro s hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.1⟩

lemma countColor_mono {X : Type*} {S T : Finset X} (hs : S ⊆ T) (c : X → Bool) (b : Bool) :
    countColor S c b ≤ countColor T c b := card_le_card (filter_subset_filter _ hs)
lemma countColor_le_after {X : Type*} (S : Finset X) (c₀ c : X → Bool) (b : Bool) :
    countColor S c₀ b ≤ countColor S c b + countDiff S c c₀ := by
  classical
  unfold countColor countDiff
  refine (card_le_card (t := S.filter (fun x => c x = b) ∪ S.filter (fun x => c x ≠ c₀ x)) ?_).trans (card_union_le ..)
  intro x hx
  obtain ⟨hx, hx'⟩ := mem_filter.mp hx
  by_cases hh : c x = c₀ x
  · exact mem_union_left _ (mem_filter.mpr ⟨hx, hh.trans hx'⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx, hh⟩)
lemma countColor_image_le {X Y : Type*} [DecidableEq Y] (f : X → Y) (S : Finset X) (c : Y → Bool) (b : Bool) :
    countColor (S.image f) c b ≤ countColor S (fun x => c (f x)) b := by
  unfold countColor
  calc
    ((S.image f).filter _).card ≤ ((S.filter (fun x => c (f x) = b)).image f).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hy, hy'⟩ := mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hy'⟩, rfl⟩
    _ ≤ _ := card_image_le

lemma full_card_le (w : Track k) : (full w).card ≤ k := by simpa [full] using (card_image_le (s := univ) (f := w))
lemma coarse_card_le (p : ℕ → ℕ) (w : Track k) : (coarse p w).card ≤ k := card_image_le.trans (full_card_le w)
lemma keys_full_sub (w : Track k) (S : Finset ℕ) : keys (first w) (second w) S ⊆ full w := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨i,mem_univ _, Prod.eta .. |>.symm⟩
lemma modKeys_coarse_sub (w : Track k) (S : Finset ℕ) (p : ℕ → ℕ) :
    modKeys (first w) (second w) p S ⊆ coarse p w := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨w i, mem_image_of_mem w (mem_univ i), rfl⟩
lemma modKeys_coarse_color_sub (w : Track k) (S : Finset ℕ) (p : ℕ → ℕ) (c : ℕ → Bool) (b : Bool)
    (hc : ∀ s ∈ S, c s = b) : modKeys (first w) (second w) p S ⊆ (coarse p w).filter (fun y => c y.1 = b) := by
  intro y hy
  refine mem_filter.mpr ⟨modKeys_coarse_sub _ _ _ hy, ?_⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact hc _ (mem_filter.mp hi).2

lemma mass_le_two_exact {f g : Fin k → ℕ} {H U : ℕ} {B C : ℕ → ℤ} (hU : 0 < U) (he : Equation f g H U B C) (S : Finset ℕ) :
    mass f S ≤ 2 * (keys f g S).card := by
  apply card_le_mul_card_image (inds f S) 2
  rintro ⟨s,z⟩ _
  apply (card_le_card (filter_subset_filter _ (subset_univ _))).trans
  exact exact_fiber_le_two hU he s z

lemma mass_le_two_mod {f g : Fin k → ℕ} {H U : ℕ} {B C : ℕ → ℤ} {p : ℕ → ℕ} {W q : ℕ}
    (he : Equation f g H U B C) (hp : ∀ s, (p s).Prime) (hkp : ∀ s, k < p s)
    (hbad : ((labels f).filter (fun s => p s ∣ U)).card ≤ q)
    (S : Finset ℕ) (hs : S ⊆ labels f) (hw : ∀ s ∈ S, mult f s ≤ W) :
    mass f S ≤ 2 * (modKeys f g p S).card + q*W := by
  classical
  let D := S.filter (fun s => p s ∣ U)
  let G := S.filter (fun s => ¬ p s ∣ U)
  have hsum : mass f D + mass f G = mass f S := by
    simp only [mass_eq_sum, D, G, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    split_ifs <;> omega
  have hD : mass f D ≤ q * W := calc
    _ = ∑ s ∈ D, mult f s := mass_eq_sum _ _
    _ ≤ ∑ _s ∈ D, W := sum_le_sum fun _ h => hw _ ((mem_filter.mp h).1)
    _ = D.card * W := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset_filter _ hs)).trans hbad)
  have hG : mass f G ≤ 2 * (modKeys f g p S).card := by
    refine (card_le_mul_card_image (inds f G) 2 (f := fun i => (f i, g i % p (f i))) ?_).trans ?_
    · rintro ⟨s,z⟩ hsz
      obtain ⟨t,ht,ht'⟩ := mem_image.mp hsz
      have hts : f t = s := congrArg Prod.fst ht'
      have hn : ¬ p s ∣ U := hts ▸ (mem_filter.mp (mem_filter.mp ht).2).2
      apply (card_le_card ?_).trans (mod_fiber_le_two (hp s) (hkp s) hn he s z)
      intro i hi
      have hf : f i = s := congrArg Prod.fst (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [hf] using (mem_filter.mp hi).2⟩
    · apply Nat.mul_le_mul_left
      apply card_le_card
      apply image_mono
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hi).2).1⟩
  omega

/-- Choose a palette symbol for every primary value, with simultaneous control on the number
of bad occurring labels for any primary word and slope numerator. -/
lemma hashStep (T : Finset (Fin k → ℕ)) (palette : Finset ℕ) (δ : ℝ) (V bbad : ℕ)
    (hn : palette.Nonempty) (hd : 0 ≤ δ)
    (hpal : ∀ u ∈ Icc 1 V, (((palette.filter (· ∣ u)).card : ℕ) : ℝ) ≤ δ * palette.card)
    (hsize : ((T.card:ℝ)*V) * ((k:ℝ)*δ)^bbad < 1) :
    ∃ p : ℕ → ℕ, (∀ s, p s ∈ palette) ∧ ∀ f ∈ T, ∀ u ∈ Icc 1 V,
      ((labels f).filter (fun s => p s ∣ u)).card ≤ bbad := by
  classical
  let E := T ×ˢ Icc 1 V
  have hE : E.card = T.card * V := by simp [E]
  obtain ⟨p, hp, h⟩ := Selection.choose_hash E (fun y => labels y.1) (fun y => palette.filter (· ∣ y.2)) palette k bbad δ hn hd
    (fun i _ => by simpa [labels] using (card_image_le (s := univ) (f := i.1)))
    (fun i hi => by
      rw [inter_eq_left.mpr (filter_subset _ _)]
      exact hpal _ (mem_product.mp hi).2)
    (by simpa [hE] using hsize)
  refine ⟨p, hp, fun f hf u hu => ?_⟩
  have hf' := h (f,u) (mem_product.mpr ⟨hf, hu⟩)
  simpa [hp] using hf'.le

/-- The largest-domain case requires only a split weighted on the primary labels. -/
lemma lightStep (T : Finset (Fin k → ℕ)) (W1 : ℕ) (hW1 : 0 < W1)
    (hsize : 2 * (T.card:ℝ) * Real.exp (-((1/2:ℝ) * ((k:ℝ)/3) / (4*W1))) < 1) :
    ∃ c : ℕ → Bool, ∀ f ∈ T, (k:ℝ)/3 ≤ (mass f (light W1 f):ℝ) → ∀ b : Bool,
      (k:ℝ)/24 ≤ (mass f ((light W1 f).filter (fun s => c s = b)) : ℝ) := by
  classical
  let E := T.filter (fun f => (k:ℝ)/3 ≤ (mass f (light W1 f):ℝ))
  have hE : E.card ≤ T.card := card_filter_le ..
  have h' : 2*(E.card:ℝ) * Real.exp (-((1/2:ℝ) * ((k:ℝ)/3) / (4*W1))) < 1 :=
    lt_of_le_of_lt (by gcongr) hsize
  obtain ⟨c,h,-⟩ := Selection.choose_noisy E (light W1) mult (∅ : Finset Unit) (fun _ => (∅ : Finset ℕ)) (fun _ => false)
    ((k:ℝ)/3) W1 (1/2) 0 0 (by exact_mod_cast hW1) (by positivity) (by norm_num) (by norm_num)
    (fun i _ s hs => by exact_mod_cast (mem_filter.mp hs).2)
    (fun i hi => by simpa [mass_eq_sum] using (mem_filter.mp hi).2)
    (by simp) (by simpa using h')
  refine ⟨c, fun f hf hm b => ?_⟩
  have h'' := h f (mem_filter.mpr ⟨hf,hm⟩) b
  simp only [mass_eq_sum, Nat.cast_sum]
  linarith

/-- Bias the colors of a finite family of keys, letting the low-entropy family of large sets
get many representatives of both colors, while changing strictly fewer than `u` keys on each
of a second (high-entropy) family of size ≤ k sets. -/
lemma noisyStep {X J : Type*} [DecidableEq X] (F : Finset (Finset X)) (J₀ : Finset J) (D : J → Finset X)
    (base : X → Bool) (p : ℝ) (k u : ℕ) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hD : ∀ j ∈ J₀, (D j).card ≤ k)
    (hsize : 2*(F.card:ℝ)*Real.exp (-(p*((k:ℝ)/10)/4)) + (J₀.card:ℝ)*(2:ℝ)^k*p^u < 1) :
    ∃ c : X → Bool, (∀ S ∈ F, (k:ℝ)/10 ≤ (S.card:ℝ) → ∀ b : Bool, p*k/40 ≤ (countColor S c b:ℝ)) ∧
      ∀ j ∈ J₀, countDiff (D j) c base < u := by
  classical
  let E := F.filter (fun S => (k:ℝ)/10 ≤ (S.card:ℝ))
  have hE : E.card ≤ F.card := card_filter_le ..
  obtain ⟨c,h,h'⟩ := Selection.choose_noisy E id (fun _ _ => 1) J₀ D base ((k:ℝ)/10) 1 p k u (by norm_num)
    (by positivity) hp hp' (by simp) (fun i hi => by simpa using (mem_filter.mp hi).2) hD
    (by rw [mul_one]; refine lt_of_le_of_lt ?_ hsize; gcongr)
  refine ⟨c, fun S hS hm b => ?_, h'⟩
  have h'' := h S (mem_filter.mpr ⟨hS,hm⟩) b
  simp only [id_eq, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one] at h''
  unfold countColor
  linarith

/-- The three-tier finite coloring lemma.  It is stated with entropy bounds on the
primary family and raw path list, plus the common quadratic leading term on equal-primary fibers. -/
theorem exists_coloring
    (P : Finset (Track k)) (A R V K Pmax W0 W1 r0 r1 bbad u2 u3 : ℕ)
    (hk : 0 < k) (hW1 : 0 < W1) (hW : W1 ≤ W0)
    (h0 : k ≤ r0 * W0) (h1 : k ≤ r1 * W1)
    (hF : (P.image first).card ≤ A) (hraw : P.card ≤ R)
    (hquad : ∀ w ∈ P, ∃ (H U : ℕ) (B C : ℕ → ℤ), 0 < H ∧ H ≤ k ∧ 0 < U ∧ U ≤ V ∧
      (∀ s, |B s| ≤ (K:ℤ)) ∧ (∀ s, |C s| ≤ (K:ℤ)) ∧ Equation (first w) (second w) H U B C)
    (palette : Finset ℕ) (hn : palette.Nonempty)
    (hpal : ∀ q ∈ palette, q.Prime ∧ k < q ∧ q ≤ Pmax)
    (δ e1 e2 : ℝ) (hδ : 0 ≤ δ) (he1 : 0 < e1) (he1' : e1 ≤ 1/2) (he2 : 0 < e2) (he2' : e2 ≤ 1/2)
    (hbad : ∀ u ∈ Icc 1 V, (((palette.filter (· ∣ u)).card:ℕ):ℝ) ≤ δ * palette.card)
    (hsmallbad : ((bbad * W0 : ℕ):ℝ) ≤ (k:ℝ)/1000)
    (hus2 : (u2:ℝ) ≤ (k:ℝ)/200) (hus3 : (u3:ℝ) ≤ e1*k/100)
    (hh : ((A:ℝ)*V) * ((k:ℝ)*δ)^bbad < 1)
    (hl : 2 * (A:ℝ) * Real.exp (-((1/2:ℝ) * ((k:ℝ)/3) / (4*W1))) < 1)
    (hm : 2 * ((A * (Pmax^3)^r1:ℕ):ℝ) * Real.exp (-(e1*((k:ℝ)/10)/4)) + (R:ℝ)*(2:ℝ)^k*e1^u2 < 1)
    (hf : 2 * ((A * ((k+1)*(V+1)*((2*K+1)^2)^r0):ℕ):ℝ) * Real.exp (-(e2*((k:ℝ)/10)/4)) +
      (R:ℝ)*(2:ℝ)^k*e2^u3 < 1) :
    ∃ c : (ℕ × ℕ) → Bool, ∀ w ∈ P, ∀ b : Bool, ∃ i : Fin k, c (w i) = b := by
  classical
  let T := P.image first
  have hT : T.card ≤ A := hF
  obtain ⟨p, hp, hpBad⟩ := hashStep T palette δ V bbad hn hδ hbad (lt_of_le_of_lt (by gcongr) hh)
  have hpp (s : ℕ) := hpal (p s) (hp s)
  have hposP : 0 < Pmax := (hk.trans (hpp 0).2.1).trans_le (hpp 0).2.2
  obtain ⟨c1, hlight⟩ := lightStep T W1 hW1 (lt_of_le_of_lt (by gcongr) hl)
  let E2 := modFamily T (middle W0 W1) p Pmax
  have hE2 : E2.card ≤ A * (Pmax^3)^r1 :=
    (card_modFamily_le T (middle W0 W1) p Pmax r1 (fun f _ => card_middle_le hW1 h1 f) hposP).trans (by gcongr)
  obtain ⟨c2, hc2mid, hc2flip⟩ := noisyStep E2 P (coarse p) (fun x => c1 x.1) e1 k u2 he1 he1'
    (fun w _ => coarse_card_le p w) (lt_of_le_of_lt (by gcongr) hm)
  let E3 := exactFamily T (heavy W0) V K
  have hE3 : E3.card ≤ A * ((k+1)*(V+1)*((2*K+1)^2)^r0) := by
    refine (card_exactFamily_le T (heavy W0) V K r0 (fun f _ => card_heavy_le (hW1.trans_le hW) h0 f)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  obtain ⟨c3, hc3heavy, hc3flip⟩ := noisyStep E3 P full (fun x => c2 (reduce p x)) e2 k u3 he2 he2'
    (fun w _ => full_card_le w) (lt_of_le_of_lt (by gcongr) hf)
  refine ⟨c3, fun w hw b => ?_⟩
  obtain ⟨H,U,B,C,hH,hHk,hU,hUV,hB,hC,hq⟩ := hquad w hw
  have hT' : first w ∈ T := mem_image_of_mem first hw
  have hbad' := hpBad _ hT' U (mem_Icc.mpr ⟨hU,hUV⟩)
  suffices hColor : 0 < countColor (full w) c3 b by
    obtain ⟨y,hy⟩ := card_pos.mp hColor
    obtain ⟨hy, hcy⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact ⟨i,hcy⟩
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hHeavy : (k:ℝ)/3 ≤ (mass (first w) (heavy W0 (first w)):ℝ)
  · let S := heavy W0 (first w)
    let X := keys (first w) (second w) S
    have hX : X ∈ E3 := mem_exactFamily T _ hT' hH hHk hUV hB hC hq
    have hmass : (k:ℝ)/10 ≤ (X.card:ℝ) := by
      have hbound : (mass (first w) S:ℝ) ≤ 2 * (X.card:ℝ) := by exact_mod_cast mass_le_two_exact hU hq S
      change (k:ℝ)/3 ≤ (mass (first w) S:ℝ) at hHeavy
      linarith
    have hL := hc3heavy X hX hmass b
    have hmono : (countColor X c3 b:ℝ) ≤ (countColor (full w) c3 b:ℝ) := by exact_mod_cast countColor_mono (keys_full_sub w S) c3 b
    have : 0 < (countColor (full w) c3 b:ℝ) := (by positivity : 0 < e2*k/40).trans_le (hL.trans hmono)
    exact_mod_cast this
  · have hBoth : e1*k/40 ≤ (countColor (coarse p w) c2 b:ℝ) := by
      by_cases hMid : (k:ℝ)/3 ≤ (mass (first w) (middle W0 W1 (first w)):ℝ)
      · let S := middle W0 W1 (first w)
        let X := modKeys (first w) (second w) p S
        have hX : X ∈ E2 := mem_modFamily T _ p hT' hH hHk (fun s _ => (hpp s).1)
          (fun s _ => (hpp s).2.1) (fun s _ => (hpp s).2.2) hq
        have hmass : (k:ℝ)/10 ≤ (X.card:ℝ) := by
          have hbound : (mass (first w) S:ℝ) ≤ 2 * (X.card:ℝ) + ((bbad*W0:ℕ):ℝ) := by
            exact_mod_cast mass_le_two_mod hq (fun s => (hpp s).1) (fun s => (hpp s).2.1) hbad' S
              (filter_subset _ _) (fun _ hs => (mem_filter.mp hs).2.2)
          change (k:ℝ)/3 ≤ (mass (first w) S:ℝ) at hMid
          linarith
        have hmono : (countColor X c2 b:ℝ) ≤ (countColor (coarse p w) c2 b:ℝ) := by
          exact_mod_cast countColor_mono (modKeys_coarse_sub w S p) c2 b
        exact (hc2mid X hX hmass b).trans hmono
      · have hlmass : (k:ℝ)/3 ≤ (mass (first w) (light W1 (first w)):ℝ) := by
          have htot := mass_total hW (first w)
          have htot' : (mass (first w) (light W1 (first w)):ℝ) + (mass (first w) (middle W0 W1 (first w)):ℝ) +
              (mass (first w) (heavy W0 (first w)):ℝ) = k := by exact_mod_cast htot
          linarith
        let S := (light W1 (first w)).filter (fun s => c1 s = b)
        let X := modKeys (first w) (second w) p S
        have hmass : (k:ℝ)/24 ≤ (mass (first w) S:ℝ) := hlight _ hT' hlmass b
        have hbound : (mass (first w) S:ℝ) ≤ 2 * (X.card:ℝ) + ((bbad*W0:ℕ):ℝ) := by
          exact_mod_cast mass_le_two_mod hq (fun s => (hpp s).1) (fun s => (hpp s).2.1) hbad' S
            ((filter_subset _ _).trans (filter_subset _ _)) (fun _ hs => ((mem_filter.mp (mem_filter.mp hs).1).2).trans hW)
        have hprev : (X.card:ℝ) ≤ (countColor (coarse p w) (fun x => c1 x.1) b:ℝ) := by
          exact_mod_cast card_le_card (modKeys_coarse_color_sub w S p c1 b (fun _ hs => (mem_filter.mp hs).2))
        have hchange : (countColor (coarse p w) (fun x => c1 x.1) b:ℝ) ≤
            (countColor (coarse p w) c2 b:ℝ) + (countDiff (coarse p w) c2 (fun x => c1 x.1):ℝ) := by
          exact_mod_cast countColor_le_after (coarse p w) (fun x => c1 x.1) c2 b
        have hsmall : (countDiff (coarse p w) c2 (fun x => c1 x.1):ℝ) < (u2:ℝ) := by exact_mod_cast hc2flip w hw
        have hek : e1*(k:ℝ) ≤ (1/2)*(k:ℝ) := by gcongr
        linarith
    have hLift : (countColor (coarse p w) c2 b:ℝ) ≤ (countColor (full w) (fun x => c2 (reduce p x)) b:ℝ) := by
      exact_mod_cast countColor_image_le (reduce p) (full w) c2 b
    have hchange : (countColor (full w) (fun x => c2 (reduce p x)) b:ℝ) ≤ (countColor (full w) c3 b:ℝ) +
        (countDiff (full w) c3 (fun x => c2 (reduce p x)):ℝ) := by
      exact_mod_cast countColor_le_after (full w) (fun x => c2 (reduce p x)) c3 b
    have hsmall : (countDiff (full w) c3 (fun x => c2 (reduce p x)):ℝ) < (u3:ℝ) := by exact_mod_cast hc3flip w hw
    have hkpos : 0 < e1*(k:ℝ) := mul_pos he1 hkr
    have hColor : 0 < (countColor (full w) c3 b:ℝ) := by linarith
    exact_mod_cast hColor

end Erdos138.Tier