import FormalConjecturesUtil

/-!
# Extracting a Boolean group from an almost closed family of permutations

All Hamming distances are unnormalized natural numbers. A lookup on a large
set of rows is extended to a permutation of the entire row set, so that both
composition and inversion preserve explicit bounds on the number of failures.
-/

open Finset

namespace Mid713

noncomputable section

/-- Counting a predicate on a finite type (without a decidability parameter). -/
private def ct {A : Type*} [Fintype A] (p : A → Prop) : ℕ := by
  classical exact #(univ.filter p)

private theorem ct_eq {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    ct p = #(univ.filter p) := by
  unfold ct
  exact congrArg card (filter_congr_decidable _ _ _)

private theorem ct_mono {A : Type*} [Fintype A] {p q : A → Prop}
    (h : ∀ x, p x → q x) : ct p ≤ ct q := by
  classical exact card_le_card (monotone_filter_right _ fun x _ => h x)

private theorem ct_or {A : Type*} [Fintype A] (p q : A → Prop) :
    ct (fun x => p x ∨ q x) ≤ ct p + ct q := by
  classical
  rw [ct_eq (fun x => p x ∨ q x), ct_eq p, ct_eq q, filter_or]
  exact card_union_le _ _

private theorem ct_add_not {A : Type*} [Fintype A] (p : A → Prop) :
    ct p + ct (fun x => ¬ p x) = Fintype.card A := by
  classical
  rw [ct_eq p, ct_eq (fun x => ¬p x), card_filter_add_card_filter_not, card_univ]

private theorem ct_comp_perm {A : Type*} [Fintype A] (p : A → Prop) (e : Equiv.Perm A) :
    ct (fun x => p (e x)) = ct p := by
  classical
  apply card_nbij' e e.symm
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩
  · exact fun x _ => e.symm_apply_apply x
  · exact fun x _ => e.apply_symm_apply x

private theorem ct_subtype {A : Type*} (s : Finset A) (p : A → Prop) [DecidablePred p] :
    ct (fun x : s => p ↑x) = #(s.filter p) := by
  classical
  rw [ct_eq, univ_eq_attach, filter_attach, card_map, card_attach]

private theorem exists_not_of_ct_lt {A : Type*} [Fintype A] {p : A → Prop}
    (h : ct p < Fintype.card A) : ∃ x, ¬p x := by
  classical
  have h' := ct_add_not p
  have hh : 0 < ct (fun x => ¬p x) := by omega
  rw [ct_eq] at hh
  obtain ⟨x, hx⟩ := card_pos.mp hh
  exact ⟨x, (mem_filter.mp hx).2⟩

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Hamming distance is invariant under a common left multiplier. -/
theorem hammingDist_perm_mul_left (g a b : Equiv.Perm X) :
    hammingDist (g * a) (g * b) = hammingDist a b :=
  hammingDist_comp (fun _ => g) fun _ => g.injective

/-- Hamming distance is invariant under a common right multiplier. -/
theorem hammingDist_perm_mul_right (a b g : Equiv.Perm X) :
    hammingDist (a * g) (b * g) = hammingDist a b :=
  calc
    _ = ct (fun x => a (g x) ≠ b (g x)) := (ct_eq _).symm
    _ = ct (fun x => a x ≠ b x) := ct_comp_perm (fun x => a x ≠ b x) g
    _ = _ := ct_eq _

/-- A scaled distance: `D a b ≤ j * card X` means Hamming error at most `j` per mille. -/
private def D (a b : Equiv.Perm X) : ℕ := 1000 * hammingDist a b

private theorem D_comm (a b : Equiv.Perm X) : D a b = D b a := by
  simp only [D, hammingDist_comm b a]

private theorem D_self (a : Equiv.Perm X) : D a a = 0 := by simp [D]

private theorem D_tri (a b c : Equiv.Perm X) : D a c ≤ D a b + D b c := by
  unfold D
  have := hammingDist_triangle a b c
  omega

private theorem D_left (g a b : Equiv.Perm X) : D (g * a) (g * b) = D a b := by
  simp only [D, hammingDist_perm_mul_left]

private theorem D_right (a b g : Equiv.Perm X) : D (a * g) (b * g) = D a b := by
  simp only [D, hammingDist_perm_mul_right]

private theorem D_mul (a b c d : Equiv.Perm X) :
    D (a * c) (b * d) ≤ D a b + D c d := by
  simpa only [D_left, D_right] using D_tri (a*c) (b*c) (b*d)

/-- A (total) permutation of the rows following left multiplication by `w`
except on at most `j` percent of the rows, to Hamming error `j` per mille. -/
private def Traces (R : Finset (Equiv.Perm X)) (w : Equiv.Perm X) (j : ℕ)
    (e : Equiv.Perm R) : Prop :=
  100 * ct (fun x : R => j * Fintype.card X < D (w * (x : Equiv.Perm X)) ↑(e x)) ≤ j * #R

private def Traced (R : Finset (Equiv.Perm X)) (w : Equiv.Perm X) (j : ℕ) : Prop :=
  ∃ e : Equiv.Perm R, Traces R w j e

private theorem traced_mul {R : Finset (Equiv.Perm X)} {v w : Equiv.Perm X} {i j : ℕ}
    (h : Traced R v i) (k : Traced R w j) : Traced R (v * w) (i + j) := by
  classical
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  let B (x : R) := i * Fintype.card X < D (v * (x : Equiv.Perm X)) ↑(f x)
  let C (x : R) := j * Fintype.card X < D (w * (x : Equiv.Perm X)) ↑(g x)
  change 100 * ct B ≤ i * #R at hf
  change 100 * ct C ≤ j * #R at hg
  refine ⟨f*g, ?_⟩
  unfold Traces
  have hbad := ct_mono (p := fun x : R =>
      (i+j) * Fintype.card X < D (v*w * (x : Equiv.Perm X)) ↑((f*g) x))
    (q := fun x => B (g x) ∨ C x) (by
      intro x hx
      by_contra! hn
      obtain ⟨h₁, h₂⟩ := hn
      change ¬i * Fintype.card X < D (v * _) _ at h₁
      change ¬j * Fintype.card X < D (w * _) _ at h₂
      have h₃ := D_tri (v * (w * (x : Equiv.Perm X))) (v * ↑(g x)) ↑(f (g x))
      rw [D_left] at h₃
      simp only [add_mul, mul_assoc, Equiv.Perm.mul_apply] at hx
      omega)
  have hsum := ct_or (fun x => B (g x)) C
  rw [ct_comp_perm] at hsum
  rw [Nat.add_mul i j (#R)]
  omega

private theorem traced_inv {R : Finset (Equiv.Perm X)} {w : Equiv.Perm X} {j : ℕ}
    (h : Traced R w j) : Traced R w⁻¹ j := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f.symm, ?_⟩
  unfold Traces at *
  let p (x : R) := j * Fintype.card X < D (w⁻¹ * (x : Equiv.Perm X)) ↑(f.symm x)
  change 100 * ct p ≤ _
  rw [← ct_comp_perm p f]
  convert hf using 2
  congr 1
  funext x
  dsimp [p]
  rw [f.symm_apply_apply, ← D_left w, mul_inv_cancel_left, D_comm]

private theorem traced_of_lookup {R : Finset (Equiv.Perm X)} (hN : 0 < Fintype.card X)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 500 * Fintype.card X ≤ D x y)
    {r : Equiv.Perm X}
    (hlookup : 99 * #R ≤ 100 * #(R.filter fun x => ∃ y ∈ R, D (r*x) y ≤ Fintype.card X)) :
    Traced R r 1 := by
  classical
  let ok (x : Equiv.Perm X) := ∃ y ∈ R, D (r*x) y ≤ Fintype.card X
  let S := R.filter ok
  have hsub : S ⊆ R := filter_subset ..
  let incl (x : S) : R := ⟨↑x, hsub x.2⟩
  have hl (x : S) : ∃ y : R, D (r*(x : Equiv.Perm X)) ↑y ≤ Fintype.card X := by
    obtain ⟨y,hy,hd⟩ := (mem_filter.mp x.2).2
    exact ⟨⟨y,hy⟩,hd⟩
  choose f hf using hl
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hn : (x : Equiv.Perm X) ≠ ↑y := fun h => hne (Subtype.ext h)
    have hs := hsep _ (hsub x.2) _ (hsub y.2) hn
    have ht := D_tri (r * (x : Equiv.Perm X)) ↑(f x) (r * (y : Equiv.Perm X))
    rw [D_left, D_comm ((f x : R) : Equiv.Perm X) (r * (y : Equiv.Perm X)), hxy] at ht
    have := hf x
    rw [hxy] at this
    have := hf y
    omega
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair incl f
    (fun x y h => Subtype.ext (congrArg (fun z : R => (z : Equiv.Perm X)) h)) hinj
  refine ⟨e, ?_⟩
  have hct := ct_subtype R ok
  have hcomp := ct_add_not (fun x : R => ok ↑x)
  rw [Fintype.card_coe] at hcomp
  have hbad := ct_mono (p := fun x : R => Fintype.card X < D (r*(x : Equiv.Perm X)) ↑(e x))
    (q := fun x => ¬ ok ↑x) (by
      intro x hx ho
      let z : S := ⟨↑x, mem_filter.mpr ⟨x.2, ho⟩⟩
      have hz : incl z = x := rfl
      have hh := hf z
      rw [← he, hz] at hh
      exact (not_lt_of_ge hh) hx)
  unfold Traces
  simp only [one_mul]
  change 99 * #R ≤ 100 * #S at hlookup
  change ct _ = #S at hct
  omega

/-- Two-letter words. -/
private def words (Z : Finset (Equiv.Perm X)) : Finset (Equiv.Perm X) := by
  classical exact univ.filter fun w => ∃ a ∈ Z, ∃ b ∈ Z, w = a * b⁻¹

private theorem mem_words {Z : Finset (Equiv.Perm X)} {w : Equiv.Perm X} :
    w ∈ words Z ↔ ∃ a ∈ Z, ∃ b ∈ Z, w = a * b⁻¹ := by classical simp [words]

private theorem row_mem_words {Z : Finset (Equiv.Perm X)} (hid : 1 ∈ Z)
    {z : Equiv.Perm X} (hz : z ∈ Z) : z ∈ words Z :=
  mem_words.mpr ⟨z,hz,1,hid, by simp⟩

private theorem inv_mem_words {Z : Finset (Equiv.Perm X)} {w : Equiv.Perm X}
    (hw : w ∈ words Z) : w⁻¹ ∈ words Z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_words.mp hw
  exact mem_words.mpr ⟨b,hb,a,ha, by simp⟩

private theorem traced_word {R Z : Finset (Equiv.Perm X)}
    (hz : ∀ z ∈ Z, Traced R z 1) {w : Equiv.Perm X} (hw : w ∈ words Z) : Traced R w 2 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_words.mp hw
  exact traced_mul (hz a ha) (traced_inv (hz b hb))

private theorem D_shared (a b x y : Equiv.Perm X) :
    D a b ≤ D (a*x) y + D (b*x) y := by
  simpa only [D_right, D_comm y (b*x)] using D_tri (a*x) y (b*x)

private theorem D_chain (a b c d : Equiv.Perm X) : D a d ≤ D a b + D b c + D c d := by
  have := D_tri a c d
  have := D_tri a b c
  omega

/-- Testing two words on a common successful input gives either closeness or a gap. -/
private theorem word_gap {R Z : Finset (Equiv.Perm X)} (hR : 0 < #R)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 500 * Fintype.card X ≤ D x y)
    (hw : ∀ w ∈ words Z, Traced R w 2) {a b : Equiv.Perm X}
    (ha : a ∈ words Z) (hb : b ∈ words Z) :
    D a b ≤ 4 * Fintype.card X ∨ 496 * Fintype.card X ≤ D a b := by
  classical
  obtain ⟨f,hf⟩ := hw a ha
  obtain ⟨g,hg⟩ := hw b hb
  let B (x : R) := 2 * Fintype.card X < D (a * (x : Equiv.Perm X)) ↑(f x)
  let C (x : R) := 2 * Fintype.card X < D (b * (x : Equiv.Perm X)) ↑(g x)
  change 100 * ct B ≤ 2 * #R at hf
  change 100 * ct C ≤ 2 * #R at hg
  obtain ⟨x,hx⟩ := exists_not_of_ct_lt (p := fun x => B x ∨ C x) (by
    rw [Fintype.card_coe]; have := ct_or B C; omega)
  obtain ⟨hx₁,hx₂⟩ := not_or.mp hx
  dsimp only [B] at hx₁
  dsimp only [C] at hx₂
  by_cases he : f x = g x
  · left
    have hh := D_shared a b (x : Equiv.Perm X) ↑(f x)
    rw [he] at hh hx₁
    omega
  · right
    have hs := hsep _ (f x).2 _ (g x).2 (fun h => he (Subtype.ext h))
    have hh := D_chain ((f x : R) : Equiv.Perm X) (a * (x : Equiv.Perm X)) (b * ↑x) ↑(g x)
    rw [D_right, D_comm (↑(f x) : Equiv.Perm X) (a * ↑x)] at hh
    omega

/-- Test a four-letter word at an input in `Z` whose output is also in `Z`. -/
private theorem round_product {R Z : Finset (Equiv.Perm X)} (hR : 0 < #R) (hsub : Z ⊆ R)
    (hsize : 99 * #R ≤ 100 * #Z) (hw : ∀ w ∈ words Z, Traced R w 2)
    {a b : Equiv.Perm X} (ha : a ∈ words Z) (hb : b ∈ words Z) :
    ∃ c ∈ words Z, D c (a * b) ≤ 4 * Fintype.card X := by
  classical
  obtain ⟨f,hf⟩ := traced_mul (hw a ha) (hw b hb)
  let B (x : R) := 4 * Fintype.card X < D (a * b * (x : Equiv.Perm X)) ↑(f x)
  let M (x : R) := (x : Equiv.Perm X) ∉ Z
  change 100 * ct B ≤ 4 * #R at hf
  have hmissing : 100 * ct M ≤ #R := by
    have hh := ct_add_not (fun x : R => (x : Equiv.Perm X) ∈ Z)
    change ct _ + ct M = _ at hh
    rw [ct_subtype, Fintype.card_coe] at hh
    have heq : R.filter (· ∈ Z) = Z := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hx => hsub hx)
    rw [heq] at hh
    omega
  obtain ⟨x,hx⟩ := exists_not_of_ct_lt (p := fun x => B x ∨ M x ∨ M (f x)) (by
    rw [Fintype.card_coe]
    have h₁ := ct_or B (fun x => M x ∨ M (f x))
    have h₂ := ct_or M (fun x => M (f x))
    rw [ct_comp_perm] at h₂
    omega)
  obtain ⟨h₁,h₂,h₃⟩ := (not_or.mp hx).imp_right not_or.mp
  have hxZ : (x : Equiv.Perm X) ∈ Z := not_not.mp h₂
  have hyZ : (↑(f x) : Equiv.Perm X) ∈ Z := not_not.mp h₃
  refine ⟨↑(f x) * (x : Equiv.Perm X)⁻¹, mem_words.mpr ⟨_,hyZ,_,hxZ,rfl⟩, ?_⟩
  rw [← D_right _ _ (x : Equiv.Perm X), inv_mul_cancel_right, D_comm]
  exact le_of_not_gt h₁

/-- Representatives for the close classes. Choose a separated subset of maximum size;
the gap improves its covering radius from 250 to 4. -/
private theorem packing (W : Finset (Equiv.Perm X)) (hN : 0 < Fintype.card X)
    (gap : ∀ a ∈ W, ∀ b ∈ W, D a b ≤ 4 * Fintype.card X ∨ 496 * Fintype.card X ≤ D a b) :
    ∃ S ⊆ W,
      (∀ a ∈ S, ∀ b ∈ S, D a b < 250 * Fintype.card X → a = b) ∧
      ∀ w ∈ W, ∃ s ∈ S, D s w ≤ 4 * Fintype.card X := by
  classical
  let sep (T : Finset (Equiv.Perm X)) :=
    ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 250 * Fintype.card X ≤ D a b
  let F := W.powerset.filter sep
  have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp [sep]⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image F Finset.card hF
  obtain ⟨hSW,hsep⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hSW
  refine ⟨S,hsub,fun a ha b hb h => by_contra fun hn => (not_le_of_gt h) (hsep a ha b hb hn), ?_⟩
  intro w hw
  suffices hc : ∃ s ∈ S, D s w < 250 * Fintype.card X by
    obtain ⟨s,hs,hc⟩ := hc
    exact ⟨s,hs,(gap _ (hsub hs) w hw).resolve_right (by omega)⟩
  by_contra! bad
  have hn : w ∉ S := by intro hh; have ht := bad w hh; rw [D_self] at ht; omega
  have hi : insert w S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw hsub), ?_⟩
    intro a ha b hb hab
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact (hab rfl).elim
      · rw [D_comm]; exact bad b hb
    · rcases hb with rfl | hb
      · exact bad a ha
      · exact hsep a ha b hb hab
  have hh := hmax _ hi
  rw [card_insert_of_notMem hn] at hh
  omega

/-- If the product, inverse and unit of a separated model have these small
rounding errors, the rounded operations satisfy the group laws *exactly*. -/
@[instance_reducible] private def roundedGroup {A : Type*} [One A] [Mul A] [Inv A] (p : A → Equiv.Perm X)
    (hN : 0 < Fintype.card X) (sep : ∀ a b, D (p a) (p b) < 250 * Fintype.card X → a = b)
    (hu : D (p 1) 1 ≤ 4 * Fintype.card X)
    (hm : ∀ a b, D (p (a*b)) (p a * p b) ≤ 8 * Fintype.card X)
    (hi : ∀ a, D (p a⁻¹) (p a)⁻¹ ≤ 4 * Fintype.card X) : Group A := by
  apply Group.ofLeftAxioms
  · intro a b c
    apply sep
    have hl := D_tri (p (a*b*c)) (p (a*b) * p c) (p a * p b * p c)
    rw [D_right] at hl
    have hr := D_tri (p (a*(b*c))) (p a * p (b*c)) (p a * (p b * p c))
    rw [D_left, ← mul_assoc (p a)] at hr
    have hh := D_tri (p (a*b*c)) (p a * p b * p c) (p (a*(b*c)))
    rw [D_comm (p a * p b * p c) (p (a*(b*c)))] at hh
    have := hm a b
    have := hm (a*b) c
    have := hm b c
    have := hm a (b*c)
    omega
  · intro a
    apply sep
    have hh := D_tri (p (1*a)) (p 1 * p a) ((1 : Equiv.Perm X) * p a)
    rw [D_right, one_mul] at hh
    have := hm 1 a
    omega
  · intro a
    apply sep
    have hh := D_chain (p (a⁻¹*a)) (p a⁻¹ * p a) ((p a)⁻¹ * p a) (p 1)
    rw [D_right, inv_mul_cancel, D_comm (1 : Equiv.Perm X) (p 1)] at hh
    have := hm a⁻¹ a
    have := hi a
    omega

/-- Good input/output pairs from different separated representatives are disjoint.
Count those pairs in `R × R` to bound the size of the model. -/
private theorem packing_card_bound {R S : Finset (Equiv.Perm X)} (hN : 0 < Fintype.card X)
    (hR : 0 < #R) (sep : ∀ a b : S, D (a : Equiv.Perm X) ↑b < 250 * Fintype.card X → a = b)
    (trace : ∀ s : S, Traced R ↑s 2) : 98 * #S ≤ 100 * #R := by
  classical
  choose f hf using trace
  let B (s : S) (x : R) := 2 * Fintype.card X < D ((s : Equiv.Perm X) * (x : Equiv.Perm X)) ((f s x : R) : Equiv.Perm X)
  let T (s : S) := (univ : Finset R).filter fun x => ¬ B s x
  have size (s : S) : 98 * #R ≤ 100 * #(T s) := by
    have hb := hf s
    change 100 * ct (B s) ≤ 2 * #R at hb
    have ht := ct_add_not (B s)
    rw [ct_eq (fun x => ¬B s x), Fintype.card_coe] at ht
    change ct (B s) + #(T s) = #R at ht
    omega
  let pair : (Σ s : S, T s) → R × R := fun ⟨s,x⟩ => (↑x, f s ↑x)
  have hinj : Function.Injective pair := by
    rintro ⟨s,⟨x,hx⟩⟩ ⟨t,⟨y,hy⟩⟩ h
    change (x, f s x) = (y, f t y) at h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    have hx' : ¬ B s x := (mem_filter.mp hx).2
    have hy' : ¬ B t x := (mem_filter.mp hy).2
    dsimp only [B] at hx' hy'
    have ht := D_shared (s : Equiv.Perm X) ↑t ↑x ↑(f s x)
    rw [he] at ht hx'
    obtain rfl := sep s t (by omega)
    rfl
  have hc := Fintype.card_le_of_injective pair hinj
  simp only [Fintype.card_sigma, Fintype.card_coe, Fintype.card_prod] at hc
  apply Nat.le_of_mul_le_mul_right (c := #R) _ hR
  calc
    98 * #S * #R = ∑ _s : S, 98 * #R := by simp; ring
    _ ≤ ∑ s : S, 100 * #(T s) := sum_le_sum fun s _ => size s
    _ = 100 * ∑ s : S, #(T s) := (mul_sum ..).symm
    _ ≤ 100 * (#R * #R) := Nat.mul_le_mul_left _ hc
    _ = _ := (mul_assoc ..).symm

/-- Each good row has its own representative, and its square rounds to the unit. -/
private theorem square_rows {R Z S : Finset (Equiv.Perm X)} [One S] [Mul S]
    (hN : 0 < Fintype.card X) (hsub : Z ⊆ R)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 500 * Fintype.card X ≤ D x y)
    (hinv : ∀ z ∈ Z, D (z*z) 1 ≤ Fintype.card X)
    (sep : ∀ a b : S, D (a : Equiv.Perm X) ↑b < 250 * Fintype.card X → a = b)
    (hu : D ((1 : S) : Equiv.Perm X) 1 ≤ 4 * Fintype.card X)
    (hm : ∀ a b : S, D (↑(a*b) : Equiv.Perm X) (↑a * ↑b) ≤ 8 * Fintype.card X)
    (f : Z → S) (hf : ∀ z, D (↑(f z) : Equiv.Perm X) ↑z ≤ 4 * Fintype.card X) :
    #Z ≤ #(univ.filter fun x : S => x*x = 1) := by
  classical
  have inj : Function.Injective f := by
    intro a b hab
    by_contra hn
    have hs := hsep _ (hsub a.2) _ (hsub b.2) (fun h => hn (Subtype.ext h))
    have hh := D_tri (a : Equiv.Perm X) ↑(f a) ↑b
    rw [D_comm (a : Equiv.Perm X) (↑(f a)), hab] at hh
    have ha := hf a
    rw [hab] at ha
    have := hf b
    omega
  have sq (z : Z) : f z * f z = 1 := by
    apply sep
    have hh := D_chain ((f z * f z : S) : Equiv.Perm X) ((f z : Equiv.Perm X) * ↑(f z))
      ((z : Equiv.Perm X) * ↑z) 1
    have ht := D_tri ((f z * f z : S) : Equiv.Perm X) 1 ((1 : S) : Equiv.Perm X)
    rw [D_comm (1 : Equiv.Perm X) (↑(1 : S))] at ht
    have := D_mul (↑(f z) : Equiv.Perm X) ↑z ↑(f z) ↑z
    have := hf z
    have := hm (f z) (f z)
    have := hinv _ z.2
    omega
  let g (z : Z) : {x : S // x*x = 1} := ⟨f z, sq z⟩
  have hc := Fintype.card_le_of_injective g (fun a b hab => inj (congrArg Subtype.val hab))
  rw [Fintype.card_coe Z, Fintype.card_subtype] at hc
  exact hc

/-- Assemble the finite group on a packed set of representatives. -/
private theorem group_model {R Z : Finset (Equiv.Perm X)} (hN : 0 < Fintype.card X)
    (hR : 0 < #R) (hid : 1 ∈ Z) (hsub : Z ⊆ R) (hsize : 99 * #R ≤ 100 * #Z)
    (hsep : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 500 * Fintype.card X ≤ D x y)
    (hinv : ∀ z ∈ Z, D (z*z) 1 ≤ Fintype.card X) (hz : ∀ z ∈ Z, Traced R z 1) :
    ∃ (S : Finset (Equiv.Perm X)) (G : Group S), letI := G
      98 * #S ≤ 100 * #R ∧ #Z ≤ #(univ.filter fun x : S => x*x = 1) := by
  classical
  have trace : ∀ w ∈ words Z, Traced R w 2 := fun _ => traced_word hz
  obtain ⟨S,hSW,hs,hc⟩ := packing (words Z) hN (fun _ ha _ hb => word_gap hR hsep trace ha hb)
  have sep (a b : S) : D (a : Equiv.Perm X) ↑b < 250 * Fintype.card X → a = b :=
    fun h => Subtype.ext (hs _ a.2 _ b.2 h)
  have hcard := packing_card_bound hN hR sep (fun s => trace _ (hSW s.2))
  have cover (w : Equiv.Perm X) (hw : w ∈ words Z) : ∃ a : S, D (a : Equiv.Perm X) w ≤
      4 * Fintype.card X := by
    obtain ⟨a,ha,hd⟩ := hc w hw
    exact ⟨⟨a,ha⟩,hd⟩
  obtain ⟨u,hu⟩ := cover 1 (row_mem_words hid hid)
  have invs (a : S) := cover (a : Equiv.Perm X)⁻¹ (inv_mem_words (hSW a.2))
  choose iv hi using invs
  have muls (a b : S) : ∃ c : S, D (c : Equiv.Perm X) (↑a * ↑b) ≤ 8 * Fintype.card X := by
    obtain ⟨w,hw,hd⟩ := round_product hR hsub hsize trace (hSW a.2) (hSW b.2)
    obtain ⟨c,hc'⟩ := cover w hw
    have ht := D_tri (c : Equiv.Perm X) w (↑a * ↑b)
    exact ⟨c, by omega⟩
  choose op hm using muls
  let : One S := ⟨u⟩
  let : Inv S := ⟨iv⟩
  let : Mul S := ⟨op⟩
  let G : Group S := roundedGroup (fun a : S => (a : Equiv.Perm X)) hN sep hu hm hi
  refine ⟨S,G,hcard,?_⟩
  have rows (z : Z) := cover ↑z (row_mem_words hid z.2)
  choose f hf using rows
  exact square_rows hN hsub hsep hinv sep hu hm f hf

/-- More than three quarters of a finite group cannot have square one unless
all elements do. Four translates have a common good input: this shows that
any square-identity element commutes with every element. -/
theorem all_square_one_of_three_quarters {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (h : 3 * Fintype.card G < 4 * #(univ.filter fun g : G => g*g = 1)) : ∀ g : G, g*g = 1 := by
  classical
  let B (g : G) := g*g ≠ 1
  have hbad : 4 * ct B < Fintype.card G := by
    have hh := ct_add_not (fun g : G => g*g = 1)
    rw [ct_eq (fun g : G => g*g = 1)] at hh
    change _ + ct B = _ at hh
    omega
  have shift (a : G) : ct (fun y => B (a*y)) = ct B := ct_comp_perm B (Equiv.mulLeft a)
  have four (a b : G) : ∃ y : G, y*y = 1 ∧ (a*y)*(a*y) = 1 ∧ (b*y)*(b*y) = 1 ∧
      (a*(b*y))*(a*(b*y)) = 1 := by
    obtain ⟨y,hy⟩ := exists_not_of_ct_lt
      (p := fun y => B y ∨ B (a*y) ∨ B (b*y) ∨ B ((a*b)*y)) (by
        have h₁ := ct_or B (fun y => B (a*y) ∨ B (b*y) ∨ B ((a*b)*y))
        have h₂ := ct_or (fun y => B (a*y)) (fun y => B (b*y) ∨ B ((a*b)*y))
        have h₃ := ct_or (fun y => B (b*y)) (fun y => B ((a*b)*y))
        rw [shift] at h₂
        rw [shift, shift] at h₃
        omega)
    exact ⟨y, by simpa only [not_or, B, ne_eq, not_not, mul_assoc a b y] using hy⟩
  have comm (a b : G) (ha : a*a = 1) (hb : b*b = 1) (hab : (a*b)*(a*b) = 1) : Commute a b := by
    show a*b = b*a
    calc
      a*b = (a*b)⁻¹ := (inv_eq_of_mul_eq_one_right hab).symm
      _ = b*a := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right ha]
  have central (a : G) (ha : a*a = 1) (b : G) : Commute a b := by
    obtain ⟨y,hy,hay,hby,haby⟩ := four a b
    have h₁ := comm a y ha hy hay
    have h₂ := comm a (b*y) ha hby haby
    simpa only [mul_inv_cancel_right] using h₂.mul_right h₁.inv_right
  intro g
  obtain ⟨y,hy,_,hgy,_⟩ := four 1 g
  have hi := inv_eq_of_mul_eq_one_right hgy
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hy] at hi
  have hg : g⁻¹ = g := mul_left_cancel (hi.trans (central y hy g).eq.symm)
  simpa only [hg] using inv_mul_cancel g

/-- Cardinality consequence of the three-quarters criterion, including the trivial group. -/
theorem card_power_two_of_many_involutions {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (h : 3 * Fintype.card G < 4 * #(univ.filter fun g : G => g*g = 1)) :
    ∃ k : ℕ, Fintype.card G = 2^k := by
  have hs := all_square_one_of_three_quarters h
  have hp : IsPGroup 2 G := fun g => ⟨1, by simpa only [pow_one, pow_two] using hs g⟩
  simpa only [Nat.card_eq_fintype_card] using hp.exists_card_eq

/-- Finite group/exponent extraction from separated, almost closed permutations.
The conclusion concerns the number of rows, not the size of their underlying space. -/
theorem power_two_of_almost_closed {X : Type*} [Fintype X] [DecidableEq X]
    (R Z : Finset (Equiv.Perm X)) (hN : 0 < Fintype.card X) (hR : 0 < #R)
    (hid : 1 ∈ Z) (hsub : Z ⊆ R) (hsize : 99 * #R ≤ 100 * #Z)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Fintype.card X ≤ 2 * hammingDist r s)
    (hinv : ∀ r ∈ Z, 1000 * hammingDist (r*r) (1 : Equiv.Perm X) ≤ Fintype.card X)
    (hprod : ∀ r ∈ Z, 99 * #R ≤ 100 * #(R.filter fun x =>
      ∃ y ∈ R, 1000 * hammingDist (r*x : Equiv.Perm X) y ≤ Fintype.card X)) :
    ∃ k : ℕ, 9 * #R ≤ 10 * 2^k ∧ 9 * 2^k ≤ 10 * #R := by
  classical
  have sep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → 500 * Fintype.card X ≤ D r s := by
    intro r hr s hs hn
    have := hsep r hr s hs hn
    unfold D
    omega
  have trace : ∀ r ∈ Z, Traced R r 1 := fun r hr => traced_of_lookup hN sep (hprod r hr)
  obtain ⟨S,G,hS⟩ := group_model hN hR hid hsub hsize sep hinv trace
  let : Group S := G
  obtain ⟨hu,hz⟩ := hS
  let K := univ.filter fun q : S => q*q = 1
  change #Z ≤ #K at hz
  have hd : 3 * Fintype.card S < 4 * #K := by rw [Fintype.card_coe]; omega
  obtain ⟨k,hk⟩ := card_power_two_of_many_involutions hd
  rw [Fintype.card_coe] at hk
  have hlo : #K ≤ #S := (card_le_univ K).trans_eq (Fintype.card_coe S)
  exact ⟨k, by omega, by omega⟩

end
end Mid713
