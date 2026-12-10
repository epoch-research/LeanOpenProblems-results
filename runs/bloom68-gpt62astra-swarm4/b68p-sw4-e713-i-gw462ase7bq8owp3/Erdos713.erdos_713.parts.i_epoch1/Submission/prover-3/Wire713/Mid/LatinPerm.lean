import FormalConjecturesUtil

/-!
# Strict opposite-diagonal symmetry in a nearly full partial Latin table

Rows are given as permutations, but a cell need not be filled: neither column
properness nor the rectangle rule is required at the missing cells.  All error
bounds, including the averaging argument, use integer counts.
-/

open Finset

namespace Mid713

noncomputable section

namespace LatinPermProof

/-- Count witnesses without carrying a decidability parameter. -/
private def ct {A : Type*} [Fintype A] (P : A → Prop) : ℕ := by
  classical exact #(univ.filter P)

private lemma ct_eq {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    ct P = #(univ.filter P) := by
  unfold ct
  exact congrArg card (filter_congr_decidable _ _ _)

private lemma ct_mono {A : Type*} [Fintype A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : ct P ≤ ct Q := by
  classical exact card_le_card (monotone_filter_right _ fun a _ => h a)

private lemma ct_or {A : Type*} [Fintype A] (P Q : A → Prop) :
    ct (fun a => P a ∨ Q a) ≤ ct P + ct Q := by
  classical
  rw [ct_eq (fun a => P a ∨ Q a), ct_eq P, ct_eq Q, filter_or]
  exact card_union_le _ _

private lemma ct_notMem {A : Type*} [Fintype A] (s : Finset A) :
    ct (fun a => a ∉ s) = Fintype.card A - #s := by
  classical rw [ct_eq, filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ]

private lemma ct_compl {A : Type*} [Fintype A] (P : A → Prop) :
    ct P + ct (fun a => ¬P a) = Fintype.card A := by
  classical rw [ct_eq P, ct_eq (fun a => ¬P a), card_filter_add_card_filter_not, card_univ]

private lemma ct_perm {A : Type*} [Fintype A] (P : A → Prop) (e : Equiv.Perm A) :
    ct (fun a => P (e a)) = ct P := by
  classical
  apply card_nbij' e e.symm
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  · exact fun a ha => mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp ha).2⟩
  · exact fun a _ => e.symm_apply_apply a
  · exact fun a _ => e.apply_symm_apply a

variable {X I : Type*} [Fintype X] [DecidableEq X]

/-- Unnormalized Hamming distance between two permutations. -/
private abbrev hd (p q : Equiv.Perm X) := hammingDist p q

private lemma ct_hd (p q : Equiv.Perm X) : ct (fun x => p x ≠ q x) = hd p q := ct_eq _

private lemma hd_left (g p q : Equiv.Perm X) : hd (g*p) (g*q) = hd p q :=
  hammingDist_comp (fun _ => g) fun _ => g.injective

private lemma hd_right (p q g : Equiv.Perm X) : hd (p*g) (q*g) = hd p q := by
  rw [← ct_hd, ← ct_hd p q]
  exact ct_perm (fun x => p x ≠ q x) g

private lemma hd_inv (p : Equiv.Perm X) : hd p p⁻¹ = hd (p*p) 1 := by
  simpa only [inv_mul_cancel] using (hd_right p p⁻¹ p).symm

private lemma hd_tri (a b c : Equiv.Perm X) : hd a c ≤ hd a b + hd b c :=
  hammingDist_triangle a b c

/-- On two full rows of a test rectangle, strict symmetry gives `d (d b) = b`.
There are just four ways to touch a missing entry; `d` permutes the columns. -/
private lemma relative_square (f : I → Equiv.Perm X) (S : I → Finset X)
    (hmiss : ∀ i, 10^16 * (Fintype.card X - #(S i)) ≤ Fintype.card X)
    (hrect : ∀ i j b c, b ∈ S i ∩ S j → c ∈ S i ∩ S j →
      f i b = f j c → f i c = f j b) (i j : I) :
    let d := (f j)⁻¹ * f i
    10^16 * hd (d*d) 1 ≤ 4 * Fintype.card X := by
  classical
  let d := (f j)⁻¹ * f i
  change 10^16 * hd (d*d) 1 ≤ _
  let B (b : X) := b ∉ S i ∨ b ∉ S j
  have hB := ct_or (fun b => b ∉ S i) (fun b => b ∉ S j)
  change ct B ≤ _ at hB
  rw [ct_notMem, ct_notMem] at hB
  have h2 := ct_or B (fun b => B (d b))
  rw [ct_perm] at h2
  have hh : hd (d*d) 1 ≤ ct (fun b => B b ∨ B (d b)) := by
    rw [← ct_hd]
    apply ct_mono
    intro b hb
    by_contra! hn
    have hb₁ : b ∈ S i ∩ S j := mem_inter.mpr (by simpa [B] using hn.1)
    have hb₂ : d b ∈ S i ∩ S j := mem_inter.mpr (by simpa [B] using hn.2)
    have hlookup : f i b = f j (d b) := by simp [d, Equiv.Perm.mul_apply]
    have he := hrect i j b (d b) hb₁ hb₂ hlookup
    apply hb
    change (f j)⁻¹ (f i (d b)) = b
    simp [he]
  have := hmiss i
  have := hmiss j
  omega

private lemma row_sep (f : I → Equiv.Perm X) (S : I → Finset X)
    (hmiss : ∀ i, 10^16 * (Fintype.card X - #(S i)) ≤ Fintype.card X)
    (hproper : ∀ i j b, b ∈ S i ∩ S j → f i b = f j b → i = j)
    {i j : I} (hne : i ≠ j) : Fintype.card X ≤ 2 * hd (f i) (f j) := by
  classical
  have h := ct_mono (P := fun b => f i b = f j b) (Q := fun b => b ∉ S i ∨ b ∉ S j) (by
    intro b hb
    by_contra! hn
    exact hne (hproper i j b (mem_inter.mpr hn) hb))
  have hu := ct_or (fun b => b ∉ S i) (fun b => b ∉ S j)
  rw [ct_notMem, ct_notMem] at hu
  have hc := ct_compl (fun b => f i b = f j b)
  change _ + ct (fun b => f i b ≠ f j b) = _ at hc
  rw [ct_hd] at hc
  have := hmiss i
  have := hmiss j
  omega

/-- Near involutivity for the two normalized rows and their relative permutation
controls their commutator. -/
private lemma row_comm (r s : Equiv.Perm X)
    (hr : 10^16 * hd (r*r) 1 ≤ 4 * Fintype.card X)
    (hs : 10^16 * hd (s*s) 1 ≤ 4 * Fintype.card X)
    (hrs : let d := r⁻¹*s; 10^16 * hd (d*d) 1 ≤ 4 * Fintype.card X) :
    10^16 * hd (r*s) (s*r) ≤ 12 * Fintype.card X := by
  change 10^16 * hd ((r⁻¹*s)*(r⁻¹*s)) 1 ≤ _ at hrs
  rw [← hd_inv] at hr hs hrs
  rw [mul_inv_rev, inv_inv] at hrs
  have h₁ := hd_tri (r*s) (r⁻¹*s) (s*r)
  have h₂ := hd_tri (r⁻¹*s) (s⁻¹*r) (s*r)
  rw [hd_right] at h₁ h₂
  have hsym : hd s⁻¹ s = hd s s⁻¹ := hammingDist_comm _ _
  omega

private lemma product_comm (r s u : Equiv.Perm X)
    (hr : 10^16 * hd (r*u) (u*r) ≤ 12 * Fintype.card X)
    (hs : 10^16 * hd (s*u) (u*s) ≤ 12 * Fintype.card X) :
    1000000000 * hd ((r*s)*u) (u*(r*s)) ≤ Fintype.card X := by
  have h := hd_tri (r*(s*u)) (r*(u*s)) (u*(r*s))
  rw [hd_left, ← mul_assoc r u s, ← mul_assoc u r s, hd_right, ← mul_assoc r s u] at h
  rw [mul_assoc u r s] at h
  omega

/-- Relabeling all symbols by the inverse of *any* chosen row leaves relative
permutations unchanged and makes each row itself nearly involutive. -/
private lemma normalized_estimates (f : I → Equiv.Perm X) (S : I → Finset X) (o : I)
    (hmiss : ∀ i, 10^16 * (Fintype.card X - #(S i)) ≤ Fintype.card X)
    (hproper : ∀ i j b, b ∈ S i ∩ S j → f i b = f j b → i = j)
    (hrect : ∀ i j b c, b ∈ S i ∩ S j → c ∈ S i ∩ S j →
      f i b = f j c → f i c = f j b) :
    let g := fun i => (f o)⁻¹ * f i
    (∀ i j b, b ∈ S i ∩ S j → g i b = g j b → i = j) ∧
    (∀ i, 10^16 * hd (g i * g i) 1 ≤ 4 * Fintype.card X) ∧
    (∀ i j, 10^16 * hd (g i * g j) (g j * g i) ≤ 12 * Fintype.card X) := by
  let g := fun i => (f o)⁻¹ * f i
  have hsq (i : I) : 10^16 * hd (g i * g i) 1 ≤ 4 * Fintype.card X :=
    relative_square f S hmiss hrect i o
  refine ⟨fun i j b hb he => hproper i j b hb ((f o)⁻¹.injective he), hsq, ?_⟩
  intro i j
  apply row_comm _ _ (hsq i) (hsq j)
  have hrel : (g i)⁻¹ * g j = (f i)⁻¹ * f j := by simp [g, mul_assoc]
  change 10^16 * hd (((g i)⁻¹ * g j) * ((g i)⁻¹ * g j)) 1 ≤ _
  rw [hrel]
  exact relative_square f S hmiss hrect j i

/-- Transpose an incidence count by summing its indicator in the other order. -/
private lemma mass_swap {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop) :
    (∑ a, ct (P a)) = ∑ b, ct (fun a => P a b) := by
  classical
  simp_rw [ct_eq, card_filter]
  exact sum_comm

private lemma mass_bound {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop)
    {k m : ℕ} (h : ∀ a, k * ct (P a) ≤ m) :
    k * (∑ b, ct (fun a => P a b)) ≤ Fintype.card A * m := by
  rw [← mass_swap P, mul_sum]
  exact (sum_le_sum fun a _ => h a).trans_eq (by simp)

/-- The elementary counting form of Markov's inequality. -/
private lemma heavy_mass {B : Type*} [Fintype B] (W : B → ℕ) (n k : ℕ) :
    ct (fun b => n < k * W b) * n ≤ k * ∑ b, W b := by
  classical
  let H := univ.filter fun b => n < k * W b
  rw [ct_eq]
  calc
    #H * n ≤ ∑ b ∈ H, k * W b := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using H.card_nsmul_le_sum (fun b => k * W b) n
        (fun b hb => le_of_lt (mem_filter.mp hb).2)
    _ ≤ ∑ b, k * W b := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := (mul_sum ..).symm

private lemma rare_heavy_fibers {A B : Type*} [Fintype A] [Fintype B]
    (P : A → B → Prop) (hn : 0 < Fintype.card A) {l k : ℕ}
    (h : ∀ a, (l*k) * ct (P a) ≤ Fintype.card B) :
    l * ct (fun b => Fintype.card A < k * ct (fun a => P a b)) ≤ Fintype.card B := by
  let W (b : B) := ct (fun a => P a b)
  let n := Fintype.card A
  apply Nat.le_of_mul_le_mul_left _ hn
  calc n * (l * ct (fun b => n < k * W b)) = l * (ct (fun b => n < k * W b) * n) := by ring
       _ ≤ l * (k * ∑ b, W b) := Nat.mul_le_mul_left l (heavy_mass W n k)
       _ = (l*k) * ∑ b, W b := (mul_assoc ..).symm
       _ ≤ _ := mass_bound P h

/-- A good column exists even though only row densities were specified. -/
private lemma exists_light_column {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (P : A → B → Prop) {k : ℕ} (h : ∀ a, k * ct (P a) ≤ Fintype.card B) :
    ∃ b, k * ct (fun a => P a b) ≤ Fintype.card A := by
  have hsum : (∑ b, k * ct (fun a => P a b)) ≤ ∑ _ : B, Fintype.card A := by
    rw [← mul_sum]
    exact (mass_bound P h).trans_eq (by simp [mul_comm])
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨b,hb⟩

variable [Fintype I]

/-- Number of rows `u` whose commutator with `w` fails at the chosen column. -/
private def err (g : I → Equiv.Perm X) (w : Equiv.Perm X) (b : X) : ℕ :=
  ct (fun u => w (g u b) ≠ g u (w b))

private lemma rare_comm_columns (g : I → Equiv.Perm X) (w : Equiv.Perm X)
    (hn : 0 < Fintype.card I)
    (h : ∀ u, 1000000000 * hd (w * g u) (g u * w) ≤ Fintype.card X) :
    100000 * ct (fun b => Fintype.card I < 10000 * err g w b) ≤ Fintype.card X := by
  apply rare_heavy_fibers (fun u b => w (g u b) ≠ g u (w b)) hn
  intro u
  change 1000000000 * ct (fun b => (w * g u) b ≠ (g u * w) b) ≤ _
  rw [ct_hd]
  exact h u

/-- For a fixed left multiplier, find one column with many filled rows `j`
such that both `g j` and `g i * g j` commute at this column with most rows. -/
private lemma good_column [Nonempty X] (g : I → Equiv.Perm X) (S : I → Finset X)
    (hmiss : ∀ j, 10^16 * (Fintype.card X - #(S j)) ≤ Fintype.card X)
    (hcomm : ∀ j u, 10^16 * hd (g j * g u) (g u * g j) ≤ 12 * Fintype.card X)
    (i : I) : ∃ (b : X) (A : Finset I),
    10000 * (Fintype.card I - #A) ≤ Fintype.card I ∧
    ∀ j ∈ A, b ∈ S j ∧ 10000 * err g (g j) b ≤ Fintype.card I ∧
      10000 * err g (g i * g j) b ≤ Fintype.card I := by
  classical
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  let P (j : I) (b : X) := b ∉ S j ∨ n < 10000 * err g (g j) b ∨ n < 10000 * err g (g i * g j) b
  have hrow (j : I) : 10000 * ct (P j) ≤ Fintype.card X := by
    have h₁ := rare_comm_columns g (g j) hn (fun u => by have := hcomm j u; omega)
    have h₂ := rare_comm_columns g (g i * g j) hn (fun u => product_comm _ _ _ (hcomm i u) (hcomm j u))
    let C (b : X) := n < 10000 * err g (g j) b
    let D (b : X) := n < 10000 * err g (g i * g j) b
    change 100000 * ct C ≤ _ at h₁
    change 100000 * ct D ≤ _ at h₂
    have h₃ := ct_or C D
    have h₄ := ct_or (fun b => b ∉ S j) (fun b => C b ∨ D b)
    change ct (P j) ≤ _ at h₄
    rw [ct_notMem] at h₄
    have := hmiss j
    omega
  obtain ⟨b, hb⟩ := exists_light_column P hrow
  let A := univ.filter fun j => ¬P j b
  have hc := ct_compl (fun j => P j b)
  rw [ct_eq (fun j => ¬P j b)] at hc
  change _ + #A = _ at hc
  refine ⟨b, A, by omega, ?_⟩
  intro j hj
  simpa only [P, not_or, not_not, not_lt] using (mem_filter.mp hj).2

private lemma ct_mem {A : Type*} [Fintype A] (s : Finset A) : ct (fun a => a ∈ s) = #s := by
  classical
  rw [ct_eq]
  congr 1
  ext; simp

/-- An injection on `s` misses at most `|B| - |s|` possible test points:
any predicate on `B` is seen at least this accurately on `s`. -/
private lemma partial_image_test {A B : Type*} [Fintype B] (s : Finset A) (e : A → B)
    (hinj : Set.InjOn e s) (P : B → Prop) [DecidablePred P] :
    ct P + #s ≤ Fintype.card B + #(s.filter fun a => P (e a)) := by
  classical
  have hn : #(s.filter fun a => ¬P (e a)) ≤ ct (fun b => ¬P b) := by
    rw [ct_eq]
    apply card_le_card_of_injOn e
    · exact fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    · exact fun _ ha _ hb h => hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 h
  have hpart := card_filter_add_card_filter_not (s := s) (fun a => P (e a))
  have hc := ct_compl P
  omega

/-- A lookup at `b` propagates to the distinct points `g u b` of the filled
rows `u ∈ A`, except where `u` fails to commute with one of its two sides. -/
private lemma compare_at_column (g : I → Equiv.Perm X) (b : X) (A : Finset I)
    (hinj : Set.InjOn (fun u => g u b) A) (w t : Equiv.Perm X) (hlookup : w b = t b) :
    hd w t + #A ≤ Fintype.card X + err g w b + err g t b := by
  classical
  have hh := partial_image_test A _ hinj (fun x => w x ≠ t x)
  rw [ct_hd] at hh
  let E (v : Equiv.Perm X) (u : I) := v (g u b) ≠ g u (v b)
  have hcount : #(A.filter fun u => w (g u b) ≠ t (g u b)) ≤ ct (fun u => E w u ∨ E t u) := by
    rw [ct_eq]
    apply card_le_card
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! hn
    simp only [E, ne_eq, not_not] at hn
    exact (mem_filter.mp hu).2 (hn.1.trans ((congrArg (g u) hlookup).trans hn.2.symm))
  have hu := ct_or (E w) (E t)
  change _ ≤ err g w b + err g t b at hu
  omega

/-- For each fixed `i`, a dense set of products `g i * g j` have a close
representative. The column may depend on `i`, and the representative may
depend on `j`; it is not assumed independent of the lookup column. -/
private lemma dense_lookup [Nonempty X] (g : I → Equiv.Perm X) (S : I → Finset X)
    (hmiss : ∀ j, 10^16 * (Fintype.card X - #(S j)) ≤ Fintype.card X)
    (hlo : (10^16-1) * Fintype.card X ≤ 10^16 * Fintype.card I)
    (hproper : ∀ i j b, b ∈ S i ∩ S j → g i b = g j b → i = j)
    (hcomm : ∀ j u, 10^16 * hd (g j * g u) (g u * g j) ≤ 12 * Fintype.card X)
    (i : I) : 99 * Fintype.card I ≤ 100 * ct (fun j =>
      ∃ t, 1000 * hd (g i * g j) (g t) ≤ Fintype.card X) := by
  classical
  obtain ⟨b,A,hsize,hA⟩ := good_column g S hmiss hcomm i
  let e (j : I) := g j b
  have he : Set.InjOn e A := fun j hj t ht h =>
    hproper j t b (mem_inter.mpr ⟨(hA j hj).1,(hA t ht).1⟩) h
  let P := A.image e
  let Q := A.filter fun j => g i (e j) ∈ P
  have hP : #P = #A := card_image_of_injOn he
  have hQ : #A + #A ≤ Fintype.card X + #Q := by
    have he' : Set.InjOn (fun j => g i (e j)) A := fun _ hj _ ht h => he hj ht ((g i).injective h)
    have ht := partial_image_test A _ he' (fun x => x ∈ P)
    rw [ct_mem, hP] at ht
    exact ht
  have hsucc (j : I) (hj : j ∈ Q) : ∃ t, 1000 * hd (g i * g j) (g t) ≤ Fintype.card X := by
    have hjA : j ∈ A := (mem_filter.mp hj).1
    obtain ⟨t,ht,hmatch⟩ := mem_image.mp ((mem_filter.mp hj).2 : g i (e j) ∈ P)
    have hh := compare_at_column g b A he (g i * g j) (g t) hmatch.symm
    have h₁ := (hA t ht).2.1
    have h₂ := (hA j hjA).2.2
    exact ⟨t, by omega⟩
  have hcard : #Q ≤ ct (fun j => ∃ t, 1000 * hd (g i * g j) (g t) ≤ Fintype.card X) := by
    rw [ct_eq]
    exact card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, hsucc j hj⟩
  omega

end LatinPermProof

open LatinPermProof

/-- Pick any row `o` and relabel symbols by its inverse. The normalized row set
contains the identity, has no duplicates, and *every* row is a good left
multiplier. Only the lower bound on the number of rows is needed here. -/
theorem latinPerm_normalized_rows {X I : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype I] (f : I → Equiv.Perm X) (S : I → Finset X) (o : I)
    (hmiss : ∀ i, 10^16 * (Fintype.card X - #(S i)) ≤ Fintype.card X)
    (hlo : (10^16 - 1) * Fintype.card X ≤ 10^16 * Fintype.card I)
    (hproper : ∀ i j b, b ∈ S i ∩ S j → f i b = f j b → i = j)
    (hrect : ∀ i j b c, b ∈ S i ∩ S j → c ∈ S i ∩ S j →
      f i b = f j c → f i c = f j b) :
    let R := univ.image (fun i => (f o)⁻¹ * f i);
    #R = Fintype.card I ∧ 1 ∈ R ∧
    (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Fintype.card X ≤ 2 * hammingDist r s) ∧
    (∀ r ∈ R, 1000 * hammingDist (r*r : Equiv.Perm X) (1 : Equiv.Perm X) ≤ Fintype.card X) ∧
    (∀ r ∈ R, 99 * #R ≤ 100 * #(R.filter fun x =>
      ∃ y ∈ R, 1000 * hammingDist (r*x : Equiv.Perm X) y ≤ Fintype.card X)) := by
  classical
  let g (i : I) := (f o)⁻¹ * f i
  let R := univ.image g
  obtain ⟨hp,hs,hc⟩ := normalized_estimates f S o hmiss hproper hrect
  have hsep {i j : I} (hne : i ≠ j) : Fintype.card X ≤ 2 * hd (g i) (g j) :=
    row_sep g S hmiss hp hne
  have hg : Function.Injective g := by
    intro i j h
    by_contra hn
    have hh := hsep hn
    rw [h] at hh
    have hz : hd (g j) (g j) = 0 := hammingDist_self _
    have := Fintype.card_pos (α := X)
    omega
  have hR : #R = Fintype.card I := (card_image_of_injective _ hg).trans card_univ
  have hmem (i : I) : g i ∈ R := mem_image_of_mem _ (mem_univ _)
  have hone : g o = 1 := inv_mul_cancel _
  refine ⟨hR, hone ▸ hmem o, ?_, ?_, ?_⟩
  · intro r hr s hS hrs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hS
    exact hsep (fun h => hrs (congrArg g h))
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    have hh : 10^16 * hd (g i * g i) 1 ≤ 4 * Fintype.card X := hs i
    change 1000 * hd (g i * g i) 1 ≤ Fintype.card X
    omega
  · intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    let P (j : I) := ∃ t, 1000 * hd (g i * g j) (g t) ≤ Fintype.card X
    let H := R.filter fun x => ∃ y ∈ R, 1000 * hd (g i * x) y ≤ Fintype.card X
    have htest := dense_lookup g S hmiss hlo hp hc i
    change 99 * Fintype.card I ≤ 100 * ct P at htest
    have hbound : ct P ≤ #H := by
      rw [ct_eq]
      apply card_le_card_of_injOn g _ hg.injOn
      intro j hj
      obtain ⟨t,ht⟩ := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨hmem j, ⟨g t,hmem t,ht⟩⟩
    change 99 * #R ≤ 100 * #H
    omega

/-- Strict partial-Latin permutation lemma. The hypotheses use `10^16` as
an integer denominator. No column-density assumption is needed. The finite
sets in the conclusion can in fact be chosen equal. -/
theorem latinPerm_of_no_violating_rectangle {X I : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype I] (f : I → Equiv.Perm X) (S : I → Finset X)
    (hmiss : ∀ i, 10^16 * (Fintype.card X - #(S i)) ≤ Fintype.card X)
    (hsize : (10^16 - 1) * Fintype.card X ≤ 10^16 * Fintype.card I ∧
      10^16 * Fintype.card I ≤ (10^16 + 1) * Fintype.card X)
    (hproper : ∀ i j b, b ∈ S i ∩ S j → f i b = f j b → i = j)
    (hrect : ∀ i j b c, b ∈ S i ∩ S j → c ∈ S i ∩ S j →
      f i b = f j c → f i c = f j b) :
    ∃ R Z : Finset (Equiv.Perm X), #R = Fintype.card I ∧ 1 ∈ Z ∧ Z ⊆ R ∧
      99 * #R ≤ 100 * #Z ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Fintype.card X ≤ 2 * hammingDist r s) ∧
      (∀ r ∈ Z, 1000 * hammingDist (r*r : Equiv.Perm X) (1 : Equiv.Perm X) ≤ Fintype.card X) ∧
      (∀ r ∈ Z, 99 * #R ≤ 100 * #(R.filter fun x =>
        ∃ y ∈ R, 1000 * hammingDist (r*x : Equiv.Perm X) y ≤ Fintype.card X)) := by
  classical
  have hm := Fintype.card_pos (α := X)
  have hn : 0 < Fintype.card I := by have := hsize.1; omega
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp hn
  let R := univ.image fun i => (f o)⁻¹ * f i
  obtain ⟨hR,h1,hsep,hinv,hprod⟩ := latinPerm_normalized_rows f S o hmiss hsize.1 hproper hrect
  exact ⟨R,R,hR,h1,Subset.rfl,by omega,hsep,hinv,hprod⟩

end
end Mid713
