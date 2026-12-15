import Submission.Erdos213ParityResearch

/-!
# Two-adic gaps in integral planar distance matrices

An odd triangle forces every even edge in the whole configuration to be
divisible by eight.  The triangle-free branch is bipartite, while the triangle
branch has three colours and a three-bit gap.  Two additional star identities
rule out a nearby scaled odd triangle.  All claims are independent of the
anchor, diameter and the general-position hypotheses.

These are necessary conditions, not a disproof of Erdős 213.
-/

namespace Erdos213ParityGap

open Erdos213ParityResearch

lemma mod64_gram (k b c d e f : ZMod 64) :
    reducedGram ((2*k)^2) (1+8*b) (1+8*c) (1+8*d) (1+8*e) (1+8*f) =
      12*k^2-16*k^4+32*k^2*(b+c+d+e) := by
  simp only [reducedGram]
  ring_nf
  reduce_mod_char

lemma odd_square_repr64 (z : ℤ) (hz : Odd z) :
    ∃ t : ZMod 64, (z : ZMod 64)^2 = 1+8*t := by
  obtain ⟨n, hn⟩ := Int.eight_dvd_sq_sub_one_of_odd hz
  refine ⟨(n : ZMod 64), ?_⟩
  have hn' := congrArg (fun a : ℤ => (a : ZMod 64)) hn
  push_cast at hn'
  linear_combination hn'

lemma odd_square_repr16 (z : ℤ) (hz : Odd z) :
    ∃ t : ZMod 16, (z : ZMod 16)^2 = 1+8*t := by
  obtain ⟨n, hn⟩ := Int.eight_dvd_sq_sub_one_of_odd hz
  refine ⟨(n : ZMod 16), ?_⟩
  have hn' := congrArg (fun a : ℤ => (a : ZMod 16)) hn
  push_cast at hn'
  linear_combination hn'

lemma twelve_square_zero_even (k : ℤ) (h : 12*(k : ZMod 16)^2 = 0) : Even k := by
  apply Int.not_odd_iff_even.mp
  intro hk
  obtain ⟨u,hu⟩ := odd_square_repr16 k hk
  rw [hu] at h
  have heq : 12*(1+8*u) = (12 : ZMod 16) := by ring_nf; reduce_mod_char
  rw [heq] at h
  exact (by decide : (12 : ZMod 16) ≠ 0) h

lemma fortyeight_square_zero_even (k : ℤ) (h : 48*(k : ZMod 64)^2 = 0) : Even k := by
  apply Int.not_odd_iff_even.mp
  intro hk
  obtain ⟨u,hu⟩ := odd_square_repr64 k hk
  rw [hu] at h
  have heq : 48*(1+8*u) = (48 : ZMod 64) := by ring_nf; reduce_mod_char
  rw [heq] at h
  exact (by decide : (48 : ZMod 64) ≠ 0) h

lemma small_gram_forces_four_dvd (k : ℤ) (s : ZMod 64)
    (h : 12*(k : ZMod 64)^2-16*(k : ZMod 64)^4+32*(k : ZMod 64)^2*s = 0) :
    (4 : ℤ) ∣ k := by
  have h16 := congrArg (ZMod.castHom (by norm_num : 16 ∣ 64) (ZMod 16)) h
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero,
    ZMod.castHom_apply, ZMod.cast_intCast (by norm_num : 16 ∣ 64)] at h16
  have h12 : 12*(k : ZMod 16)^2 = 0 := by
    simpa only [show (16 : ZMod 16) = 0 by decide,
      show (32 : ZMod 16) = 0 by decide, zero_mul, add_zero, sub_zero] using h16
  obtain ⟨r, hr⟩ := twelve_square_zero_even k h12
  have h48 : 48*(r : ZMod 64)^2 = 0 := by
    rw [hr] at h
    push_cast at h
    have hh : 12*((r : ZMod 64)+(r : ZMod 64))^2 -
        16*((r : ZMod 64)+(r : ZMod 64))^4 +
        32*((r : ZMod 64)+(r : ZMod 64))^2*s = 48*(r : ZMod 64)^2 := by
      ring_nf
      reduce_mod_char
    rwa [hh] at h
  obtain ⟨r', hr'⟩ := fortyeight_square_zero_even r h48
  refine ⟨r', ?_⟩
  rw [hr, hr']
  ring

/-- A quadrilateral with five odd edges has its remaining even edge divisible by eight. -/
theorem gram_five_odd_gap (a b c d e f : ℤ)
    (ha : Even a) (hb : Odd b) (hc : Odd c) (hd : Odd d) (he : Odd e) (hf : Odd f)
    (hg : reducedGram (a^2) (b^2) (c^2) (d^2) (e^2) (f^2) = 0) : (8 : ℤ) ∣ a := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨B, hB⟩ := odd_square_repr64 b hb
  obtain ⟨C, hC⟩ := odd_square_repr64 c hc
  obtain ⟨D, hD⟩ := odd_square_repr64 d hd
  obtain ⟨E, hE⟩ := odd_square_repr64 e he
  obtain ⟨F, hF⟩ := odd_square_repr64 f hf
  have h64 := congrArg (fun z : ℤ => (z : ZMod 64)) hg
  have hG : reducedGram ((2*(k : ZMod 64))^2) (1+8*B) (1+8*C)
      (1+8*D) (1+8*E) (1+8*F) = 0 := by
    simp only [reducedGram, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_zero] at h64
    rw [hk] at h64
    push_cast at h64
    have hkk : (k : ZMod 64) + k = 2*k := by ring
    rw [hkk, hB, hC, hD, hE, hF] at h64
    simpa only [reducedGram] using h64
  rw [mod64_gram] at hG
  obtain ⟨r, hr⟩ := small_gram_forces_four_dvd k _ hG
  refine ⟨r, ?_⟩
  rw [hk, hr]
  ring

/-- Finite graph-table certificate: an even pair has two common neighbours
in every odd triangle. -/
lemma triangle_common_neighbor_table (x y z X Y Z : ZMod 4)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (hX : X = 0 ∨ X = 1) (hY : Y = 0 ∨ Y = 1) (hZ : Z = 0 ∨ Z = 1)
    (hGx : reducedGram 1 1 x 1 y z = 0)
    (hGy : reducedGram 1 1 X 1 Y Z = 0)
    (hGxy : reducedGram 1 x X y Y 0 = 0) :
    (x = 1 ∧ X = 1 ∧ y = 1 ∧ Y = 1) ∨
    (x = 1 ∧ X = 1 ∧ z = 1 ∧ Z = 1) ∨
    (y = 1 ∧ Y = 1 ∧ z = 1 ∧ Z = 1) := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
  rcases hz with rfl | rfl <;> rcases hX with rfl | rfl <;>
  rcases hY with rfl | rfl <;> rcases hZ with rfl | rfl <;>
  norm_num [reducedGram, h01, h10, h20] at *

/-- Once an odd triangle exists, the even edges at that scale have a
three-level 2-adic gap. -/
theorem gram_triangle_even_gap {α : Type*} {S : Set α} (d : α → α → ℤ)
    (hsym : ∀ x y, d x y = d y x) (hG : GramCompatible S d)
    {a b c x y : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hx : x ∈ S) (hy : y ∈ S)
    (hab : Odd (d a b)) (hac : Odd (d a c)) (hbc : Odd (d b c))
    (hxy : Even (d x y)) : (8 : ℤ) ∣ d x y := by
  let P : α → α → ZMod 4 := fun u v => (d u v : ZMod 4)^2
  have hab4 : P a b = 1 := (square_mod4_eq_one_iff_odd _).mpr hab
  have hac4 : P a c = 1 := (square_mod4_eq_one_iff_odd _).mpr hac
  have hbc4 : P b c = 1 := (square_mod4_eq_one_iff_odd _).mpr hbc
  have hxy4 : P x y = 0 := (square_mod4_eq_zero_iff_even _).mpr hxy
  have hg4 {p q r s : α} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (hs : s ∈ S) :
      reducedGram (P p q) (P p r) (P p s) (P q r) (P q s) (P r s) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod 4)) (hG p hp q hq r hr s hs)
    simpa only [P, reducedGram, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_zero] using h
  have hgx := hg4 ha hb hc hx
  have hgy := hg4 ha hb hc hy
  have hgxy := hg4 ha hb hx hy
  rw [hab4, hac4, hbc4] at hgx hgy
  rw [hab4, hxy4] at hgxy
  have htable := triangle_common_neighbor_table (P a x) (P b x) (P c x)
      (P a y) (P b y) (P c y) (square_mod4 _) (square_mod4 _) (square_mod4 _)
      (square_mod4 _) (square_mod4 _) (square_mod4 _) hgx hgy hgxy
  have hodduv (u v : α) (h : P u v = 1) : Odd (d v u) := by
    rw [hsym v u]
    exact (square_mod4_eq_one_iff_odd _).mp h
  rcases htable with hh | hh | hh
  · exact gram_five_odd_gap _ _ _ _ _ _ hxy (hodduv a x hh.1)
      (hodduv b x hh.2.2.1) (hodduv a y hh.2.1) (hodduv b y hh.2.2.2) hab
      (hG x hx y hy a ha b hb)
  · exact gram_five_odd_gap _ _ _ _ _ _ hxy (hodduv a x hh.1)
      (hodduv c x hh.2.2.1) (hodduv a y hh.2.1) (hodduv c y hh.2.2.2) hac
      (hG x hx y hy a ha c hc)
  · exact gram_five_odd_gap _ _ _ _ _ _ hxy (hodduv b x hh.1)
      (hodduv c x hh.2.2.1) (hodduv b y hh.2.1) (hodduv c y hh.2.2.2) hbc
      (hG x hx y hy b hb c hc)

def OddTriangle {α : Type*} (S : Set α) (d : α → α → ℤ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Odd (d a b) ∧ Odd (d a c) ∧ Odd (d b c)

def binaryColor (x : ZMod 4) : Fin 2 := if x = 1 then 0 else 1

lemma binary_color_table (x y z w v : ZMod 4)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1) (hv : v = 0 ∨ v = 1)
    (hnx : ¬ (x = 1 ∧ z = 1)) (hny : ¬ (y = 1 ∧ w = 1))
    (hg : reducedGram 1 x y z w v = 0) (hc : binaryColor x = binaryColor y) : v = 0 := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
  rcases hv with rfl | rfl <;>
  norm_num [reducedGram, binaryColor, h01, h10, h20] at *

/-- The odd graph is bipartite unless it contains an odd triangle. -/
theorem gram_two_color_triangle_free {α : Type*} (S : Set α) (d : α → α → ℤ)
    (hG : GramCompatible S d) (hntri : ¬ OddTriangle S d) :
    ∃ color : α → Fin 2, ∀ x ∈ S, ∀ y ∈ S, color x = color y → Even (d x y) := by
  classical
  by_cases hedge : ∃ a ∈ S, ∃ b ∈ S, (d a b : ZMod 4)^2 = 1
  · obtain ⟨a,ha,b,hb,hab⟩ := hedge
    refine ⟨fun x => binaryColor ((d a x : ZMod 4)^2), ?_⟩
    intro x hx y hy hcolor
    apply (square_mod4_eq_zero_iff_even _).mp
    have hodd : Odd (d a b) := (square_mod4_eq_one_iff_odd _).mp hab
    have hnx : ¬ ((d a x : ZMod 4)^2 = 1 ∧ (d b x : ZMod 4)^2 = 1) := by
      rintro ⟨hh1,hh2⟩
      exact hntri ⟨a,ha,b,hb,x,hx,hodd,(square_mod4_eq_one_iff_odd _).mp hh1,
        (square_mod4_eq_one_iff_odd _).mp hh2⟩
    have hny : ¬ ((d a y : ZMod 4)^2 = 1 ∧ (d b y : ZMod 4)^2 = 1) := by
      rintro ⟨hh1,hh2⟩
      exact hntri ⟨a,ha,b,hb,y,hy,hodd,(square_mod4_eq_one_iff_odd _).mp hh1,
        (square_mod4_eq_one_iff_odd _).mp hh2⟩
    have hg0 := congrArg (fun t : ℤ => (t : ZMod 4)) (hG a ha b hb x hx y hy)
    have hg : reducedGram ((d a b : ZMod 4)^2) ((d a x : ZMod 4)^2)
        ((d a y : ZMod 4)^2) ((d b x : ZMod 4)^2)
        ((d b y : ZMod 4)^2) ((d x y : ZMod 4)^2) = 0 := by
      simpa [reducedGram] using hg0
    rw [hab] at hg
    exact binary_color_table _ _ _ _ _ (square_mod4 _) (square_mod4 _) (square_mod4 _)
      (square_mod4 _) (square_mod4 _) hnx hny hg hcolor
  · refine ⟨fun _ => 0, ?_⟩
    intro x hx y hy _
    apply (square_mod4_eq_zero_iff_even _).mp
    rcases square_mod4 (d x y : ZMod 4) with hz | ho
    · exact hz
    · exact False.elim (hedge ⟨x,hx,y,hy,ho⟩)

/-- The triangle-free branch retains at least half the points. -/
theorem gram_large_even_subset_no_triangle {α : Type*} {S : Set α} (hf : S.Finite)
    (d : α → α → ℤ) (hG : GramCompatible S d) (hntri : ¬ OddTriangle S d) :
    ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 2*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, Even (d a b) := by
  classical
  obtain ⟨color, hcolor⟩ := gram_two_color_triangle_free S d hG hntri
  let A := hf.toFinset
  let fibers : Fin 2 → Finset α := fun c => A.filter (fun a => color a = c)
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2))
    (fun c => (fibers c).card) Finset.univ_nonempty
  let T : Finset α := fibers c
  have hsum : A.card = ∑ b : Fin 2, (fibers b).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_univ _
  have hbound : A.card ≤ 2*T.card := by
    rw [hsum]
    calc
      _ ≤ ∑ _b : Fin 2, T.card := by
        apply Finset.sum_le_sum
        intro b hb
        exact hmax b hb
      _ = 2*T.card := by simp
  refine ⟨(T : Set α), ?_, T.finite_toSet, ?_, ?_⟩
  · intro x hx
    exact hf.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  · simpa [A, Set.ncard_eq_toFinset_card S hf] using hbound
  · intro a ha b hb
    obtain ⟨haA, hac⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbc⟩ := Finset.mem_filter.mp hb
    exact hcolor a (hf.mem_toFinset.mp haA) b (hf.mem_toFinset.mp hbA) (hac.trans hbc.symm)

/-- The triangle branch retains at least one third and gains 3 bits at once. -/
theorem gram_large_eight_subset_triangle {α : Type*} {S : Set α} (hf : S.Finite)
    (d : α → α → ℤ) (hsym : ∀ x y, d x y = d y x) (hG : GramCompatible S d)
    (htri : OddTriangle S d) :
    ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 3*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, (8 : ℤ) ∣ d a b := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := htri
  obtain ⟨T,hTS,hTf,hcard,heven⟩ := gram_large_even_subset hf d hG
  refine ⟨T,hTS,hTf,hcard,?_⟩
  intro x hx y hy
  exact gram_triangle_even_gap d hsym hG ha hb hc (hTS hx) (hTS hy) hab hac hbc (heven x hx y hy)

lemma mod32_no_next_triangle (a b c : ZMod 32) :
    reducedGram (1+8*a) (1+8*b) (1+8*c) 4 4 4 = 16 := by
  simp only [reducedGram]
  ring_nf
  reduce_mod_char

lemma mod512_no_next2_triangle (a b c d e f : ZMod 512) :
    reducedGram (1+8*a) (1+8*b) (1+8*c) (16+128*d) (16+128*e) (16+128*f) = 256 := by
  simp only [reducedGram]
  ring_nf
  reduce_mod_char


lemma odd_square_repr (n : ℕ) (z : ℤ) (hz : Odd z) :
    ∃ t : ZMod n, (z : ZMod n)^2 = 1+8*t := by
  obtain ⟨k, hk⟩ := Int.eight_dvd_sq_sub_one_of_odd hz
  refine ⟨(k : ZMod n), ?_⟩
  have hk' := congrArg (fun a : ℤ => (a : ZMod n)) hk
  push_cast at hk'
  linear_combination hk'

/-- No outside point can see all vertices of a twice-odd triangle at odd distance. -/
theorem odd_star_no_twice_odd_triangle (a b c u v w : ℤ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (hu : Odd u) (hv : Odd v) (hw : Odd w)
    (hG : reducedGram (a^2) (b^2) (c^2) ((2*u)^2) ((2*v)^2) ((2*w)^2) = 0) : False := by
  obtain ⟨A,hA⟩ := odd_square_repr 32 a ha
  obtain ⟨B,hB⟩ := odd_square_repr 32 b hb
  obtain ⟨C,hC⟩ := odd_square_repr 32 c hc
  obtain ⟨U,hU⟩ := odd_square_repr 32 u hu
  obtain ⟨V,hV⟩ := odd_square_repr 32 v hv
  obtain ⟨W,hW⟩ := odd_square_repr 32 w hw
  have hG' := congrArg (fun z : ℤ => (z : ZMod 32)) hG
  simp only [reducedGram, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_zero] at hG'
  have h2 (z t : ZMod 32) (h : z^2 = 1+8*t) : (2*z)^2 = 4 := by
    calc
      _ = 4*z^2 := by ring
      _ = 4*(1+8*t) := by rw [h]
      _ = 4 := by ring_nf; reduce_mod_char
  rw [hA,hB,hC,h2 _ _ hU,h2 _ _ hV,h2 _ _ hW] at hG'
  have hh : reducedGram (1+8*A) (1+8*B) (1+8*C) 4 4 4 = 0 := by
    simpa only [reducedGram] using hG'
  rw [mod32_no_next_triangle] at hh
  exact (by decide : (16 : ZMod 32) ≠ 0) hh

/-- The same obstruction holds for a four-times-odd triangle. -/
theorem odd_star_no_four_times_odd_triangle (a b c u v w : ℤ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c)
    (hu : Odd u) (hv : Odd v) (hw : Odd w)
    (hG : reducedGram (a^2) (b^2) (c^2) ((4*u)^2) ((4*v)^2) ((4*w)^2) = 0) : False := by
  obtain ⟨A,hA⟩ := odd_square_repr 512 a ha
  obtain ⟨B,hB⟩ := odd_square_repr 512 b hb
  obtain ⟨C,hC⟩ := odd_square_repr 512 c hc
  obtain ⟨U,hU⟩ := odd_square_repr 512 u hu
  obtain ⟨V,hV⟩ := odd_square_repr 512 v hv
  obtain ⟨W,hW⟩ := odd_square_repr 512 w hw
  have hG' := congrArg (fun z : ℤ => (z : ZMod 512)) hG
  simp only [reducedGram, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_zero] at hG'
  have h4 (z t : ZMod 512) (h : z^2 = 1+8*t) : (4*z)^2 = 16+128*t := by
    calc
      _ = 16*z^2 := by ring
      _ = 16*(1+8*t) := by rw [h]
      _ = 16+128*t := by ring
  rw [hA,hB,hC,h4 _ _ hU,h4 _ _ hV,h4 _ _ hW] at hG'
  have hh : reducedGram (1+8*A) (1+8*B) (1+8*C)
      (16+128*U) (16+128*V) (16+128*W) = 0 := by
    simpa only [reducedGram] using hG'
  rw [mod512_no_next2_triangle] at hh
  exact (by decide : (256 : ZMod 512) ≠ 0) hh


#print axioms mod64_gram
#print axioms gram_five_odd_gap
#print axioms triangle_common_neighbor_table
#print axioms gram_triangle_even_gap
#print axioms gram_two_color_triangle_free
#print axioms gram_large_even_subset_no_triangle
#print axioms gram_large_eight_subset_triangle
#print axioms odd_star_no_twice_odd_triangle
#print axioms odd_star_no_four_times_odd_triangle

end Erdos213ParityGap
