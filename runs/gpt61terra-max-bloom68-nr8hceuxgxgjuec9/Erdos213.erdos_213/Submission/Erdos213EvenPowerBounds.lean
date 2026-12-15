import Submission.Erdos213EquilateralNonextension
import Submission.Erdos213PrimePowerBounds
import Submission.Erdos213PrimeChain

/-!
# Sets whose even distances are powers of two

An odd triangle supplies a 2-adic valuation ultrametric.  Combined with
strict triangle inequalities, this forces every triangle whose sides are all
powers of two to be equilateral; the nonextension theorem then bounds its
parity class.  Without an odd triangle, the parity graph is bipartite and each
class is a one-base power set.  This yields an absolute bound under the explicit
additional even-distance hypothesis; it is not an unrestricted bound.
-/
namespace Erdos213EvenPowerBounds
open EuclideanGeometry Erdos213ParityResearch Erdos213ParityGap
  Erdos213CharacteristicGap Erdos213ModelHierarchy Erdos213PrimeChain
  Erdos213PrimePowerBounds Erdos213EquilateralNonextension
open scoped EuclideanGeometry

/-- In a strict ordinary triangle, a reverse-ultrametric triple of powers of
2 cannot have a smaller exponent on one side. -/
lemma no_strict_exponent (u v w : ℕ)
    (hU : ∀ k, k ≤ v → k ≤ w → k ≤ u)
    (hW : ∀ k, k ≤ u → k ≤ v → k ≤ w)
    (htri : (2 : ℤ)^v < (2 : ℤ)^u+(2 : ℤ)^w) : ¬ u < v := by
  intro huv
  have hwu : w ≤ u := by
    by_contra hn
    have hh := hU (u+1) (by omega) (by omega)
    omega
  have huw : u ≤ w := by
    by_contra hn
    have hh := hW (w+1) (by omega) (by omega)
    omega
  have he : w=u := by omega
  subst w
  have hp : (2 : ℤ)^(u+1) ≤ (2 : ℤ)^v :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hp
  omega

lemma two_power_valuation_triangle_equal (u v w : ℕ)
    (hU : ∀ k, k ≤ v → k ≤ w → k ≤ u)
    (hV : ∀ k, k ≤ u → k ≤ w → k ≤ v)
    (hW : ∀ k, k ≤ u → k ≤ v → k ≤ w)
    (htriU : (2 : ℤ)^u < (2 : ℤ)^v+(2 : ℤ)^w)
    (htriV : (2 : ℤ)^v < (2 : ℤ)^u+(2 : ℤ)^w)
    (htriW : (2 : ℤ)^w < (2 : ℤ)^u+(2 : ℤ)^v) : u=v ∧ u=w := by
  have hnuv : ¬ u<v := no_strict_exponent u v w hU hW htriV
  have hnvu : ¬ v<u := no_strict_exponent v u w hV
    (fun k hkv hku => hW k hku hkv) (by simpa [add_comm] using htriU)
  have hnuw : ¬ u<w := no_strict_exponent u w v
    (fun k hkw hkv => hU k hkv hkw) hV (by simpa [add_comm] using htriW)
  have hnwu : ¬ w<u := no_strict_exponent w u v
    (fun k hku hkv => hW k hku hkv)
    (fun k hkw hku => hV k hku hkw) (by simpa [add_comm] using htriU)
  omega

lemma int_power_two_dvd_exponent {k u : ℕ} (h : (2 : ℤ)^k ∣ (2 : ℤ)^u) : k ≤ u := by
  have hn : (2 : ℕ)^k ∣ (2 : ℕ)^u := by exact_mod_cast h
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hn

/-- Strict triangle inequality for the integer distances of noncollinear points. -/
lemma int_triangle_strict {S : Set ℝ²} (h : DistanceIntegral S) (htri : NonTrilinear S)
    {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    intDist a b < intDist a c + intDist c b := by
  have hnon := htri ha hc hb hac hbc.symm hab
  have hstrict : dist a b < dist a c + dist c b := by
    apply dist_lt_dist_add_dist_iff.mpr
    intro hh
    exact hnon hh.collinear
  have hr : (intDist a b : ℝ) < (intDist a c : ℝ)+(intDist c b : ℝ) := by
    rwa [intDist_cast h ha hb,intDist_cast h ha hc,intDist_cast h hc hb]
  exact_mod_cast hr

/-- In the presence of an odd triangle, any noncollinear triangle whose sides
are powers of two is equilateral. The odd triangle may be disjoint. -/
theorem powers_two_triangle_equilateral_of_odd_triangle {S : Set ℝ²}
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    {r s t a b c : ℝ²} (hr : r ∈ S) (hs : s ∈ S) (ht : t ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hrs : Odd (intDist r s)) (hrt : Odd (intDist r t)) (hst : Odd (intDist s t))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u v w : ℕ) (hu : intDist a b = (2 : ℤ)^u)
    (hv : intDist a c = (2 : ℤ)^v) (hw : intDist b c = (2 : ℤ)^w) :
    dist a b = dist a c ∧ dist a b = dist b c := by
  have ultra (k : ℕ) {x y z : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : (2 : ℤ)^k ∣ intDist x y) (hyz : (2 : ℤ)^k ∣ intDist y z) :
      (2 : ℤ)^k ∣ intDist x z := by
    apply two_adic_ultrametric_from_odd_triangle h hr hs ht 1
      (intDist r s) (intDist r t) (intDist s t) (by norm_num)
      (by simp) (by simp) (by simp) hrs hrt hst k hx hy hz hxy hyz
  have hU (k : ℕ) (hkv : k≤v) (hkw : k≤w) : k≤u := by
    have h1 : (2 : ℤ)^k ∣ intDist a c := by rw [hv]; exact pow_dvd_pow 2 hkv
    have h2 : (2 : ℤ)^k ∣ intDist c b := by
      rw [intDist_symm c b, hw]; exact pow_dvd_pow 2 hkw
    have h3 := ultra k ha hc hb h1 h2
    rw [hu] at h3
    exact int_power_two_dvd_exponent h3
  have hV (k : ℕ) (hku : k≤u) (hkw : k≤w) : k≤v := by
    have h1 : (2 : ℤ)^k ∣ intDist a b := by rw [hu]; exact pow_dvd_pow 2 hku
    have h2 : (2 : ℤ)^k ∣ intDist b c := by rw [hw]; exact pow_dvd_pow 2 hkw
    have h3 := ultra k ha hb hc h1 h2
    rw [hv] at h3
    exact int_power_two_dvd_exponent h3
  have hW (k : ℕ) (hku : k≤u) (hkv : k≤v) : k≤w := by
    have h1 : (2 : ℤ)^k ∣ intDist b a := by
      rw [intDist_symm b a, hu]; exact pow_dvd_pow 2 hku
    have h2 : (2 : ℤ)^k ∣ intDist a c := by rw [hv]; exact pow_dvd_pow 2 hkv
    have h3 := ultra k hb ha hc h1 h2
    rw [hw] at h3
    exact int_power_two_dvd_exponent h3
  have htriU := int_triangle_strict h htri ha hb hc hab hac hbc
  have htriV := int_triangle_strict h htri ha hc hb hac hab hbc.symm
  have htriW := int_triangle_strict h htri hb hc ha hbc hab.symm hac.symm
  rw [intDist_symm c b,hu,hv,hw] at htriU
  rw [hv,hu,hw] at htriV
  rw [intDist_symm b a,hw,hu,hv] at htriW
  have ⟨huv,huw⟩ := two_power_valuation_triangle_equal u v w hU hV hW
    htriU htriV (by simpa [add_comm] using htriW)
  have hABAC : intDist a b = intDist a c := by rw [hu,hv,huv]
  have hABBC : intDist a b = intDist b c := by rw [hu,hw,huw]
  constructor
  · have hh := congrArg (fun z : ℤ => (z : ℝ)) hABAC
    simpa only [intDist_cast h ha hb,intDist_cast h ha hc] using hh
  · have hh := congrArg (fun z : ℤ => (z : ℝ)) hABBC
    simpa only [intDist_cast h ha hb,intDist_cast h hb hc] using hh

#print axioms no_strict_exponent

/-- A finite colouring with at most `M` points per fibre has at most `C*M`
points. -/
lemma card_le_colors_mul_fiber {α : Type*} {S : Set α} (hf : S.Finite)
    {C M : ℕ} (color : α → Fin C)
    (hbound : ∀ j : Fin C, ({x | x ∈ S ∧ color x = j} : Set α).ncard ≤ M) :
    S.ncard ≤ C*M := by
  classical
  let A := hf.toFinset
  let fibers : Fin C → Finset α := fun j => A.filter (fun x => color x = j)
  have hfiber (j : Fin C) : (fibers j).card ≤ M := by
    have he : (fibers j : Set α) = {x | x ∈ S ∧ color x = j} := by
      ext x
      simp [fibers,A]
    have hh : (fibers j : Set α).ncard ≤ M := by rw [he]; exact hbound j
    simpa using hh
  have hsum : A.card = ∑ j : Fin C, (fibers j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_univ _
  have hh : A.card ≤ C*M := by
    rw [hsum]
    calc
      _ ≤ ∑ _j : Fin C, M := by
        apply Finset.sum_le_sum
        intro j _
        exact hfiber j
      _ = C*M := by simp
  simpa [A, Set.ncard_eq_toFinset_card S hf] using hh

/-- A planar integral-distance set with no three collinear has at most six
points if every even distance is a power of two.  Odd distances are unrestricted;
no no-four-concyclic or diameter hypothesis is used. -/
theorem even_two_power_card_le_six {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    (hpow : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Even (intDist a b) →
      ∃ k : ℕ, intDist a b = (2 : ℤ)^k) : S.ncard ≤ 6 := by
  classical
  by_cases hodd : OddTriangle S intDist
  · by_cases hlarge : 3 < S.ncard
    · obtain ⟨r,hr,s,hs,t,ht,hrs,hrt,hst⟩ := hodd
      obtain ⟨color,hcolor⟩ := odd_distance_graph_three_colorable h
      have hbound (j : Fin 3) : ({x | x ∈ S ∧ color x = j} : Set ℝ²).ncard ≤ 2 := by
        let T : Set ℝ² := {x | x ∈ S ∧ color x = j}
        have hTf : T.Finite := hf.subset (fun _ hx => hx.1)
        by_contra hn
        change ¬ T.ncard ≤ 2 at hn
        obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (Set.two_lt_ncard_iff hTf).mp (by omega)
        have heab := hcolor a ha.1 b hb.1 (ha.2.trans hb.2.symm)
        have heac := hcolor a ha.1 c hc.1 (ha.2.trans hc.2.symm)
        have hebc := hcolor b hb.1 c hc.1 (hb.2.trans hc.2.symm)
        obtain ⟨u,hu⟩ := hpow a ha.1 b hb.1 hab heab
        obtain ⟨v,hv⟩ := hpow a ha.1 c hc.1 hac heac
        obtain ⟨w,hw⟩ := hpow b hb.1 c hc.1 hbc hebc
        have heq := powers_two_triangle_equilateral_of_odd_triangle h htri hr hs ht
          ha.1 hb.1 hc.1 hrs hrt hst hab hac hbc u v w hu hv hw
        have hh := power_two_equilateral_card_le_three h htri ha.1 hb.1 hc.1 hab
          heq.1 heq.2 u hu
        omega
      have hh := card_le_colors_mul_fiber hf color hbound
      norm_num at hh
      exact hh
    · omega
  · obtain ⟨color,hcolor⟩ := gram_two_color_triangle_free S intDist (planar_model h).gram hodd
    have hbound (j : Fin 2) : ({x | x ∈ S ∧ color x = j} : Set ℝ²).ncard ≤ 3 := by
      let T : Set ℝ² := {x | x ∈ S ∧ color x = j}
      have hTf : T.Finite := hf.subset (fun _ hx => hx.1)
      have hTtri : NonTrilinear T := by
        intro a ha b hb c hc hab hbc hac
        exact htri ha.1 hb.1 hc.1 hab hbc hac
      have hTint : DistanceIntegral T := by
        intro a ha b hb hab
        exact h ha.1 hb.1 hab
      have hTpow : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∃ k : ℕ, intDist a b = (2 : ℤ)^k := by
        intro a ha b hb hab
        exact hpow a ha.1 b hb.1 hab (hcolor a ha.1 b hb.1 (ha.2.trans hb.2.symm))
      exact single_base_distances_at_most_three hTf hTtri hTint 2 (by norm_num) hTpow
    have hh := card_le_colors_mul_fiber hf color hbound
    norm_num at hh
    exact hh

lemma even_prime_power_is_two_power (d : ℤ) (h : PrimePowerOrOne d) (he : Even d) :
    ∃ k : ℕ, d = (2 : ℤ)^k := by
  obtain ⟨p,hp,k,hk⟩ := h
  have h2 : (2 : ℤ) ∣ (p : ℤ)^k := by rw [←hk]; exact even_iff_two_dvd.mp he
  have h2p : 2 ∣ p := by exact_mod_cast (Int.prime_two.dvd_of_dvd_pow h2)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  have hp2' : p = 2 := hp2.symm
  subst p
  exact ⟨k,hk⟩

/-- In semi-general position, prime-power distances allow at most six points.
The exponent zero (distance one) is also permitted in the hypothesis. -/
theorem prime_power_card_le_six {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (htri : NonTrilinear S)
    (hpow : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → PrimePowerOrOne (intDist a b)) :
    S.ncard ≤ 6 := by
  apply even_two_power_card_le_six hf h htri
  intro a ha b hb hab he
  exact even_prime_power_is_two_power _ (hpow a ha b hb hab) he

/-- Seven noncollinear integral-distance points force an even distance with
an odd prime factor. This is an unconditional necessary condition on the
whole set, independent of any anchor or diameter. -/
theorem seven_force_even_distance_with_odd_prime {S : Set ℝ²} (hf : S.Finite)
    (h : DistanceIntegral S) (htri : NonTrilinear S) (hseven : 7 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (2 : ℤ) ∣ intDist a b ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ intDist a b := by
  classical
  have hviol : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Even (intDist a b) ∧
      ¬ ∃ k : ℕ, intDist a b = (2 : ℤ)^k := by
    by_contra hn
    have hall : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Even (intDist a b) →
        ∃ k : ℕ, intDist a b = (2 : ℤ)^k := by
      intro a ha b hb hab he
      by_contra hbpow
      exact hn ⟨a,ha,b,hb,hab,he,hbpow⟩
    have hh := even_two_power_card_le_six hf h htri hall
    omega
  obtain ⟨a,ha,b,hb,hab,he,hnot⟩ := hviol
  let d : ℤ := intDist a b
  have hdpos : 0 < d := by
    have hh : (0 : ℝ) < (d : ℝ) := by
      dsimp [d]
      rw [intDist_cast h ha hb]
      exact dist_pos.mpr hab
    exact_mod_cast hh
  let N : ℕ := d.toNat
  have hrep : (N : ℤ) = d := Int.toNat_of_nonneg (le_of_lt hdpos)
  have hN : N ≠ 0 := by
    intro hn
    rw [hn] at hrep
    omega
  obtain ⟨k,m,hm,hmul⟩ := Nat.exists_eq_two_pow_mul_odd hN
  have hmne : m ≠ 1 := by
    intro h1
    have hh : d = (2 : ℤ)^k := by
      rw [←hrep,hmul,h1]
      simp
    exact hnot ⟨k,hh⟩
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hmne
  have hp2 : p ≠ 2 := by
    intro hp2
    subst p
    have hmod : m%2=0 := Nat.dvd_iff_mod_eq_zero.mp hpm
    have hodd : m%2=1 := Nat.odd_iff.mp hm
    omega
  have hpN : p ∣ N := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hpm _
  have hpd : (p : ℤ) ∣ d := by
    rw [←hrep]
    exact_mod_cast hpN
  exact ⟨a,ha,b,hb,hab,even_iff_two_dvd.mp he,p,hp,hp2,hpd⟩

#print axioms seven_force_even_distance_with_odd_prime
#print axioms even_two_power_card_le_six
#print axioms prime_power_card_le_six
#print axioms two_power_valuation_triangle_equal
#print axioms powers_two_triangle_equilateral_of_odd_triangle
end Erdos213EvenPowerBounds
