import FormalConjecturesUtil

/-! # Sizes of the near mask-key tables

This elementary address geometry uses only the inactive prefix and quotient coordinates. It
bounds the number of compatible keys for a *fixed* old slot even when the neighboring stage
adds/removes an arbitrary radix factor on either end. Literal guard digits/hues may be absorbed
in the last finite coordinate. The estimates are exact and do not rely on any regularity of the
active charts.
-/

namespace Erdos66.NearKeys
open Finset

/-- Endpoint `y` of a sum leaning against a fixed interval of top quotient must itself have its
quotient in a consecutive interval; its length is at most `U/V+2`. -/
lemma quotient_range {n U V q x y : ℕ} (hU : 0 < U) (hV : 0 < V)
    (hxy : x+y=n) (hx : x/U=q) :
    (n-(U*q+U))/V ≤ y/V ∧ y/V-(n-(U*q+U))/V < U/V + 2 := by
  let b := n-(U*q+U)
  have ha := Nat.div_add_mod x U
  rw [hx] at ha
  have hm := Nat.mod_lt x hU
  have h1 : b ≤ y := by dsimp [b]; omega
  have h2 : y ≤ b+U := by dsimp [b]; omega
  have hl := Nat.div_le_div_right (c:=V) h1
  have hh := Nat.div_le_div_right (c:=V) h2
  change b/V ≤ y/V ∧ y/V-b/V < U/V+2
  rw [Nat.add_div hV] at hh
  split_ifs at hh <;> omega

/-- Equal inactive prefixes at `L` yield equal complementary residues at every divisor `D` of
both prefix moduli, independently of carries and of the charts. -/
lemma residue_agree {n x x' y y' L L' D : ℕ} (hxy : x+y=n) (hxy' : x'+y'=n)
    (hx : x%L=x'%L) (hd : D ∣ L) (hd' : D ∣ L') : y%L'%D = y'%L'%D := by
  rw [Nat.mod_mod_of_dvd _ hd', Nat.mod_mod_of_dvd _ hd']
  exact Nat.ModEq.add_left_cancel ((show x ≡ x' [MOD L] from hx).of_dvd hd)
    (show x+y ≡ x'+y' [MOD D] by rw [hxy,hxy'])

/-- Total number of active full keys at one stage among all integers ≤ `N`. The key may be
arbitrarily elaborate, but its prefix, quotient, and finite descriptor must determine it. -/
lemma cardinal_total {K H : Type*} [Fintype H] (keys : Finset K) (lo hi : K → ℕ)
    (tag : K → H) (inj : ∀ a ∈ keys, ∀ b ∈ keys,
      lo a = lo b → hi a = hi b → tag a = tag b → a = b)
    (L U N : ℕ) (hL : 0<L) (addr : ∀ k ∈ keys, ∃ x ≤ N, lo k=x%L ∧ hi k=x/U) :
    keys.card ≤ L*(N/U+1)*Fintype.card H := by
  classical
  let code := fun k ↦ (lo k,(hi k,tag k))
  let cover := range L ×ˢ (range (N/U+1) ×ˢ (univ : Finset H))
  have hmaps : Set.MapsTo code (↑keys) (↑cover) := by
    intro k hk
    obtain ⟨x,hx,hxl,hxu⟩ := addr k hk
    simp [cover,code,hxu,hxl,Nat.mod_lt _ hL, Nat.lt_succ_of_le (Nat.div_le_div_right hx)]
  have hinj : Set.InjOn code (↑keys) := by
    intro a ha b hb hab
    have := Prod.mk.inj hab
    have := Prod.mk.inj this.2
    exact inj a ha b hb ‹_ ∧ _›.1 this.1 this.2
  simpa [cover,mul_assoc] using Finset.card_le_card_of_injOn code hmaps hinj

/-- Number of possible right-hand keys incident to a fixed left-hand slot: a single changing
radix factor costs precisely `L'/D` on the lower side and at most `U/U' + 2` on the top side. -/
lemma cardinal_neighbors {K H : Type*} [Fintype H] (keys : Finset K) (lo hi : K → ℕ)
    (tag : K → H) (inj : ∀ a ∈ keys, ∀ b ∈ keys,
      lo a = lo b → hi a = hi b → tag a = tag b → a = b)
    (L U L' U' D n r q : ℕ) (hU : 0<U) (hU' : 0<U') (hL' : 0<L')
    (hd : D∣L) (hd' : D∣L')
    (wit : ∀ k ∈ keys, ∃ x y, x+y=n ∧ x%L=r ∧ x/U=q ∧ lo k=y%L' ∧ hi k=y/U') :
    keys.card ≤ (L'/D)*(U/U'+2)*Fintype.card H := by
  classical
  let b := (n-(U*q+U))/U'
  let code := fun k ↦ ((lo k)/D, ((hi k)-b,tag k))
  let cover := range (L'/D) ×ˢ (range (U/U'+2) ×ˢ (univ : Finset H))
  have hmaps : Set.MapsTo code (↑keys) (↑cover) := by
    intro k hk
    obtain ⟨x,y,hxy,hxr,hxq,hyl,hyu⟩ := wit k hk
    have hl := Nat.div_lt_div_of_lt_of_dvd hd' (Nat.mod_lt y hL')
    have hh := (quotient_range hU hU' hxy hxq).2
    simp [cover,code,hyl,hyu,b,hl,hh]
  have hinj : Set.InjOn code (↑keys) := by
    intro a ha c hc hac
    obtain ⟨x,y,hxy,hxr,hxq,hyl,hyu⟩ := wit a ha
    obtain ⟨z,v,hzv,hzr,hzq,hvl,hvu⟩ := wit c hc
    have hquot : lo a / D = lo c / D := congrArg Prod.fst hac
    have hrem : lo a % D = lo c % D := by
      rw [hyl,hvl]; exact residue_agree hxy hzv (hxr.trans hzr.symm) hd hd'
    have hhi : hi a - b = hi c - b := congrArg (fun t ↦ t.2.1) hac
    have htag : tag a = tag c := congrArg (fun t ↦ t.2.2) hac
    have hla := Nat.div_add_mod (lo a) D
    have hlc := Nat.div_add_mod (lo c) D
    rw [hquot,hrem] at hla
    have hba : b ≤ hi a := hyu ▸ (quotient_range hU hU' hxy hxq).1
    have hbc : b ≤ hi c := hvu ▸ (quotient_range hU hU' hzv hzq).1
    exact inj a ha c hc (hla.symm.trans hlc) (by omega) htag
  simpa [cover,mul_assoc] using Finset.card_le_card_of_injOn code hmaps hinj

/-- Convert a literal support-address bound into a row-sum upper bound for the
nonnegative weighted graph used in the two-stage Chernoff inequality. -/
lemma rowMass_le {K H : Type*} [Fintype H] (keys : Finset K) (lo hi : K → ℕ)
    (tag : K → H) (inj : ∀ a ∈ keys, ∀ b ∈ keys,
      lo a = lo b → hi a = hi b → tag a = tag b → a = b)
    (L U L' U' D n r q : ℕ) (hU : 0<U) (hU' : 0<U') (hL' : 0<L')
    (hd : D∣L) (hd' : D∣L')
    (weight prob : K → ℝ) {W p : ℝ} (hW : 0 ≤ W) (hp : 0 ≤ p)
    (hw : ∀ k ∈ keys, weight k ≤ W)
    (hprob : ∀ k ∈ keys, 0 ≤ prob k ∧ prob k ≤ p)
    (wit : ∀ k ∈ keys, weight k ≠ 0 →
      ∃ x y, x+y=n ∧ x%L=r ∧ x/U=q ∧ lo k=y%L' ∧ hi k=y/U') :
    ∑ k ∈ keys, prob k * weight k ≤
      ((L'/D)*(U/U'+2)*Fintype.card H : ℕ) * (p * W) := by
  classical
  let S := keys.filter (fun k ↦ weight k ≠ 0)
  have hmem {k} (hk : k ∈ S) : k ∈ keys := (Finset.mem_filter.mp hk).1
  have hcard := cardinal_neighbors S lo hi tag
    (fun a ha b hb ↦ inj a (hmem ha) b (hmem hb)) L U L' U' D n r q hU hU' hL' hd hd'
    (fun k hk ↦ wit k (hmem hk) (Finset.mem_filter.mp hk).2)
  have heq : ∑ k ∈ keys, prob k * weight k = ∑ k ∈ S, prob k * weight k := by
    apply (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset ..) _ (by simp)).symm
    intro a ha
    have : weight a = 0 := by simpa [S, (Finset.mem_sdiff.mp ha).1] using (Finset.mem_sdiff.mp ha).2
    simp [this]
  rw [heq]
  calc ∑ k ∈ S, prob k * weight k ≤ ∑ _ ∈ S, p*W := by
         apply Finset.sum_le_sum
         intro k hk
         exact (mul_le_mul_of_nonneg_left (hw k (hmem hk)) (hprob k (hmem hk)).1).trans
           (mul_le_mul_of_nonneg_right (hprob k (hmem hk)).2 hW)
       _ = (S.card : ℝ)*(p*W) := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hp hW)

end Erdos66.NearKeys

#print axioms Erdos66.NearKeys.cardinal_total
#print axioms Erdos66.NearKeys.rowMass_le
