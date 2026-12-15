import Submission.Necessary

/-! # A kernel-checked finite sieve for Erdős problem 647

A bit set at position `i` excludes the possibility `n = 360360 * i`. Periodic
masks can be repeated by multiplying by a geometric sum. -/

namespace Erdos647.Fits
namespace Sieve

private def rep (p x r : ℕ) : ℕ := (2 ^ (p * r) - 1) / (2 ^ p - 1) * x

private theorem rep_succ {p : ℕ} (hp : 0 < p) (x r : ℕ) :
    rep p x (r+1) = 2^p * rep p x r + x := by
  have hl : 1 < 2^p := Nat.one_lt_pow hp.ne' (by decide)
  have hlt : 1 ≤ 2^(p*r) := Nat.two_pow_pos _
  have hd : (2:ℕ)^p - 1 ∣ 2^(p*r) - 1 :=
    Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p r)
  have he : (2:ℕ)^(p*(r+1)) - 1 = (2^p * ((2^(p*r) - 1) / (2^p - 1)) + 1) * (2^p-1) := by
    rw [add_mul, mul_assoc, Nat.div_mul_cancel hd, one_mul, Nat.mul_sub_left_distrib,
      mul_one, mul_add, mul_one, pow_add, mul_comm]
    have := Nat.mul_le_mul_left (2^p) hlt
    omega
  unfold rep
  rw [he, Nat.mul_div_cancel _ (by omega), add_mul, one_mul, mul_assoc]

private theorem rep_bit {p x : ℕ} (hp : 0 < p) (hx : x < 2 ^ p) (r i : ℕ)
    (hb : (rep p x r).testBit i = true) : x.testBit (i % p) = true := by
  induction r generalizing i with
  | zero => simp [rep] at hb
  | succ r ih =>
    rw [rep_succ hp, Nat.testBit_two_pow_mul_add _ hx] at hb
    split at hb
    · rename_i h
      rwa [Nat.mod_eq_of_lt h]
    · rename_i h
      have he : (i-p) % p = i % p := by
        conv => rhs; rw [← Nat.sub_add_cancel (show p ≤ i by omega)]
        rw [Nat.add_mod_right]
      rw [← he]
      exact ih _ hb

private def draw {α : Type} (f : α → ℕ) (xs : List α) : ℕ :=
  xs.foldr (fun a b ↦ f a ||| b) 0

private theorem draw_bit {α : Type} {f : α → ℕ} {xs : List α} {i : ℕ}
    (h : (draw f xs).testBit i = true) : ∃ a ∈ xs, (f a).testBit i = true := by
  induction xs with
  | nil => simp [draw] at h
  | cons a xs ih =>
    change (f a ||| draw f xs).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hb'⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem a hb, hb'⟩

private def mask (l r : ℕ) : ℕ × ℕ → ℕ
  | (p,s) => if 1 < p ∧ 360360 % p * s % p = 1 ∧ Nat.Coprime 360360 p ∧
        (24*p)*(24*p)+24 < l then
      let b := draw (fun k ↦ 2^(k*s%p)) shifts
      rep p (b % (2^p)) (r / p + 1)
    else 0

private def single : ℕ × ℕ × ℕ → ℕ
  | (i,k,p) => if k ∈ shifts ∧ 1 < p ∧ Nat.Coprime k p ∧
        (360360*i) % p = k % p ∧ (k*p)*(k*p)+k < 360360*i then 2^i else 0

private theorem mask_ok {i l r p s : ℕ} (h : Fits (360360*i)) (hn : 24 < 360360*i)
    (hl : l ≤ 360360*i) (hb : (mask l r (p,s)).testBit i = true) : False := by
  simp only [mask] at hb
  split at hb
  case isFalse => simp at hb
  rename_i hc
  obtain ⟨hp, hs, hd, ht⟩ := hc
  have hbit := rep_bit (by omega : 0 < p) (Nat.mod_lt _ (Nat.two_pow_pos _)) _ i hb
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hbit
  obtain ⟨k, hk, hkbit⟩ := draw_bit hbit.2
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hkbit
  have hmod : 360360*i ≡ k [MOD p] := by
    have hsinv : 360360*s ≡ 1 [MOD p] := by
      unfold Nat.ModEq
      rw [← Nat.mod_mul_mod, hs, Nat.mod_eq_of_lt hp]
    have hki : k*s ≡ i [MOD p] := hkbit
    exact (hki.symm.mul_left 360360).trans (by
      rw [mul_comm k, ← mul_assoc]
      simpa using hsinv.mul_right k)
  obtain ⟨_, hk', hdk, _⟩ := shift_spec k hk
  have hlim := h.cut hn hk hp (hd.of_dvd_left hdk) hmod
  have hkp := Nat.mul_le_mul_right p hk'
  have := Nat.mul_le_mul hkp hkp
  omega

private theorem single_ok {i j k p : ℕ} (h : Fits (360360*i)) (hn : 24 < 360360*i)
    (hb : (single (j,k,p)).testBit i = true) : False := by
  simp only [single] at hb
  split at hb
  case isFalse => simp at hb
  rename_i hc
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
  subst j
  exact hc.2.2.2.2.not_ge (h.cut hn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)

private theorem check {n : ℕ} (h : Fits n) (hn : 24 < n) (l r : ℕ)
    (ps : List (ℕ × ℕ)) (xs : List (ℕ × ℕ × ℕ)) (hl : l ≤ n)
    (ht : (1 ||| draw (mask l r) ps ||| draw single xs) % (2^r) = 2^r - 1) :
    360360*r ≤ n := by
  obtain ⟨i,rfl⟩ := h.dvd hn
  by_contra! hx
  have hlt : i < r := by omega
  have hb := congrArg (fun x : ℕ ↦ x.testBit i) ht
  simp only [Nat.testBit_mod_two_pow, hlt, Nat.testBit_two_pow_sub_one, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
  rcases hb with ((h0 | hm) | hs)
  · omega
  · obtain ⟨⟨p,s⟩,_,hb⟩ := draw_bit hm
    exact mask_ok h hn hl hb
  · obtain ⟨⟨j,k,p⟩,_,hb⟩ := draw_bit hs
    exact single_ok h hn hb

private def moduli0 : List (ℕ × ℕ) :=
  [(17,14), (19,16), (23,17)]

private def extra0 : List (ℕ × ℕ × ℕ) :=
  []

private def moduli1 : List (ℕ × ℕ) :=
  [(17,14), (19,16), (23,17), (29,5), (31,2), (37,24), (41,15), (43,28), (47,30), (53,49),
    (59,54), (61,37)]

private def extra1 : List (ℕ × ℕ × ℕ) :=
  []

private def moduli2 : List (ℕ × ℕ) :=
  [(17,14), (19,16), (23,17), (29,5), (31,2), (37,24), (41,15), (43,28), (47,30), (53,49),
    (59,54), (61,37), (67,2), (71,69), (73,16), (79,27), (83,67), (89,88), (97,39), (101,63),
    (103,64), (107,20), (109,91), (113,38), (127,25), (131,106), (137,74), (139,56),
    (149,128), (151,100), (157,7), (163,79), (167,122), (173,1), (179,38), (181,148),
    (191,67), (193,20), (197,109), (199,48), (211,113), (223,195), (227,45), (229,221),
    (233,64), (239,216), (241,89), (251,142), (257,95), (263,121), (269,78), (271,120),
    (277,114), (281,231), (283,269), (293,166), (307,217), (311,304), (313,71), (317,147),
    (331,224), (337,63), (347,2), (349,20), (353,333), (359,222), (367,313), (373,151),
    (379,368), (383,285), (389,8), (397,154), (401,75)]

private def extra2 : List (ℕ × ℕ × ℕ) :=
  [(94302,1,449), (122264,9,797), (223307,1,431), (296931,1,22643), (310627,1,2791),
    (327534,1,461), (557705,3,857), (622192,5,1283), (645578,2,15773), (673339,9,4651),
    (681751,1,32491), (693499,1,207973), (755186,2,1307), (843694,1,434881), (881235,1,443),
    (888398,1,5261), (925350,1,259157), (1248908,1,130363), (1350073,1,50359),
    (1432191,1,148471), (1432327,1,443), (1435449,2,547), (1452251,1,76333), (1546961,1,1663),
    (1572534,6,13151), (1600159,1,773), (1692260,1,4001), (1743826,2,10211), (1866331,1,761),
    (1875186,1,619687), (1880677,4,1667), (1905471,1,300137), (1929455,1,808589),
    (1933003,1,6679), (1960350,4,2753), (1972471,2,3433), (2107077,1,19319),
    (2233106,4,53101), (2290342,1,17863), (2391444,1,558223), (2483888,1,523),
    (2490563,1,4723), (2600612,2,76471), (2623406,1,42611), (2629713,2,2837),
    (2687207,4,2683), (2706613,1,541), (2727285,2,326923), (2746962,1,577)]

/-- Lower bound obtained by combining divisibility masks and checking
the remaining individual exclusions. -/
theorem lower {n : ℕ} (h : Fits n) (hn : 24 < n) : 1000000000000 < n := by
  have base := Nat.le_of_dvd (show 0 < n by omega) (h.dvd hn)
  have step0 := check h hn 360360 6 moduli0 extra0 base (by decide +kernel)
  have step1 := check h hn 2162160 652 moduli1 extra1 step0 (by decide +kernel)
  have step2 := check h hn 234954720 2775003 moduli2 extra2 step1 (by decide +kernel)
  omega

end Sieve
end Erdos647.Fits
