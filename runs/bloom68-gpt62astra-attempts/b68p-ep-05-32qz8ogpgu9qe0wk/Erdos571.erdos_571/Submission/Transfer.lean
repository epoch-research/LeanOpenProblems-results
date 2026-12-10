import Submission.Reservoir
import Submission.RichEmbed
import Submission.Light
import Submission.Sieve
import Submission.Regular

/-! Transfer from an almost regular graph to a dense capped shadow. -/
namespace Ex571
open Finset SimpleGraph

/-- Choose the reservoir parameters required for embedding before requesting the
richness and degree thresholds that guarantee those parameters. -/
theorem heavy_lemma : HeavyLemma := by
  intro k j K Z B h hj hjk
  obtain ⟨m, S, embed⟩ := reservoir_embed k j B h hj hjk
  obtain ⟨M, D, find⟩ := reservoir_lemma j K Z B h m S hj
  refine ⟨M, D, ?_⟩
  intro V _ G c d proper hd deg A paths bound rich mass
  exact embed G A paths bound (find G c d proper hd deg A paths bound rich mass)

/-- Transport a capped shadow along an injective graph homomorphism. The inverse
on the image of the edge set recovers the correct middle for each mapped edge. -/
theorem Caps.copy_counts {W V : Type} {J : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
    (H : Caps J k) (f : J.Copy G) :
    ∃ M : Caps G k, M.L.card = H.L.card ∧ M.R.card = H.R.card ∧ M.E.card = H.E.card := by
  classical
  let g := f.toEmbedding
  let p := g.prodMap g
  let : Nonempty (W × W) := ⟨(H.s, H.t)⟩
  let mid (b : V × V) := (H.mid (Function.invFun p b)).map g
  have mid_map (e : W × W) : mid (p e) = (H.mid e).map g := by
    dsimp only [mid]
    rw [Function.leftInverse_invFun p.injective e]
  have mem_sides (x : W) : g x ∈ H.L.map g ∪ H.R.map g ↔ x ∈ H.L ∪ H.R := by
    simp only [mem_union, mem_map']
  let M : Caps G k := {
    s := g H.s, t := g H.t, st := g.injective.ne H.st
    L := H.L.map g, R := H.R.map g, disj := (disjoint_map g).mpr H.disj
    outside := ⟨fun hs => H.outside.1 ((mem_sides _).mp hs),
      fun ht => H.outside.2 ((mem_sides _).mp ht)⟩
    leftAdj := forall_mem_map.mpr fun x hx => f.toHom.map_adj (H.leftAdj x hx)
    rightAdj := forall_mem_map.mpr fun x hx => f.toHom.map_adj (H.rightAdj x hx)
    E := H.E.map p
    ends := forall_mem_map.mpr fun e he =>
      ⟨mem_map_of_mem g (H.ends e he).1, mem_map_of_mem g (H.ends e he).2⟩
    mid := mid
    len := forall_mem_map.mpr fun e he => by rw [mid_map, List.length_map, H.len e he]
    chain := forall_mem_map.mpr fun e he => by
      rw [mid_map]
      change (g e.1 :: (H.mid e).map g ++ [g e.2]).IsChain G.Adj
      simpa only [List.map_cons, List.map_append, List.map_nil] using
        List.isChain_map_of_isChain (S := G.Adj) g (fun _ _ => f.toHom.map_adj) (H.chain e he)
    nodup := forall_mem_map.mpr fun e he => by rw [mid_map]; exact (H.nodup e he).map g.injective
    privateV := forall_mem_map.mpr fun e he => by
      rw [mid_map]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hs, ht, hLR⟩ := H.privateV e he w hw
      exact ⟨g.injective.ne hs, g.injective.ne ht, fun h => hLR ((mem_sides w).mp h)⟩
    privateE := forall_mem_map.mpr fun e he => forall_mem_map.mpr fun a ha hne => by
      rw [mid_map, mid_map]
      exact List.disjoint_map g.injective (H.privateE e he a ha fun h => hne (congrArg p h)) }
  exact ⟨M, card_map g, card_map g, card_map p⟩

/-- If the coefficient is smaller than `x` raised to the exponent gap,
then multiplying by `x ^ s` is still strictly below the desired power. -/
private theorem mul_rpow_lt_pow_of_root_lt {b x r s : ℝ} {j : ℕ} (hb : 0 ≤ b)
    (hr : 0 < r) (hrs : r + s = j) (hx : b ^ (1 / r) < x) : b * x ^ s < x ^ j := by
  have hx₀ := (Real.rpow_nonneg hb _).trans_lt hx
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg hb _) hx hr
  rw [one_div, Real.rpow_inv_rpow hb hr.ne'] at h
  calc
    b * x ^ s < x ^ r * x ^ s := mul_lt_mul_of_pos_right h (Real.rpow_pos_of_pos hx₀ _)
    _ = x ^ j := by rw [← Real.rpow_add hx₀, hrs, Real.rpow_natCast]

private theorem exists_bicaps_size {C u : ℝ} (hC : 0 < C) (hu' : u < 1) :
    ∃ h : ℕ, C * (2 * (h : ℝ)) ^ (1 + u) < (h : ℝ) ^ 2 := by
  let b := C * (2 : ℝ) ^ (1 + u)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨h, hh⟩ := exists_nat_gt (b ^ (1 / (1 - u)))
  refine ⟨h, ?_⟩
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg h), ← mul_assoc]
  exact mul_rpow_lt_pow_of_root_lt hb (sub_pos.mpr hu') (by push_cast; ring) hh

/-- Tune the minimum degree coefficient before regularizing. The exponent gap
`(k+2) - (1+u)` converts the degree lower bound into exactly one factor of `n`.
The path and packing counts supply the other half of the inequality. -/
private theorem light_threshold (k K D Z Q : ℕ) {C u : ℝ}
    (ha : 0 < (k : ℝ) + 1 - u) (hC : 0 < C) (hu : 0 ≤ u) :
    ∃ P : ℝ, ∀ n d : ℕ, 0 < n → P * (n : ℝ) ^ (1 / ((k : ℝ) + 1 - u)) < d →
      D ≤ d ∧ ∀ A m e : ℕ, n * d^(k+2) ≤ Z*A → m ≤ 2*(K*d) → A ≤ Q*n^2*e →
        C * (m : ℝ) ^ (1 + u) < e := by
  let a := (k : ℝ) + 1 - u
  let v := 1 / a
  let b := (Z : ℝ) * Q * C * (2 * (K : ℝ)) ^ (1 + u)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let P := max (D : ℝ) (b ^ v)
  refine ⟨P, ?_⟩
  intro n d hn hd
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_of_lt hn
  have hDP : (D : ℝ) ≤ P := le_max_left ..
  have hDd : (D : ℝ) < d := calc
    (D : ℝ) ≤ P := hDP
    _ ≤ P * (n : ℝ) ^ v := le_mul_of_one_le_right ((Nat.cast_nonneg D).trans hDP)
      (Real.one_le_rpow hn₁ (one_div_pos.mpr ha).le)
    _ < d := hd
  refine ⟨by exact_mod_cast hDd.le, ?_⟩
  intro A m e hA hm he
  have hroot : (b * (n : ℝ)) ^ v < d := calc
    _ = b ^ v * (n : ℝ) ^ v := Real.mul_rpow hb (Nat.cast_nonneg n)
    _ ≤ P * (n : ℝ) ^ v := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    _ < d := hd
  have gain : b * n * (d : ℝ) ^ (1 + u) < (d : ℝ) ^ (k+2) :=
    mul_rpow_lt_pow_of_root_lt (mul_nonneg hb (Nat.cast_nonneg n)) ha (by push_cast; ring) hroot
  have count : d^(k+2) ≤ Z*Q*n*e := Nat.le_of_mul_le_mul_left (calc
    n * d^(k+2) ≤ Z*A := hA
    _ ≤ Z*(Q*n^2*e) := Nat.mul_le_mul_left _ he
    _ = n*(Z*Q*n*e) := by ring) hn
  have hm' : (m : ℝ) ≤ 2 * (K : ℝ) * d := by rw [mul_assoc]; exact_mod_cast hm
  have hsize := Real.rpow_le_rpow (Nat.cast_nonneg m) hm' (by linarith : 0 ≤ 1 + u)
  apply lt_of_mul_lt_mul_left (a := (Z : ℝ) * Q * n) _ (by positivity)
  calc
    _ ≤ (Z : ℝ) * Q * n * (C * (2 * (K : ℝ) * d) ^ (1 + u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize hC.le) (by positivity)
    _ = b * n * (d : ℝ) ^ (1 + u) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) (Nat.cast_nonneg d)]
      dsimp only [b]; ring
    _ < (d : ℝ) ^ (k+2) := gain
    _ ≤ _ := by exact_mod_cast count

/-- At exponent `1 / (k+1-u)`, every sufficiently dense properly colored host
contains a capped shadow of arbitrarily large normalized `1+u` density. -/
theorem capped_transfer (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u) (hu' : u < 1) :
    Transfer k u (1 / ((k : ℝ) + 1 - u)) := by
  classical
  let a := (k : ℝ) + 1 - u
  let v := 1 / a
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 1 < a := by dsimp only [a]; linarith
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hv : 0 < v := one_div_pos.mpr ha₀
  have hv' : v < 1 := (div_lt_iff₀ ha₀).mpr (by simpa using ha)
  obtain ⟨K, regularize⟩ := regular_lemma v hv hv'
  intro C hC
  obtain ⟨h, hh⟩ := exists_bicaps_size hC hu'
  obtain ⟨B, D, Z, _, split⟩ := path_dichotomy heavy_lemma k K h hk
  obtain ⟨Q, pack⟩ := light_lemma k B hk
  obtain ⟨P, threshold⟩ := light_threshold k K D Z Q ha₀ hC hu
  obtain ⟨T, hT, reg⟩ := regularize P
  refine ⟨T, hT, ?_⟩
  intro V _ G c proper dense
  obtain ⟨W, fW, J, f, d, hW, hd, deg⟩ := reg G dense
  obtain ⟨hDd, density⟩ := threshold (Fintype.card W) d (Fintype.card_pos_iff.mpr hW) hd
  have properJ : Proper J (c ∘ f) := fun _ _ hxy => proper (f.toHom.map_adj hxy)
  obtain ⟨H, hH⟩ : ∃ H : Caps J k, C * ((H.L.card + H.R.card : ℕ) : ℝ) ^ (1+u) < H.E.card := by
    rcases split J (c ∘ f) d hW properJ hDd deg with ⟨H, hL, hR, hE⟩ | ⟨A, hA, paths, bound, mass⟩
    · refine ⟨H, ?_⟩
      rw [hE, card_product, hL, hR]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← two_mul, pow_two] using hh
    · obtain ⟨H, size, packed⟩ := pack J (K*d) (fun x => (deg x).2) A hA paths bound
      exact ⟨H, density A.card _ _ mass size packed⟩
  obtain ⟨M, hL, hR, hE⟩ := H.copy_counts f
  exact ⟨M, by simpa only [hL, hR, hE] using hH⟩

end Ex571
