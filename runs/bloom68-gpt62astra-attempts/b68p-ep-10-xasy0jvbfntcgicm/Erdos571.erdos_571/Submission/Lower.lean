import Submission.AlgHost
import Submission.AlgSelect
import Submission.AlgObstruction

/-!
# Lower bound from algebraic hosts

The group threshold is independent of the extension degree and of the forbidden
graph. We first count edges at the host orders, then use antitonicity of the
extremal edge density to pass to intermediate orders.
-/

namespace Erdos571
open SimpleGraph Filter

/-- An ordered host edge gives an unordered graph edge without any loss: its
left and right endpoints can be distinguished by their sum tags. -/
private theorem host_card_le_extremal {K W : Type} [Field K] [Fintype K]
    {a b L t : ℕ} (C : CoIdx a L t → K) {H : SimpleGraph W}
    (hfree : H.Free (algHostGraph b C)) :
    Nat.card (HostEdges b C) ≤ extremalNumber (2 * Fintype.card K ^ b) H := by
  classical
  let f (e : HostEdges b C) : (algHostGraph b C).edgeSet :=
    ⟨s(Sum.inl e.1.1, Sum.inr e.1.2), e.2⟩
  have hf : Function.Injective f := by
    intro e e' he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj hl) (Sum.inr.inj hr))
    · cases hl
  calc
    Nat.card (HostEdges b C) ≤ Nat.card (algHostGraph b C).edgeSet :=
      Nat.card_le_card_of_injective f hf
    _ = (algHostGraph b C).edgeFinset.card := by rw [Nat.card_eq_fintype_card, card_edgeSet]
    _ ≤ _ := by
      simpa only [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, two_mul] using
        card_edgeFinset_le_extremalNumber hfree

/-- One group threshold forbids copies of every graph forcing those groups,
while all sufficiently large extension degrees give dense hosts. -/
private theorem bound_at_host_orders (r a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t > 0, ∃ p > 1, ∃ z₀ : ℕ, ∀ (W : Type) (H : SimpleGraph W),
      (∀ (X : Type) (G : SimpleGraph X), H ⊑ G → Groups G r a b t) →
      ∀ z ≥ z₀, (p^z)^(2*b-a) ≤ extremalNumber (2*(p^z)^b) H * 2 := by
  let s := b*r + 2
  let t' := b*s
  let L := dirCount (b+b) t'
  have hs : 2 ≤ s := by dsimp [s]; omega
  have ht' : 2 ≤ t' := hs.trans (Nat.le_mul_of_pos_left s (ha.trans_le hab))
  have hdir : (b+b)*t'*t' < L := Nat.lt_succ_self _
  have dim : b*(r+a*s) < a*t'+s := by dsimp [t', s]; nlinarith only
  obtain ⟨p, hpL, hp⟩ := Nat.exists_infinite_primes L
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D, hD⟩ := alg_obstruction p a (b+b) L t' s (b*(r+a*s)) hpL hdir (by omega) dim
  obtain ⟨t, ht, hconfig⟩ := AlgSelect.groups_config p r a b L s D ha
  obtain ⟨z₀, hz₀, hhost⟩ := alg_host p a b L t' D ha hab ((Nat.zero_le _).trans_lt hdir)
    ht' hpL hdir
  refine ⟨t, ht, p, hp.one_lt, z₀, ?_⟩
  intro W H hforce z hz
  obtain ⟨C, hC, he⟩ := hhost z hz
  have hfree : H.Free (algHostGraph b C) := fun h =>
    (hD (GaloisField p z)).false (hconfig _ C hC (hforce _ _ h)).some
  let : Fintype (GaloisField p z) := Fintype.ofFinite _
  have horder : Fintype.card (GaloisField p z) = p^z :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p z (hz₀.trans_le hz).ne')
  have hcount := host_card_le_extremal C hfree
  rw [horder] at hcount
  exact he.trans (Nat.mul_le_mul_right 2 hcount)

/-- Use the first geometric order at least `n`: the preceding order is less
than `n`, so overshooting costs at most a factor of `k`. -/
private theorem exists_host_order {k z₀ n : ℕ} (hk : 1 < k) (hn : 2 * k^z₀ < n) :
    ∃ z ≥ z₀, n ≤ 2 * k^z ∧ 2 * k^z ≤ k * n := by
  have hex : ∃ z : ℕ, n ≤ 2 * k^z :=
    ⟨n, (Nat.lt_pow_self hk).le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))⟩
  let z := Nat.find hex
  have hz : n ≤ 2 * k^z := Nat.find_spec hex
  have hz₀ : z₀ < z := by
    by_contra! hle
    exact (hn.trans_le hz).not_ge (Nat.mul_le_mul_left 2 (pow_le_pow_right' hk.le hle))
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero (show z ≠ 0 by omega)
  have hwlt : 2 * k^w < n := lt_of_not_ge (Nat.find_min hex (show w < z by omega))
  refine ⟨z, hz₀.le, hz, ?_⟩
  rw [hw, pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 * k^w) k]
  exact Nat.mul_le_mul_left k hwlt.le

/-- Antitonicity of the extremal edge density bounds the loss from reducing
the order from `N` to `n`. This does not require any condition on `H`. -/
private theorem extremal_at_larger_order {W : Type} (H : SimpleGraph W) {n N k : ℕ}
    (hn : 2 ≤ n) (hN : n ≤ N) (hNk : N ≤ k*n) :
    (extremalNumber N H : ℝ) ≤ (2 * (k : ℝ)^2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hNk' : (N : ℝ) ≤ (k : ℝ)*n := by exact_mod_cast hNk
  have hchoose : (N.choose 2 : ℝ) ≤ (2 * (k : ℝ)^2) * n.choose 2 := calc
    _ = (N : ℝ) * (N-1) / 2 := Nat.cast_choose_two ℝ N
    _ ≤ (N : ℝ)^2 / 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((k : ℝ)*n)^2 / 2 := by gcongr
    _ ≤ _ := by
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg (sq_nonneg (k : ℝ))
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn'))]
  have hnpos : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hNpos : (0 : ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos (hn.trans hN)
  have hratio := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hN) hN
  apply (mul_le_mul_iff_left₀ hnpos).mp
  calc
    _ ≤ (extremalNumber n H : ℝ) * N.choose 2 := (div_le_div_iff₀ hNpos hnpos).mp hratio
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (k : ℝ)^2) * n.choose 2) :=
      mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A power lower bound along `2*k^z` extends to all sufficiently large orders. -/
private theorem interpolate_geometric {W : Type} (H : SimpleGraph W) {k z₀ : ℕ}
    (hk : 1 < k) {u C : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hseq : ∀ z ≥ z₀, ((2 * k^z : ℕ) : ℝ)^u ≤ C * extremalNumber (2 * k^z) H) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ)^u) (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C * (2 * (k : ℝ)^2), eventually_atTop.mpr ⟨2 * k^z₀ + 1, ?_⟩⟩
  intro n hn
  have hn₂ : 2 ≤ n := by have := Nat.pow_pos (n := z₀) (zero_lt_one.trans hk); omega
  obtain ⟨z, hz, hsmall, hlarge⟩ := exists_host_order hk (show 2 * k^z₀ < n by omega)
  change ‖(n : ℝ)^u‖ ≤ (C * (2 * (k : ℝ)^2)) * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ)^u ≤ ((2 * k^z : ℕ) : ℝ)^u :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall) hu
    _ ≤ _ := hseq z hz
    _ ≤ C * ((2 * (k : ℝ)^2) * extremalNumber n H) :=
      mul_le_mul_of_nonneg_left (extremal_at_larger_order H hn₂ hsmall hlarge) hC
    _ = _ := (mul_assoc ..).symm

/-- The exponent at a host order `2*q^b` corresponds to the natural-number
power of the field order `q` in the edge bound. -/
private theorem host_order_rpow {a b : ℕ} (hb : 0 < b) (hab : a ≤ b) (q : ℕ) :
    ((2 * q^b : ℕ) : ℝ)^(2 - (a : ℝ)/b) = (2 : ℝ)^(2 - (a : ℝ)/b) * (q : ℝ)^(2*b-a) := by
  have he : (b : ℝ) * (2 - (a : ℝ)/b) = ((2*b-a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2*b), Nat.cast_mul, Nat.cast_two]
    field_simp [Nat.cast_ne_zero.mpr hb.ne']
  rw [Nat.cast_mul, Nat.cast_two, Nat.cast_pow, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg q), he, Real.rpow_natCast]

/-- Graphs whose copies force sufficiently many disjoint groups have extremal
number at least of order `n^(2-a/b)`. -/
theorem groups_lower (r a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ t > 0, ∀ (W : Type) (H : SimpleGraph W),
      (∀ (X : Type) (G : SimpleGraph X), H ⊑ G → Groups G r a b t) →
      Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ)^(2 - (a : ℝ)/b))
        (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  obtain ⟨t, ht, p, hp, z₀, hhost⟩ := bound_at_host_orders r a b ha hab
  refine ⟨t, ht, ?_⟩
  intro W H hforce
  have hb := ha.trans_le hab
  let u := 2 - (a : ℝ)/b
  have hu : 0 ≤ u := by
    have hratio : (a : ℝ)/b ≤ 1 := (div_le_one (Nat.cast_pos.mpr hb)).2 (by exact_mod_cast hab)
    dsimp [u]; linarith
  apply interpolate_geometric H (k := p^b) (z₀ := z₀) (one_lt_pow₀ hp hb.ne') hu
    (C := (2 : ℝ)^u * 2) (by positivity)
  intro z hz
  have hswap : (p^b)^z = (p^z)^b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b z]
  rw [hswap]
  have hbound : ((p^z : ℕ) : ℝ)^(2*b-a) ≤ (extremalNumber (2*(p^z)^b) H : ℝ) * 2 := by
    exact_mod_cast hhost W H hforce z hz
  calc
    ((2*(p^z)^b : ℕ) : ℝ)^u = (2 : ℝ)^u * ((p^z : ℕ) : ℝ)^(2*b-a) :=
      host_order_rpow hb hab _
    _ ≤ (2 : ℝ)^u * ((extremalNumber (2*(p^z)^b) H : ℝ) * 2) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by ring

end Erdos571
