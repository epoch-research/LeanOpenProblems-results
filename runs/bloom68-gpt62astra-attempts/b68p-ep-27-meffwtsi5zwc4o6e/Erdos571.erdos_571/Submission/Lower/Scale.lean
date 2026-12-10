import Submission.Lower.Base

/-! # Scaling the root-power host lower bound

The left vertex and the prefix of the right vertex freely parametrize the edges of a
host. We use hosts over binary fields and compare extremal edge densities at two
nearby orders; this does not require the forbidden graph to have no isolated vertices.
-/

namespace RootPow571
open SimpleGraph Finset Filter Asymptotics

private def hostFlag {a s : ℕ} {K : Type} (f : Vec (s+a) K → Vec s K → Vec a K)
    (t : Vec (s+a) K × Vec s K) : Sym2 (HostV a s K) :=
  s(Sum.inl t.1, Sum.inr (Fin.append t.2 (f t.1 t.2)))

private lemma hostFlag_injective {a s : ℕ} {K : Type} (f : Vec (s+a) K → Vec s K → Vec a K) :
    Function.Injective (hostFlag f) := by
  rintro ⟨x,z⟩ ⟨x',z'⟩ h
  simp [hostFlag] at h
  refine Prod.ext h.1 (funext fun i => ?_)
  simpa only [Fin.append_left] using congrFun h.2 (i.castAdd a)

/-- Every left vertex and right prefix determine exactly one edge, irrespective of `f`. -/
theorem host_edges {a s : ℕ} {K : Type} [Fintype K] (f : Vec (s+a) K → Vec s K → Vec a K)
    [DecidableRel (host f).Adj] : (host f).edgeFinset.card = Fintype.card K ^ ((s+a)+s) := by
  classical
  let e : (Vec (s+a) K × Vec s K) ↪ Sym2 (HostV a s K) := ⟨hostFlag f, hostFlag_injective f⟩
  have complete (x y : Vec (s+a) K) (h : (host f).Adj (.inl x) (.inr y)) :
      Fin.append (fun i : Fin s => y (i.castAdd a)) (f x (fun i => y (i.castAdd a))) = y := by
    change f x _ = fun o => y (o.natAdd s) at h
    rw [h, Fin.append_castAdd_natAdd]
  have he : (host f).edgeFinset = univ.map e := by
    ext edge
    constructor
    · induction edge using Sym2.ind with
      | _ v w =>
        rw [mem_edgeFinset, mem_edgeSet]
        intro h
        rcases v with x|y <;> rcases w with x'|y'
        · exact h.elim
        · exact Finset.mem_map.mpr ⟨(x, fun i => y' (i.castAdd a)), mem_univ _, by
            simp [e, hostFlag, complete x y' h]⟩
        · exact Finset.mem_map.mpr ⟨(x', fun i => y (i.castAdd a)), mem_univ _, by
            simp [e, hostFlag, complete x' y h.symm]⟩
        · exact h.elim
    · intro ht
      obtain ⟨⟨x,z⟩, _, rfl⟩ := Finset.mem_map.mp ht
      change s(Sum.inl x, Sum.inr (Fin.append z (f x z))) ∈ (host f).edgeFinset
      rw [mem_edgeFinset, mem_edgeSet]
      simp [host]
  rw [he, card_map, card_univ, Fintype.card_prod, Fintype.card_pi_const,
    Fintype.card_pi_const, ← pow_add]

/-- A binary-field host gives the lower bound at order `2 * (2^m)^(s+a)`. -/
private lemma lower_at_field_order {r a s : ℕ} {l u : Fin (s+a) → Old r a} {L N m : ℕ}
    (h : Safe l u L N) (hm : m ≠ 0) (hN : N ≤ 2^m) :
    (2^m)^((s+a)+s) ≤ extremalNumber (2 * (2^m)^(s+a)) (power l u L) := by
  classical
  let K := GaloisField 2 m
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 2^m := Fintype.card_eq_nat_card.trans (GaloisField.card 2 m hm)
  obtain ⟨f,hf⟩ := h K (hc.symm ▸ hN)
  simpa only [host_edges, HostV, Fintype.card_sum, Vec, Fintype.card_pi_const, hc, two_mul] using
    card_edgeFinset_le_extremalNumber hf

/-- Choose a binary field so that one side of the host already covers `n`,
while overshooting by a factor of at most `2^b`. -/
private lemma next_field_size (b n : ℕ) (hb : 0 < b) (hn : n ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ n ≤ (2^m)^b ∧ (2^m)^b ≤ 2^b * n := by
  let d := 2^b
  have hd : 1 < d := Nat.one_lt_pow hb.ne' (by decide)
  have he (m : ℕ) : ((2 : ℕ)^m)^b = d^m := by
    simp only [d, ← pow_mul, Nat.mul_comm m b]
  refine ⟨Nat.log d n + 1, Nat.succ_ne_zero _, ?_, ?_⟩
  · rw [he]
    exact (Nat.lt_pow_succ_log_self hd n).le
  · rw [he, pow_succ']
    exact Nat.mul_le_mul_left d (Nat.pow_log_le_self d hn)

/-- Restricting to `n` vertices costs at most a constant in edge count when `M ≤ c*n`.
We compare extremal densities rather than assuming extremal numbers are monotone. -/
private lemma extremalNumber_rescale {W : Type*} (H : SimpleGraph W) {n M c : ℕ}
    (hn : 2 ≤ n) (hnM : n ≤ M) (hMc : M ≤ c * n) :
    (extremalNumber M H : ℝ) ≤ (2 * (c : ℝ)^2) * extremalNumber n H := by
  have hnc : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hMc' : (M : ℝ) ≤ c * n := by exact_mod_cast hMc
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hchoose : (M.choose 2 : ℝ) ≤ (2 * (c : ℝ)^2) * n.choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    calc
      (M : ℝ) * (M - 1) / 2 ≤ (M : ℝ)^2 / 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) M]
      _ ≤ ((c : ℝ) * n)^2 / 2 := by gcongr
      _ ≤ _ := by
        have hn'' : (n : ℝ)^2 ≤ 2 * ((n : ℝ) * (n - 1)) := by
          nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
        nlinarith only [mul_le_mul_of_nonneg_left hn'' (sq_nonneg (c : ℝ))]
  apply le_of_mul_le_mul_right _ hnc
  calc
    (extremalNumber M H : ℝ) * n.choose 2 ≤ (extremalNumber n H : ℝ) * M.choose 2 :=
      (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (hn.trans hnM)) hnc).mp
        (antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnM) hnM)
    _ ≤ (extremalNumber n H : ℝ) * ((2 * (c : ℝ)^2) * n.choose 2) :=
      mul_le_mul_of_nonneg_left hchoose (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Since `(s+a) * (2-a/(s+a)) = (s+a)+s`, one side of the host suffices
for the power comparison (the host itself has twice as many vertices). -/
private lemma rpow_le_field_edges {a s n q : ℕ} (ha : 0 < a) (hn : n ≤ q^(s+a)) :
    (n : ℝ) ^ (2 - (a : ℝ) / ((s+a : ℕ) : ℝ)) ≤ (q : ℝ)^((s+a)+s) := by
  have hb : (0 : ℝ) < ((s+a : ℕ) : ℝ) := by exact_mod_cast (show 0 < s+a by omega)
  have hp : 0 ≤ 2 - (a : ℝ) / ((s+a : ℕ) : ℝ) := by
    have h : (a : ℝ) ≤ ((s+a : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left a s
    linarith only [(div_le_one hb).mpr h]
  have he : (((s+a : ℕ) : ℝ)) * (2 - (a : ℝ) / ((s+a : ℕ) : ℝ)) = (((s+a)+s : ℕ) : ℝ) := by
    rw [mul_sub, mul_div_cancel₀ _ hb.ne']
    push_cast
    ring
  calc
    _ ≤ ((q : ℝ)^(s+a)) ^ (2 - (a : ℝ) / ((s+a : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hp
    _ = _ := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), he, Real.rpow_natCast]

/-- A safe host over every sufficiently large characteristic-two extension yields
the root-power extremal lower bound at *every* sufficiently large order. -/
theorem lower_of_safe {r a s : ℕ} (ha : 0 < a) (l u : Fin (s+a) → Old r a) {L N : ℕ}
    (h : Safe l u L N) : Lower l u L := by
  let b := s+a
  let c := 2 * 2^b
  have hb : 0 < b := by dsimp [b]; omega
  refine isBigO_iff.mpr ⟨2 * (c : ℝ)^2, eventually_atTop.mpr ⟨max 2 (N^b), fun n hn => ?_⟩⟩
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  have hNn : N^b ≤ n := (le_max_right ..).trans hn
  obtain ⟨m, hm, hsmall, hlarge⟩ := next_field_size b n hb (by omega)
  let q := 2^m
  have hq : N ≤ q := by
    by_contra! hnq
    exact (Nat.pow_lt_pow_left hnq hb.ne').not_ge (hNn.trans hsmall)
  have hM : n ≤ 2*q^b := hsmall.trans (by change q^b ≤ 2*q^b; omega)
  have hM' : 2*q^b ≤ c*n := calc
    _ ≤ 2*(2^b*n) := Nat.mul_le_mul_left _ hlarge
    _ = c*n := (mul_assoc ..).symm
  have he : q^(b+s) ≤ extremalNumber (2*q^b) (power l u L) := lower_at_field_order h hm hq
  have hr : (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)) ≤ (2 * (c : ℝ)^2) * extremalNumber n (power l u L) := calc
    _ ≤ (q : ℝ)^(b+s) := rpow_le_field_edges ha hsmall
    _ ≤ (extremalNumber (2*q^b) (power l u L) : ℝ) := by exact_mod_cast he
    _ ≤ _ := extremalNumber_rescale _ hn2 hM hM'
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), b] using hr

end RootPow571
