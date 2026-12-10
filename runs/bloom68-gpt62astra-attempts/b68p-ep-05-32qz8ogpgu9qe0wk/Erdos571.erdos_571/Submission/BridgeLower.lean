import Submission.Common

/-! Padding forbidden-graph-free hosts and interpolating a lower bound at geometric sizes. -/

namespace Ex571
open SimpleGraph Filter Asymptotics
noncomputable section

/-- Padding `G` with isolated vertices preserves freeness once `G` has room for all of `H`.
Only the images of the support of `H` need to be prescribed in the old host. -/
theorem free_map_of_card_le {W V X : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (f : V ↪ X) (hWV : Fintype.card W ≤ Fintype.card V) (hG : H.Free G) :
    H.Free (G.map f) := by
  classical
  rintro ⟨k⟩
  have hp (v : H.support) : ∃ x, f x = k v := by
    obtain ⟨w, hvw⟩ := H.mem_support.mp v.property
    obtain ⟨x, _, _, hx, _⟩ := (map_adj f G _ _).mp (k.toHom.map_adj hvw)
    exact ⟨x, hx⟩
  choose pull hpull using hp
  have hi : Function.Injective pull := by
    intro u v huv
    apply Subtype.ext
    apply k.injective
    exact (hpull u).symm.trans ((congrArg f huv).trans (hpull v))
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hWV
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun v : H.support => j v) pull
    (j.injective.comp Subtype.val_injective) hi
  apply hG
  refine ⟨⟨⟨fun v => σ (j v), ?_⟩, σ.injective.comp j.injective⟩⟩
  intro u v huv
  rw [hσ ⟨u, huv.mem_support_left⟩, hσ ⟨v, huv.mem_support_right⟩]
  apply (map_adj_apply (f := f)).mp
  rw [hpull, hpull]
  exact k.toHom.map_adj huv

/-- `ex(k,H)` is nondecreasing in `k` on the range `k ≥ |V(H)|`, even for `H` with
isolated vertices. -/
theorem extremalNumber_mono_of_card_le {W : Type*} [Fintype W] (H : SimpleGraph W) {k n : ℕ}
    (hH : Fintype.card W ≤ k) (hkn : k ≤ n) : extremalNumber k H ≤ extremalNumber n H := by
  classical
  conv_lhs => rw [← Fintype.card_fin k]
  apply (extremalNumber_le_iff H _).2
  intro G inst hfree
  have hf := free_map_of_card_le (Fin.castLEEmb hkn) (by simpa only [Fintype.card_fin] using hH) hfree
  rw [← card_edgeFinset_map (Fin.castLEEmb hkn) G]
  have he := card_edgeFinset_le_extremalNumber hf
  rw [Fintype.card_fin] at he
  convert! he

/-- Pick the last witness size `2 * B ^ m` not exceeding `n`. -/
private lemma geometric_scale {B M n : ℕ} (hB : 1 < B) (hn : 2 * B ^ M ≤ n) :
    ∃ m, M ≤ m ∧ 2 * B ^ m ≤ n ∧ n ≤ (2 * B) * B ^ m := by
  let m := Nat.log B (n / 2)
  have hM : B ^ M ≤ n / 2 := by omega
  have hpos : 0 < B ^ M := pow_pos (by omega) _
  have hlo : B ^ m ≤ n / 2 := Nat.pow_log_le_self B (by omega)
  have hhi : n / 2 < B ^ (m + 1) := Nat.lt_pow_succ_log_self hB _
  refine ⟨m, Nat.le_log_of_pow_le hB hM, by omega, ?_⟩
  calc n ≤ 2 * B ^ (m + 1) := by omega
       _ = (2 * B) * B ^ m := by rw [pow_succ]; ac_rfl

open scoped Classical in
/-- Geometric finite witnesses give the extremal lower bound at *all* sufficiently large
sizes. No assumption on isolated vertices of `T.power t` is needed. -/
theorem geometric_lower (T : Tpl) (t m0 : ℕ) (ha : 0 < T.a) (hb : T.a ≤ T.b)
    (h : ∀ m ≥ m0, ∃ G : SimpleGraph (Fin (2 * (2 ^ m) ^ T.b)),
      (T.power t).Free G ∧ (2 ^ m) ^ (2 * T.b - T.a) ≤ G.edgeFinset.card) :
    (fun n : ℕ => (n : ℝ) ^ (2 - (T.a : ℝ) / T.b)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (T.power t) : ℝ)) := by
  let B := (2 : ℕ) ^ T.b
  let p := 2 - (T.a : ℝ) / T.b
  have hbpos : 0 < T.b := ha.trans_le hb
  have hB : 1 < B := Nat.one_lt_pow hbpos.ne' (by decide)
  have hbr : 0 < (T.b : ℝ) := by exact_mod_cast hbpos
  have hab : (T.a : ℝ) / T.b ≤ 1 := (div_le_one hbr).2 (by exact_mod_cast hb)
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hexp : (T.b : ℝ) * p = ((2 * T.b - T.a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    dsimp [p]
    field_simp [hbr.ne']
  let M := max m0 (Fintype.card (T.PV t))
  apply IsBigO.of_bound ((2 * (B : ℝ)) ^ p)
  apply (eventually_ge_atTop (2 * B ^ M)).mono
  intro n hn
  obtain ⟨m, hm, hlo, hhi⟩ := geometric_scale hB hn
  obtain ⟨G, hG, hedge⟩ := h m ((le_max_left ..).trans hm)
  let q := (2 : ℕ) ^ m
  have hq : q ^ T.b = B ^ m := pow_right_comm 2 m T.b
  have hcard : Fintype.card (T.PV t) ≤ m := (le_max_right ..).trans hm
  have hpow : m < B ^ m := Nat.lt_pow_self hB
  have hmono := extremalNumber_mono_of_card_le (T.power t) (k := 2 * q ^ T.b) (n := n)
    (by rw [hq]; omega) (by rwa [hq])
  have hed : q ^ (2 * T.b - T.a) ≤ extremalNumber n (T.power t) := by
    refine hedge.trans (le_trans ?_ hmono)
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hG
  have hnr : (n : ℝ) ≤ (2 * (B : ℝ)) * (q : ℝ) ^ T.b := by
    exact_mod_cast (show n ≤ (2 * B) * q ^ T.b by rwa [hq])
  change ‖(n : ℝ) ^ p‖ ≤ (2 * (B : ℝ)) ^ p * ‖(extremalNumber n (T.power t) : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ p ≤ ((2 * (B : ℝ)) * (q : ℝ) ^ T.b) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hnr hp
       _ = (2 * (B : ℝ)) ^ p * (q : ℝ) ^ (2 * T.b - T.a) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast_mul (Nat.cast_nonneg _), hexp, Real.rpow_natCast]
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hed) (by positivity)

end
end Ex571
