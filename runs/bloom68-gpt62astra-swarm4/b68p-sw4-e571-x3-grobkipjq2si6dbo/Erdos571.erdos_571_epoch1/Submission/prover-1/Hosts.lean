import FormalConjecturesUtil

/-! Finite-field incidence hosts and a geometric-mesh lower bound. -/

open Filter SimpleGraph MvPolynomial
open scoped Finset

namespace Erdos571

def incidenceHost {L S T : Type*} (f : L → S → T) : SimpleGraph (L ⊕ S × T) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => f x y.1 = y.2
    | _, _ => False
  symm.symm v w := by cases v <;> cases w <;> exact id

lemma incidenceHost_edgeSet {L S T : Type*} (f : L → S → T) :
    (incidenceHost f).edgeSet =
      .range (fun z : L × S ↦ s(.inl z.1, .inr (z.2, f z.1 z.2))) := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  cases x <;> cases y <;> simp [incidenceHost, mem_edgeSet, Set.mem_range, Prod.ext_iff]

lemma incidenceHost_edge_count {L S T : Type*} [Fintype L] [Fintype S] [Fintype T]
    (f : L → S → T) [DecidableRel (incidenceHost f).Adj] :
    (incidenceHost f).edgeFinset.card = Fintype.card L * Fintype.card S := by
  classical
  rw [edgeFinset_card, ← Nat.card_eq_fintype_card, incidenceHost_edgeSet]
  have hi : Function.Injective (fun z : L × S ↦ s(.inl z.1, .inr (z.2, f z.1 z.2)) : L × S → Sym2 (L ⊕ S × T)) := by
    intro z w h
    simp [Prod.ext_iff] at h ⊢
    exact ⟨h.1, h.2.1⟩
  rw [Nat.card_range_of_injective hi, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem exists_eval_ne_zero_fin {K : Type*} [Field K] [Fintype K] {m : ℕ}
    {P : MvPolynomial (Fin m) K} (hP : P ≠ 0) (hdeg : P.totalDegree < Fintype.card K) :
    ∃ x, eval x P ≠ 0 := by
  classical
  by_contra! h
  have hZ := schwartz_zippel_totalDegree hP (Finset.univ : Finset K)
  simp [h, Finset.filter_true, Fintype.card_pi] at hZ
  have hcard : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hdeg' : (P.totalDegree : ℚ≥0) < Fintype.card K := by exact_mod_cast hdeg
  exact (not_le_of_gt ((div_lt_one hcard).mpr hdeg')) (by simpa [ne_of_gt hcard] using hZ)

theorem exists_aeval_ne_zero_large_field {k K ι : Type*} [Field k] [Field K]
    [Algebra k K] [Fintype ι] [Fintype K] {P : MvPolynomial ι k} (hP : P ≠ 0)
    (hdeg : P.totalDegree < Fintype.card K) : ∃ c : ι → K, aeval c P ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let p := renameEquiv k e P
  have hp : p ≠ 0 := by simpa only [map_zero] using (renameEquiv k e).injective.ne hP
  let q := map (algebraMap k K) p
  have hq : q ≠ 0 := by simpa [q] using ((MvPolynomial.map_injective _ (algebraMap k K).injective).ne hp)
  have hd₁ : q.totalDegree = p.totalDegree := by
    simp [q, MvPolynomial.totalDegree, support_map_of_injective _ (algebraMap k K).injective]
  have hd : q.totalDegree < Fintype.card K := by
    rwa [hd₁,totalDegree_renameEquiv e P]
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_fin hq hd
  refine ⟨x ∘ e, ?_⟩
  simpa [p, q, aeval_def, eval_map, eval₂_rename, renameEquiv_apply] using hx

lemma extremalNumber_compare {W : Type*} (H : SimpleGraph W) {n N C : ℕ}
    (hn : 2 ≤ n) (hle : n ≤ N) (hN : N ≤ C*n) :
    (extremalNumber N H : ℝ) ≤ (2*C^2) * (extremalNumber n H : ℝ) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (N:ℝ) ≤ C*(n:ℝ) := by exact_mod_cast hN
  have hchoose : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hchoose' : 0 < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hle)
  have hav := antitoneOn_extremalNumber_div_choose_two H (show n ∈ Set.Ici 2 from hn)
    (show N ∈ Set.Ici 2 from hn.trans hle) hle
  have hprod := (div_le_div_iff₀ hchoose' hchoose).1 hav
  have hmul : (N.choose 2 : ℝ) ≤ 2*(C:ℝ)^2*(n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    calc
      (N:ℝ)*(N-1)/2 ≤ (N:ℝ)^2 / 2 := by nlinarith [show 0 ≤ (N:ℝ) by positivity]
      _ ≤ ((C:ℝ)*(n:ℝ))^2 / 2 := by gcongr
      _ = (C:ℝ)^2 * ((n:ℝ)^2/2) := by ring
      _ ≤ (C:ℝ)^2 * ((n:ℝ)*(n-1)) := by gcongr; nlinarith [mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sub_nonneg.mpr hn')]
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ hchoose).mp
  calc
    (extremalNumber N H : ℝ)*(n.choose 2 : ℝ) ≤ (extremalNumber n H : ℝ)*(N.choose 2 : ℝ) := hprod
    _ ≤ (extremalNumber n H : ℝ)*(2*(C:ℝ)^2*(n.choose 2 : ℝ)) := by gcongr
    _ = _ := by ring

theorem isBigO_of_geometric_lower {W : Type*} (H : SimpleGraph W) {p b e : ℕ}
    (hp : 1 < p) (hb : b ≠ 0)
    (hlower : ∀ᶠ k : ℕ in atTop, (p^k)^e ≤ extremalNumber (2*(p^k)^b) H) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ)^((e:ℝ)/b))
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hlower
  let B := p^b
  have hB : 1 < B := Nat.one_lt_pow hb hp
  refine Asymptotics.IsBigO.of_bound (2*(((2*B:ℕ):ℝ))^2) ?_
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (B^k₀)] with n hn₀ hn₁
  let k := Nat.log B n + 1
  have hkk : k₀ ≤ k := (Nat.le_log_of_pow_le hB hn₁).trans (Nat.le_succ _)
  have hn : n ≤ B^k := (Nat.lt_pow_succ_log_self hB n).le
  have hN : 2*B^k ≤ (2*B)*n := by
    dsimp [k]; rw [pow_succ, mul_comm (B^_), ← mul_assoc]
    gcongr; exact Nat.pow_log_le_self B (by omega)
  have hcmp := extremalNumber_compare H hn₀ (show n ≤ 2*B^k by omega) hN
  have hmesh : (p^k)^b = B^k := Nat.pow_right_comm ..
  have hpow : (n:ℝ)^((e:ℝ)/b) ≤ (p^k:ℝ)^e := by
    have hnr : (n:ℝ) ≤ (p^k:ℝ)^b := by exact_mod_cast (hmesh ▸ hn : n ≤ (p^k)^b)
    calc
      _ ≤ ((p^k:ℝ)^b)^((e:ℝ)/b) := Real.rpow_le_rpow (by positivity) hnr (by positivity)
      _ = (p^k:ℝ)^((b:ℝ)*((e:ℝ)/b)) := (Real.rpow_natCast_mul (by positivity) ..).symm
      _ = _ := by rw [show (b:ℝ) * ((e:ℝ) / b) = (e:ℝ) by field_simp [show (b:ℝ) ≠ 0 by exact_mod_cast hb],Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^((e:ℝ)/b)), Real.norm_of_nonneg (by positivity : 0 ≤ (extremalNumber n H : ℝ))]
  calc
    _ ≤ (p^k:ℝ)^e := hpow
    _ ≤ (extremalNumber (2*(p^k)^b) H : ℝ) := by exact_mod_cast hk₀ k hkk
    _ ≤ _ := by simpa [hmesh] using hcmp

theorem isBigO_of_generic_free {W I : Type*} [Fintype I] (H : SimpleGraph W)
    {a b p : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hab : a ≤ b)
    {P : MvPolynomial I (ZMod p)} (hP : P ≠ 0)
    (f : ∀ k : ℕ, (I → GaloisField p k) → (Fin b → GaloisField p k) →
      (Fin (b-a) → GaloisField p k) → (Fin a → GaloisField p k))
    (hfree : ∀ (k : ℕ) (c : I → GaloisField p k), k ≠ 0 → aeval c P ≠ 0 →
      H.Free (incidenceHost (f k c))) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a:ℝ)/b))
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hbb : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have heq : 2 - (a:ℝ)/b = ((b + (b-a) : ℕ) : ℝ) / b := by
    rw [Nat.cast_add, Nat.cast_sub hab]; field_simp; ring
  simp_rw [heq]
  apply isBigO_of_geometric_lower H hp hb
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop 1] with k hk hk₁
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = p^k := (Nat.card_eq_fintype_card ..).symm.trans
    (GaloisField.card p k (by omega))
  have hd : P.totalDegree < Fintype.card K := by
    rw [hq]; exact hk.trans_lt (Nat.lt_pow_self hp)
  obtain ⟨c,hc⟩ := exists_aeval_ne_zero_large_field hP hd
  have hg := hfree k c (by omega) hc
  have h := card_edgeFinset_le_extremalNumber hg
  have hv : Fintype.card ((Fin b → K) ⊕ ((Fin (b-a) → K) × (Fin a → K))) = 2*(p^k)^b := by
    simp [Fintype.card_sum, Fintype.card_prod, hq, ← pow_add, Nat.sub_add_cancel hab, two_mul]
  rw [hv, incidenceHost_edge_count] at h
  simp only [Fintype.card_fun,Fintype.card_fin] at h
  rw [← Nat.card_eq_fintype_card (α := GaloisField p k),GaloisField.card p k (by omega)] at h
  simpa only [pow_add] using h

end Erdos571
