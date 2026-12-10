import Submission.StarBound

/-! Single-graph witnesses at exponents `1` and `3/2` using matchings and point-line incidence. -/
open Filter SimpleGraph Finset Asymptotics
namespace Erdos571

/-- Padding by isolated vertices is safe when the forbidden graph has no isolated vertices. -/
theorem free_pad {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hU : ∀ u, ∃ u', H.Adj u u') (hfree : H.Free G) (f : V ↪ W) : H.Free (G.map f) := by
  classical
  rintro ⟨g⟩
  have ex (u : U) : ∃ v, f v = g u := by
    obtain ⟨u', hu'⟩ := hU u
    obtain ⟨v, _, _, he, _⟩ := (map_adj f G _ _).mp (g.toHom.map_adj hu')
    exact ⟨v, he⟩
  choose h hh using ex
  apply hfree
  exact ⟨⟨⟨h, fun {a b} hab ↦ (map_adj_apply (f := f)).mp (by simpa only [hh, Copy.coe_toHom] using g.toHom.map_adj hab)⟩,
    fun a b hab ↦ g.injective ((hh a).symm.trans ((congrArg f hab).trans (hh b)))⟩⟩

theorem lower_bound_padded {U V : Type*} [Fintype V] {H : SimpleGraph U} (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : Fintype.card V ≤ n) (hU : ∀ u, ∃ u', H.Adj u u')
    (h : H.Free G) : #G.edgeFinset ≤ extremalNumber n H := by
  classical
  obtain ⟨f : V ↪ Fin n⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin n) (by simpa using hn)
  rw [← card_edgeFinset_map f]
  simpa using card_edgeFinset_le_extremalNumber (free_pad hU h f)

private theorem cbt_noIsolates (s t : ℕ) [NeZero s] [NeZero t] :
    ∀ u, ∃ v, (completeBipartiteGraph (Fin s) (Fin t)).Adj u v
  | .inl _ => ⟨.inr 0, by simp⟩
  | .inr _ => ⟨.inl 0, by simp⟩

private def polarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj x y := x ≠ y ∧ x.2 + y.2 = x.1 * y.1
  symm.symm x y h := ⟨h.1.symm, by simpa only [add_comm, mul_comm] using h.2⟩
  loopless.irrefl x h := h.1 rfl

private theorem polarity_free (F : Type*) [Field F] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (polarity F) := by
  classical
  intro h
  obtain ⟨L, R, hL, hR, h⟩ := completeBipartiteGraph_isContained_iff.mp h
  obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.mp (by simp [hL] : 1 < #L)
  obtain ⟨y, hy, y', hy', hyy'⟩ := one_lt_card.mp (by simp [hR] : 1 < #R)
  have h1 := (h hx hy).2
  have h2 := (h hx' hy).2
  have h3 := (h hx hy').2
  have h4 := (h hx' hy').2
  have hprod : (x.1-x'.1)*(y.1-y'.1)=0 := by linear_combination -h1 + h2 + h3 - h4
  rcases mul_eq_zero.mp hprod with h | h
  · apply hxx'
    have he := sub_eq_zero.mp h
    exact Prod.ext he (by rw [he] at h1; exact add_right_cancel (h1.trans h2.symm))
  · apply hyy'
    have he := sub_eq_zero.mp h
    exact Prod.ext he (by rw [he] at h1; exact add_left_cancel (h1.trans h3.symm))

open scoped Classical in
private theorem polarity_deg (F : Type*) [Field F] [Fintype F] (x : F × F) :
    Fintype.card F - 1 ≤ (polarity F).degree x := by
  let f (v : F) : F × F := (v, x.1 * v - x.2)
  have hf : Set.MapsTo f (↑(univ.erase x.1) : Set F) ((polarity F).neighborSet x) := by
    intro v hv
    have hne := ne_of_mem_erase hv
    exact ⟨fun h ↦ hne (congrArg Prod.fst h).symm, by dsimp [f]; ring⟩
  have hh := Finset.card_le_card_of_injOn (s := univ.erase x.1)
    (t := (polarity F).neighborFinset x) f (by simpa using hf) (fun a _ b _ he ↦ congrArg Prod.fst he)
  simpa using hh

open scoped Classical in
private theorem polarity_edges (p : ℕ) [Fact p.Prime] :
    p*p*(p-1) ≤ 2 * #(polarity (ZMod p)).edgeFinset := by
  rw [← sum_degrees_eq_twice_card_edges]
  simpa [ZMod.card, Nat.mul_assoc] using
    (sum_le_sum (s := (univ : Finset (ZMod p × ZMod p)))
      fun v _ ↦ polarity_deg (ZMod p) v)

/-- Polarity graphs from primes within a factor of two of `√n/2` give the lower bound. -/
theorem threeHalves_isBigO : (fun n : ℕ ↦ (n:ℝ)^(3/2:ℝ)) =O[atTop]
    (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)) := by
  classical
  apply Asymptotics.IsBigO.of_bound 32
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hroot : 2 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.bertrand (n.sqrt / 2) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hll : p*p ≤ n := (Nat.mul_self_le_mul_self (by omega : p ≤ n.sqrt)).trans (Nat.sqrt_le n)
  have huu : n ≤ (2*p)^2 := (Nat.lt_succ_sqrt n).le.trans (by rw [pow_two]; exact Nat.mul_self_le_mul_self (by omega))
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hsq : (n:ℝ) ^ (3/2:ℝ) ≤ ((2*p : ℝ)^2) ^ (3/2:ℝ) :=
    Real.rpow_le_rpow hn' (by exact_mod_cast huu) (by norm_num)
  have hcube : ((2*p:ℝ)^2) ^ (3/2:ℝ) = (2*p:ℝ)^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have he := lower_bound_padded (polarity (ZMod p)) (by simpa [ZMod.card] using hll)
    (cbt_noIsolates 2 2) (polarity_free (ZMod p))
  have hb := (polarity_edges p).trans (Nat.mul_le_mul_left 2 he)
  have hp₁ := hp.two_le
  have hb' : (p:ℝ)*p*(p-1) ≤ 2 * (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (m:=1) (by omega : 1 ≤ p)]
    exact_mod_cast hb
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg hn' _)]
  refine (hsq.trans_eq hcube).trans ?_
  have hmul : (2:ℝ)*p^2 ≤ (p:ℝ)^3 := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ p by exact_mod_cast hp₁) (sq_nonneg (p:ℝ))
  nlinarith

theorem cbt_finWitness (s t : ℕ) (α : ℚ)
    (hh : (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ))
      =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^(α:ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^(α:ℝ)) := by
  let H := completeBipartiteGraph (Fin s) (Fin t)
  let g := H.map finSumFinEquiv.toEmbedding
  let e : H ≃g g := Iso.map finSumFinEquiv H
  exact ⟨s+t, g, Colorable.of_hom e.symm.toHom (by simpa using
    (CompleteBipartiteGraph.bicoloring (Fin s) (Fin t)).colorable), by
    simpa only [← extremalNumber_congr_right e] using hh⟩

theorem witness_three_halves :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ) ^ (((3/2:ℚ):ℝ))) := by
  apply cbt_finWitness 2 2
  constructor
  · convert starBound_isBigO (s := 2) (by omega) 2 using 1
    norm_num
  · convert threeHalves_isBigO using 1
    norm_num

private def pairs (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

private theorem pairs_adj {m : ℕ} (x y : Fin m × Bool) :
    (pairs m).Adj x y ↔ y = (x.1, !x.2) := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  cases x <;> cases y <;> simp [pairs, eq_comm]

private theorem pairs_free (m : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin 2)).Free (pairs m) := by
  classical
  rintro ⟨e⟩
  have h (j : Fin 2) : (pairs m).Adj (e (.inl 0)) (e (.inr j)) := e.toHom.map_adj (by simp)
  have he := ((pairs_adj _ _).mp (h 0)).trans ((pairs_adj _ _).mp (h 1)).symm
  exact (by decide : (Sum.inr (0:Fin 2) : Fin 1 ⊕ Fin 2) ≠ .inr 1) (e.injective he)

open scoped Classical in
private theorem pairs_edges (m : ℕ) : #(pairs m).edgeFinset = m := by
  have hd (v : Fin m × Bool) : (pairs m).degree v = 1 := by
    rw [← card_neighborFinset_eq_degree]
    have : (pairs m).neighborFinset v = {(v.1, !v.2)} := by
      ext w
      simp [mem_neighborFinset, pairs_adj]
    simp [this]
  have hs := (pairs m).sum_degrees_eq_twice_card_edges
  simp only [hd, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul, mul_one] at hs
  omega

theorem witness_one : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^((1:ℚ):ℝ)) := by
  classical
  apply cbt_finWitness 1 2
  constructor
  · convert starBound_isBigO (s := 1) (by omega) 2 using 1
    norm_num
  · apply IsBigO.of_bound 3
    filter_upwards [eventually_ge_atTop 2] with n hn
    have he := lower_bound_padded (pairs (n/2)) (by simp; omega : Fintype.card _ ≤ n)
        (cbt_noIsolates 1 2) (pairs_free (n/2))
    have hh : n ≤ 3 * extremalNumber n (completeBipartiteGraph (Fin 1) (Fin 2)) := by
      rw [pairs_edges] at he
      omega
    simpa using (show (n:ℝ) ≤ 3 * (extremalNumber n (completeBipartiteGraph (Fin 1) (Fin 2)) : ℝ) by exact_mod_cast hh)

end Erdos571
