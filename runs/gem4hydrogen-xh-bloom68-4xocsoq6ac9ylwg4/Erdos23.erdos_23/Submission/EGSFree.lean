import Submission.MaxCutElem

/-!
# EGS-Free High-Density `C₅`-Homomorphism and AM-GM Cut Bound

This file proves Häggkvist's theorem (`haggkvist_c5_hom`): every finite triangle-free graph `G`
with minimum degree strictly greater than `3 / 8 * |V|` admits a graph homomorphism to `C₅`,
i.e., `∃ f : V → ZMod 5, ∀ u v, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u`.

It also proves the elementary AM-GM bound on 5-cycle homomorphic graphs (`exists_bipartite_del_c5_bound`)
needed for the high-density `[0.39998, 0.50]` branch without Erdős–Győri–Simonovits.
-/

namespace Erdos23

open SimpleGraph Finset Fintype

section EGSFree

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma not_adj_both_of_adj {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    {u v x : V} (huv : G.Adj u v) : ¬ (G.Adj x u ∧ G.Adj x v) := by
  rintro ⟨hxu, hxv⟩
  exact hcf {u, v, x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hxu.symm, hxv.symm⟩)

private lemma card_filter_c5_le_two {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (c : ZMod 5 → V) (hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1))) (x : V) :
    (∑ i : ZMod 5, if G.Adj x (c i) then (1 : ℕ) else 0) ≤ 2 := by
  let b : ZMod 5 → ℕ := fun i => if G.Adj x (c i) then 1 else 0
  have hpair : ∀ i : ZMod 5, b i + b (i + 1) ≤ 1 := by
    intro i
    by_cases h1 : G.Adj x (c i) <;> by_cases h2 : G.Adj x (c (i + 1))
    · exfalso
      exact not_adj_both_of_adj hcf (hc i) ⟨h1, h2⟩
    · simp [b, h1, h2]
    · simp [b, h1, h2]
    · simp [b, h1, h2]
  have hsum2 : 2 * (∑ i : ZMod 5, b i) = ∑ i : ZMod 5, (b i + b (i + 1)) := by
    have hshift : (∑ i : ZMod 5, b (i + 1)) = ∑ i : ZMod 5, b i := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod 5)) _ _ (fun i => rfl)
    rw [Finset.sum_add_distrib, hshift, two_mul]
  have hle5 : ∑ i : ZMod 5, (b i + b (i + 1)) ≤ 5 := by
    calc
      ∑ i : ZMod 5, (b i + b (i + 1)) ≤ ∑ _i : ZMod 5, (1 : ℕ) :=
        Finset.sum_le_sum fun i _ => hpair i
      _ = 5 := by simp
  change (∑ i : ZMod 5, b i) ≤ 2
  omega

private lemma c5_inj {G : SimpleGraph V} (hcf : G.CliqueFree 3)
    (c : ZMod 5 → V) (hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1))) :
    Function.Injective c := by
  intro i j hij
  have hc_step : ∀ k : ZMod 5, c k ≠ c (k + 1) :=
    fun k h => G.ne_of_adj (hc k) h
  have hc_step2 : ∀ k : ZMod 5, c k ≠ c (k + 2) := by
    intro k h
    have h23 : k + 2 + 1 = k + 3 := by ring
    have h34 : k + 3 + 1 = k + 4 := by ring
    have h41 : (4 : ZMod 5) + 1 = 0 := by decide
    have h5 : k + 4 + 1 = k := by rw [add_assoc, h41, add_zero]
    have ha : G.Adj (c (k + 2)) (c (k + 3)) := by simpa [h23] using hc (k + 2)
    have hb : G.Adj (c (k + 3)) (c (k + 4)) := by simpa [h34] using hc (k + 3)
    have hc4 : G.Adj (c (k + 4)) (c (k + 2)) := by
      simpa [h5, h] using hc (k + 4)
    exact hcf {c (k + 2), c (k + 3), c (k + 4)}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨ha, hc4.symm, hb⟩)
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd hij (hc_step _)
    | exact absurd hij.symm (hc_step _)
    | exact absurd hij (hc_step2 _)
    | exact absurd hij.symm (hc_step2 _)

private lemma card_finset_c5_le_two {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (c : ZMod 5 → V) (hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1))) (x : V) :
    ((Finset.univ.image c).filter (G.Adj x)).card ≤ 2 := by
  have hinj : Function.Injective c := c5_inj hcf c hc
  have himg : (Finset.univ.filter (fun i : ZMod 5 => G.Adj x (c i))).card =
      ((Finset.univ.image c).filter (G.Adj x)).card := by
    refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
      exact ⟨⟨i, rfl⟩, hi⟩
    · intro i _ j _ h; exact hinj h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨⟨i, rfl⟩, hadj⟩ := hv
      exact ⟨i, by simp [hadj], rfl⟩
  rw [← himg, Finset.card_filter]
  exact card_filter_c5_le_two hcf c hc x

private def MaxTriangleFree (G : SimpleGraph V) : Prop :=
  G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v

private lemma exists_maxTriangleFree_supergraph (G : SimpleGraph V) (hcf : G.CliqueFree 3) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ MaxTriangleFree G' := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧ H.edgeFinset.card + k = (Fintype.card V) ^ 2
  have hex : ∃ k, P k := by
    have hle : 4 * G.edgeFinset.card ≤ (Fintype.card V) ^ 2 := mantel_edgeFinset_le G hcf
    refine ⟨(Fintype.card V) ^ 2 - G.edgeFinset.card, G, le_rfl, hcf, ?_⟩
    omega
  obtain ⟨kmin, hkmin_def, H, hGH, hHcf, hHcard⟩ :
      ∃ kmin, kmin = Nat.find hex ∧ ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
        H.edgeFinset.card + kmin = (Fintype.card V) ^ 2 := by
    obtain ⟨H, hGH, hHcf, hHcard⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, rfl, H, hGH, hHcf, hHcard⟩
  refine ⟨H, hGH, hHcf, ?_⟩
  intro u v huv hnadj
  by_contra hnone
  push Not at hnone
  let H' : SimpleGraph V :=
    { Adj := fun a b => H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      symm := ⟨fun {a b} hab => by
        rcases hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a ha => by
        rcases ha with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact H.ne_of_adj h rfl
        · exact huv rfl
        · exact huv rfl⟩ }
  have hH_le_H' : H ≤ H' := fun a b hab => Or.inl hab
  have hH'cf : H'.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
    have hne_ab : a ≠ b := H'.ne_of_adj hab
    have hne_ac : a ≠ c := H'.ne_of_adj hac
    have hne_bc : b ≠ c := H'.ne_of_adj hbc
    have hH_or : ∀ {x y : V}, H'.Adj x y → H.Adj x y ∨ s(x, y) = s(u, v) := by
      intro x y h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
    have hnot_pair : ∀ {x y z : V}, s(x, y) = s(u, v) → H.Adj x z → H.Adj y z → False := by
      intro x y z hxy hxz hyz
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnone z hxz hyz.symm
      · exact hnone z hyz hxz.symm
    rcases hH_or hab with habH | habUV
    · rcases hH_or hac with hacH | hacUV
      · rcases hH_or hbc with hbcH | hbcUV
        · exact hHcf {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨habH, hacH, hbcH⟩)
        · exact hnot_pair hbcUV habH.symm hacH.symm
      · rcases hH_or hbc with hbcH | hbcUV
        · exact hnot_pair hacUV habH hbcH.symm
        · have heq : a = b := by
            have := hacUV.trans hbcUV.symm
            rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact h1
            · exfalso; exact hne_ac h1
          exact hne_ab heq
    · rcases hH_or hac with hacH | hacUV
      · rcases hH_or hbc with hbcH | hbcUV
        · exact hnot_pair habUV hacH hbcH
        · have heq : a = b := by
            have := habUV.trans hbcUV.symm
            rw [Sym2.eq_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exfalso; exact hne_ac h1
          exact hne_ab heq
      · have heq : b = c := by
          have := habUV.trans hacUV.symm
          rw [Sym2.eq_iff] at this
          rcases this with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exfalso; exact hne_ab h2.symm
        exact hne_bc heq
  have hmem : s(u, v) ∉ H.edgeFinset := by
    rw [H.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hnadj
  have hedge : H'.edgeFinset = insert s(u, v) H.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_insert, Sym2.eq_iff, H'.mem_edgeFinset, H.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, H']
      tauto
  have hcard' : H'.edgeFinset.card = H.edgeFinset.card + 1 := by
    rw [hedge, Finset.card_insert_of_notMem hmem]
  have hle' : 4 * H'.edgeFinset.card ≤ (Fintype.card V) ^ 2 := by
    convert mantel_edgeFinset_le H' hH'cf
  have hkpos : 0 < kmin := by omega
  have hP : P (kmin - 1) := by
    refine ⟨H', hGH.trans hH_le_H', hH'cf, ?_⟩
    have hHcard' : H.edgeFinset.card + kmin = Fintype.card V ^ 2 := by convert hHcard
    have h1 : H'.edgeFinset.card + (kmin - 1) = Fintype.card V ^ 2 := by omega
    convert h1
  exact Nat.find_min hex (hkmin_def ▸ Nat.sub_lt hkpos Nat.one_pos) hP

private lemma degree_sum_le_card_mul_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset V) (K : ℕ) (hbound : ∀ x : V, (S.filter (G.Adj x)).card ≤ K) :
    ∑ u ∈ S, G.degree u ≤ K * Fintype.card V := by
  classical
  have h1 : ∑ u ∈ S, G.degree u = ∑ u ∈ S, ∑ x : V, if G.Adj u x then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hnf : G.neighborFinset u = Finset.univ.filter (fun x => G.Adj u x) := by
      ext x; simp [mem_neighborFinset]
    rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_filter]
  rw [h1, Finset.sum_comm]
  calc
    ∑ x : V, ∑ u ∈ S, (if G.Adj u x then (1 : ℕ) else 0)
        = ∑ x : V, (S.filter (G.Adj x)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [G.adj_comm]
    _ ≤ ∑ _x : V, K := Finset.sum_le_sum fun x _ => hbound x
    _ = K * Fintype.card V := by simp [mul_comm]

private lemma degree_sum_contradiction {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * G.degree v)
    (S : Finset V) (hScard : S.card = 8)
    (hbound : ∀ x : V, (S.filter (G.Adj x)).card ≤ 3) : False := by
  have hsum_le : ∑ u ∈ S, G.degree u ≤ 3 * Fintype.card V :=
    degree_sum_le_card_mul_bound S 3 hbound
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hne
  have hsum_lt : 8 * (3 * Fintype.card V) < 8 * ∑ u ∈ S, G.degree u := by
    calc
      8 * (3 * Fintype.card V) = ∑ _u ∈ S, (3 * Fintype.card V) := by
        simp [Finset.sum_const, hScard]
      _ < ∑ u ∈ S, 8 * G.degree u :=
        Finset.sum_lt_sum (fun u _ => (hdeg u).le) ⟨u₀, hu₀, hdeg u₀⟩
      _ = 8 * ∑ u ∈ S, G.degree u := by rw [← Finset.mul_sum]
  omega

private lemma no_C6_one_diag {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : MaxTriangleFree G) (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * G.degree v)
    (a : ZMod 6 → V)
    (hcycle : ∀ i : ZMod 6, G.Adj (a i) (a (i + 1)))
    (hdiag : G.Adj (a 1) (a 4))
    (hmiss03 : ¬ G.Adj (a 0) (a 3))
    (hmiss25 : ¬ G.Adj (a 2) (a 5)) : False := by
  classical
  have hcf := hmax.1
  have h03 : a 0 ≠ a 3 := by
    intro heq
    have h1 : G.Adj (a 1) (a 2) := hcycle 1
    have h2 : G.Adj (a 2) (a 0) := by
      have h23 : (2 : ZMod 6) + 1 = 3 := by decide
      have hc2 := hcycle 2
      rw [h23, ← heq] at hc2
      exact hc2
    have h3 : G.Adj (a 0) (a 1) := hcycle 0
    exact hcf {a 0, a 1, a 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h3, h2.symm, h1⟩)
  have h25 : a 2 ≠ a 5 := by
    intro heq
    have h1 : G.Adj (a 2) (a 3) := hcycle 2
    have h2 : G.Adj (a 3) (a 4) := hcycle 3
    have h3 : G.Adj (a 4) (a 2) := by
      have h45 : (4 : ZMod 6) + 1 = 5 := by decide
      have hc4 := hcycle 4
      rw [h45, ← heq] at hc4
      exact hc4
    exact hcf {a 2, a 3, a 4} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h3.symm, h2⟩)
  obtain ⟨p, hp0, hp3⟩ := hmax.2 (a 0) (a 3) h03 hmiss03
  obtain ⟨q, hq2, hq5⟩ := hmax.2 (a 2) (a 5) h25 hmiss25
  have hpq : p ≠ q := by
    intro heq
    have h50 : G.Adj (a 5) (a 0) := hcycle 5
    exact hcf {p, a 0, a 5} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hp0.symm, heq ▸ hq5, h50.symm⟩)
  have hp_ne : ∀ i : ZMod 6, p ≠ a i := by
    intro i heq
    fin_cases i
    · exact G.ne_of_adj hp0 heq.symm
    · exact hcf {a 1, a 2, a 3} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 1, heq ▸ hp3, hcycle 2⟩)
    · exact hcf {a 0, a 1, a 2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 0, heq ▸ hp0, hcycle 1⟩)
    · exact G.ne_of_adj hp3 heq
    · exact hcf {a 0, a 4, a 5} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨heq ▸ hp0, (hcycle 5).symm, hcycle 4⟩)
    · exact hcf {a 3, a 4, a 5} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 3, heq ▸ hp3.symm, hcycle 4⟩)
  have hq_ne : ∀ i : ZMod 6, q ≠ a i := by
    intro i heq
    fin_cases i
    · exact hcf {a 0, a 1, a 2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 0, (heq ▸ hq2).symm, hcycle 1⟩)
    · exact hcf {a 5, a 0, a 1} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 5, (heq ▸ hq5).symm, hcycle 0⟩)
    · exact G.ne_of_adj hq2 heq.symm
    · exact hcf {a 3, a 4, a 5} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 3, heq ▸ hq5, hcycle 4⟩)
    · exact hcf {a 2, a 3, a 4} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hcycle 2, heq ▸ hq2, hcycle 3⟩)
    · exact G.ne_of_adj hq5 heq
  have h01 : a 0 ≠ a 1 := G.ne_of_adj (hcycle 0)
  have h12 : a 1 ≠ a 2 := G.ne_of_adj (hcycle 1)
  have h23 : a 2 ≠ a 3 := G.ne_of_adj (hcycle 2)
  have h34 : a 3 ≠ a 4 := G.ne_of_adj (hcycle 3)
  have h45 : a 4 ≠ a 5 := G.ne_of_adj (hcycle 4)
  have h50 : a 5 ≠ a 0 := G.ne_of_adj (hcycle 5)
  have h14 : a 1 ≠ a 4 := G.ne_of_adj hdiag
  have h02 : a 0 ≠ a 2 := fun h => hmiss03 (by
    have h23' : (2 : ZMod 6) + 1 = 3 := by decide
    have hc2 := hcycle 2; rw [h23'] at hc2; exact h ▸ hc2)
  have h13 : a 1 ≠ a 3 := fun h => hmiss03 (by
    have h01' : (0 : ZMod 6) + 1 = 1 := by decide
    have hc0 := hcycle 0; rw [h01'] at hc0; exact h ▸ hc0)
  have h24 : a 2 ≠ a 4 := fun h => hmiss25 (by
    have h45' : (4 : ZMod 6) + 1 = 5 := by decide
    have hc4 := hcycle 4; rw [h45'] at hc4; exact h.symm ▸ hc4)
  have h35 : a 3 ≠ a 5 := fun h => hmiss25 (by
    have h23' : (2 : ZMod 6) + 1 = 3 := by decide
    have hc2 := hcycle 2; rw [h23'] at hc2; exact h ▸ hc2)
  have h40 : a 4 ≠ a 0 := fun h => hmiss03 (by
    have h34' : (3 : ZMod 6) + 1 = 4 := by decide
    have hc3 := hcycle 3; rw [h34'] at hc3; exact (h ▸ hc3).symm)
  have h51 : a 5 ≠ a 1 := fun h => hmiss25 (by
    have h12' : (1 : ZMod 6) + 1 = 2 := by decide
    have hc1 := hcycle 1; rw [h12'] at hc1; exact (h.symm ▸ hc1).symm)
  let pts : Fin 8 → V := ![a 0, a 1, a 2, a 3, a 4, a 5, p, q]
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [pts] at hij
    all_goals first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h40.symm | exact absurd hij.symm h40.symm
      | exact absurd hij h50.symm | exact absurd hij.symm h50.symm
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h14 | exact absurd hij.symm h14
      | exact absurd hij h51.symm | exact absurd hij.symm h51.symm
      | exact absurd hij h23 | exact absurd hij.symm h23
      | exact absurd hij h24 | exact absurd hij.symm h24
      | exact absurd hij h25 | exact absurd hij.symm h25
      | exact absurd hij h34 | exact absurd hij.symm h34
      | exact absurd hij h35 | exact absurd hij.symm h35
      | exact absurd hij h45 | exact absurd hij.symm h45
      | exact absurd hij (hp_ne _)
      | exact absurd hij.symm (hp_ne _)
      | exact absurd hij (hq_ne _)
      | exact absurd hij.symm (hq_ne _)
      | exact absurd hij hpq
      | exact absurd hij.symm hpq
  let S : Finset V := Finset.univ.image pts
  have hScard : S.card = 8 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  refine degree_sum_contradiction hdeg S hScard ?_
  intro x
  let f : V → ℕ := fun v => if G.Adj x v then 1 else 0
  have hcard_eq : (S.filter (G.Adj x)).card =
      f (a 0) + f (a 1) + f (a 2) + f (a 3) + f (a 4) + f (a 5) + f p + f q := by
    rw [Finset.card_filter, Finset.sum_image (fun i _ j _ h => hpts_inj h)]
    change (∑ i : Fin 8, f (pts i)) = _
    rw [Fin.sum_univ_eight]
    simp [pts, f, add_assoc]
  have hC1 : f (a 0) + f (a 1) + f (a 2) + f q + f (a 5) ≤ 2 := by
    let c : ZMod 5 → V := ![a 0, a 1, a 2, q, a 5]
    have hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
      intro i; fin_cases i
      · exact hcycle 0
      · exact hcycle 1
      · exact hq2
      · exact hq5
      · exact hcycle 5
    have hsum := card_filter_c5_le_two hcf c hc x
    change (∑ i : Fin 5, f (c i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simpa [c, f, add_assoc] using hsum
  have hC2 : f (a 0) + f p + f (a 3) + f (a 4) + f (a 5) ≤ 2 := by
    let c : ZMod 5 → V := ![a 0, p, a 3, a 4, a 5]
    have hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
      intro i; fin_cases i
      · exact hp0
      · exact hp3
      · exact hcycle 3
      · exact hcycle 4
      · exact hcycle 5
    have hsum := card_filter_c5_le_two hcf c hc x
    change (∑ i : Fin 5, f (c i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simpa [c, f, add_assoc] using hsum
  have hC3 : f (a 1) + f (a 2) + f q + f (a 5) + f (a 4) ≤ 2 := by
    let c : ZMod 5 → V := ![a 1, a 2, q, a 5, a 4]
    have hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
      intro i; fin_cases i
      · exact hcycle 1
      · exact hq2
      · exact hq5
      · exact (hcycle 4).symm
      · exact hdiag.symm
    have hsum := card_filter_c5_le_two hcf c hc x
    change (∑ i : Fin 5, f (c i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simpa [c, f, add_assoc] using hsum
  have hC4 : f (a 1) + f (a 0) + f p + f (a 3) + f (a 4) ≤ 2 := by
    let c : ZMod 5 → V := ![a 1, a 0, p, a 3, a 4]
    have hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
      intro i; fin_cases i
      · exact (hcycle 0).symm
      · exact hp0
      · exact hp3
      · exact hcycle 3
      · exact hdiag.symm
    have hsum := card_filter_c5_le_two hcf c hc x
    change (∑ i : Fin 5, f (c i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simpa [c, f, add_assoc] using hsum
  have hC5 : f (a 2) + f (a 3) + f (a 4) + f (a 5) + f q ≤ 2 := by
    let c : ZMod 5 → V := ![a 2, a 3, a 4, a 5, q]
    have hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
      intro i; fin_cases i
      · exact hcycle 2
      · exact hcycle 3
      · exact hcycle 4
      · exact hq5.symm
      · exact hq2.symm
    have hsum := card_filter_c5_le_two hcf c hc x
    change (∑ i : Fin 5, f (c i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simpa [c, f, add_assoc] using hsum
  have hC6 : f (a 2) + f (a 1) + f (a 0) + f p + f (a 3) ≤ 2 := by
    let c : ZMod 5 → V := ![a 2, a 1, a 0, p, a 3]
    have hc : ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
      intro i; fin_cases i
      · exact (hcycle 1).symm
      · exact (hcycle 0).symm
      · exact hp0
      · exact hp3
      · exact (hcycle 2).symm
    have hsum := card_filter_c5_le_two hcf c hc x
    change (∑ i : Fin 5, f (c i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simpa [c, f, add_assoc] using hsum
  have hfp : f p ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hfq : f q ≤ 1 := by dsimp [f]; split_ifs <;> omega
  omega

private lemma c5_adj_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : MaxTriangleFree G) (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * G.degree v)
    (a : ZMod 5 → V) (hc : ∀ i : ZMod 5, G.Adj (a i) (a (i + 1)))
    {x : V} (hx0 : G.Adj x (a 0)) : G.Adj x (a 2) ∨ G.Adj x (a 3) := by
  by_contra hnone
  rw [not_or] at hnone
  obtain ⟨hx2, hx3⟩ := hnone
  have hcf := hmax.1
  have haij : ∀ i j : ZMod 5, i ≠ j → a i ≠ a j := fun i j hij h => hij (c5_inj hcf a hc h)
  have hx_ne : ∀ i : ZMod 5, x ≠ a i := by
    intro i heq
    fin_cases i
    · exact G.ne_of_adj hx0 heq
    · exact hx2 (heq ▸ hc 1)
    · exact hx3 (heq ▸ hc 2)
    · exact hx2 (heq ▸ (hc 2).symm)
    · exact hx3 (heq ▸ (hc 3).symm)
  obtain ⟨v, hvx, hv2⟩ := hmax.2 x (a 2) (hx_ne 2) hx2
  obtain ⟨u, hux, hu3⟩ := hmax.2 x (a 3) (hx_ne 3) hx3
  have huv : u ≠ v := by
    intro heq
    exact hcf {u, a 2, a 3} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨heq ▸ hv2, hu3, hc 2⟩)
  have hu_ne : ∀ i : ZMod 5, u ≠ a i := by
    intro i heq
    fin_cases i
    · exact hcf {a 0, a 3, a 4} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨heq ▸ hu3, (hc 4).symm, hc 3⟩)
    · exact hcf {a 0, a 1, x} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hc 0, hx0.symm, (heq ▸ hux).symm⟩)
    · exact hx2 (heq ▸ hux)
    · exact G.ne_of_adj hu3 heq
    · exact hcf {a 0, a 4, x} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(hc 4).symm, hx0.symm, (heq ▸ hux).symm⟩)
  have hv_ne : ∀ i : ZMod 5, v ≠ a i := by
    intro i heq
    fin_cases i
    · exact hcf {a 0, a 1, a 2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hc 0, heq ▸ hv2, hc 1⟩)
    · exact hcf {a 0, a 1, x} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hc 0, hx0.symm, (heq ▸ hvx).symm⟩)
    · exact G.ne_of_adj hv2 heq
    · exact hx3 (heq ▸ hvx)
    · exact hcf {a 0, a 4, x} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(hc 4).symm, hx0.symm, (heq ▸ hvx).symm⟩)
  let pts : Fin 8 → V := ![a 0, a 1, a 2, a 3, a 4, x, u, v]
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [pts] at hij
    all_goals first
      | rfl
      | exact absurd hij (haij _ _ (by decide))
      | exact absurd hij (hx_ne _)
      | exact absurd hij.symm (hx_ne _)
      | exact absurd hij (hu_ne _)
      | exact absurd hij.symm (hu_ne _)
      | exact absurd hij (hv_ne _)
      | exact absurd hij.symm (hv_ne _)
      | exact absurd hij huv
      | exact absurd hij.symm huv
      | exact absurd hij (G.ne_of_adj hux)
      | exact absurd hij.symm (G.ne_of_adj hux)
      | exact absurd hij (G.ne_of_adj hvx)
      | exact absurd hij.symm (G.ne_of_adj hvx)
  let S : Finset V := Finset.univ.image pts
  have hScard : S.card = 8 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  refine degree_sum_contradiction hdeg S hScard ?_
  intro y
  let f : V → ℕ := fun w => if G.Adj y w then 1 else 0
  have hcard_eq : (S.filter (G.Adj y)).card =
      f (a 0) + f (a 1) + f (a 2) + f (a 3) + f (a 4) + f x + f u + f v := by
    rw [Finset.card_filter, Finset.sum_image (fun i _ j _ h => hpts_inj h)]
    change (∑ i : Fin 8, f (pts i)) = _
    rw [Fin.sum_univ_eight]
    simp [pts, f, add_assoc]
  have hC5 : f (a 0) + f (a 1) + f (a 2) + f (a 3) + f (a 4) ≤ 2 := by
    have hsum := card_filter_c5_le_two hcf a hc y
    change (∑ i : Fin 5, f (a i)) ≤ 2 at hsum
    rw [Fin.sum_univ_five] at hsum
    simp only [f, add_assoc] at hsum ⊢
    convert hsum <;> rfl
  have hx_a0 : f x + f (a 0) ≤ 1 := by
    by_cases hyx : G.Adj y x <;> by_cases hya0 : G.Adj y (a 0)
    · exfalso; exact not_adj_both_of_adj hcf hx0 ⟨hyx, hya0⟩
    · simp [f, hyx, hya0]
    · simp [f, hyx, hya0]
    · simp [f, hyx, hya0]
  have hx_u : f x + f u ≤ 1 := by
    by_cases hyx : G.Adj y x <;> by_cases hyu : G.Adj y u
    · exfalso; exact not_adj_both_of_adj hcf hux ⟨hyx, hyu⟩
    · simp [f, hyx, hyu]
    · simp [f, hyx, hyu]
    · simp [f, hyx, hyu]
  have hx_v : f x + f v ≤ 1 := by
    by_cases hyx : G.Adj y x <;> by_cases hyv : G.Adj y v
    · exfalso; exact not_adj_both_of_adj hcf hvx ⟨hyx, hyv⟩
    · simp [f, hyx, hyv]
    · simp [f, hyx, hyv]
    · simp [f, hyx, hyv]
  have hu_a3 : f u + f (a 3) ≤ 1 := by
    by_cases hyu : G.Adj y u <;> by_cases hya3 : G.Adj y (a 3)
    · exfalso; exact not_adj_both_of_adj hcf hu3 ⟨hyu, hya3⟩
    · simp [f, hyu, hya3]
    · simp [f, hyu, hya3]
    · simp [f, hyu, hya3]
  have hv_a2 : f v + f (a 2) ≤ 1 := by
    by_cases hyv : G.Adj y v <;> by_cases hya2 : G.Adj y (a 2)
    · exfalso; exact not_adj_both_of_adj hcf hv2 ⟨hyv, hya2⟩
    · simp [f, hyv, hya2]
    · simp [f, hyv, hya2]
    · simp [f, hyv, hya2]
  have ha0_a1 : f (a 0) + f (a 1) ≤ 1 := by
    by_cases h0 : G.Adj y (a 0) <;> by_cases h1 : G.Adj y (a 1)
    · exfalso; exact not_adj_both_of_adj hcf (hc 0) ⟨h0, h1⟩
    · simp [f, h0, h1]
    · simp [f, h0, h1]
    · simp [f, h0, h1]
  have ha0_a4 : f (a 0) + f (a 4) ≤ 1 := by
    by_cases h0 : G.Adj y (a 0) <;> by_cases h4 : G.Adj y (a 4)
    · exfalso; exact not_adj_both_of_adj hcf (hc 4).symm ⟨h0, h4⟩
    · simp [f, h0, h4]
    · simp [f, h0, h4]
    · simp [f, h0, h4]
  have hfx : f x ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hfu : f u ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hfv : f v ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hf0 : f (a 0) ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hf1 : f (a 1) ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hf2 : f (a 2) ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hf3 : f (a 3) ≤ 1 := by dsimp [f]; split_ifs <;> omega
  have hf4 : f (a 4) ≤ 1 := by dsimp [f]; split_ifs <;> omega
  by_contra hgt
  have hge4 : (S.filter (G.Adj y)).card ≥ 4 := by omega
  have hfx0 : f x = 0 := by omega
  have hfu1 : f u = 1 := by omega
  have hfv1 : f v = 1 := by omega
  have hf1_1 : f (a 1) = 1 := by omega
  have hf4_1 : f (a 4) = 1 := by omega
  have hyv : G.Adj y v := by dsimp [f] at hfv1; split_ifs at hfv1 with h <;> simp_all
  have hy1 : G.Adj y (a 1) := by dsimp [f] at hf1_1; split_ifs at hf1_1 with h <;> simp_all
  have hy4 : G.Adj y (a 4) := by dsimp [f] at hf4_1; split_ifs at hf4_1 with h <;> simp_all
  have hva0 : ¬ G.Adj v (a 0) := fun h => hcf {x, v, a 0}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hvx, hx0, h⟩)
  have h24 : ¬ G.Adj (a 2) (a 4) := fun h => hcf {a 2, a 3, a 4}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hc 2, h, hc 3⟩)
  let c6 : ZMod 6 → V := ![a 4, y, v, a 2, a 1, a 0]
  refine no_C6_one_diag hmax hdeg c6 ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact hy4.symm
    · exact hyv
    · exact hv2
    · exact (hc 1).symm
    · exact (hc 0).symm
    · exact (hc 4).symm
  · exact hy1
  · exact fun h => h24 h.symm
  · exact hva0

private lemma exists_c5_of_not_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * G.degree v)
    (hnb : ¬ G.IsBipartite) :
    ∃ c : ZMod 5 → V, ∀ i : ZMod 5, G.Adj (c i) (c (i + 1)) := by
  classical
  let HasOddWalk : ℕ → Prop := fun L =>
    Odd L ∧ ∃ c : ZMod L → V, ∀ i : ZMod L, G.Adj (c i) (c (i + 1))
  have hex : ∃ L, HasOddWalk L := by
    have hnot : ¬ ∀ u : V, ∀ w : G.Walk u u, Even w.length := by
      rwa [← SimpleGraph.two_colorable_iff_forall_loop_even]
    push_neg at hnot
    obtain ⟨u, w, hne⟩ := hnot
    have hodd : Odd w.length := Nat.not_even_iff_odd.mp hne
    have hlen2 : 2 ≤ w.length := by
      rcases hodd with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · exfalso
        have hlen1 : w.length = 1 := by omega
        have h0 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
        rw [w.getVert_zero, ← hlen1, w.getVert_length] at h0
        exact G.loopless.irrefl u h0
      · omega
    refine ⟨w.length, hodd, fun i => w.getVert i.val, ?_⟩
    intro i
    haveI : NeZero w.length := ⟨by omega⟩
    have hlt : i.val < w.length := ZMod.val_lt i
    have hadj := w.adj_getVert_succ hlt
    have h1val : (1 : ZMod w.length).val = 1 := ZMod.val_one_eq_one_mod _ |>.trans (Nat.mod_eq_of_lt (by omega))
    have hnext : (i + 1).val = (i.val + 1) % w.length := by
      rw [ZMod.val_add, h1val]
    by_cases hwrap : i.val + 1 = w.length
    · have h0 : (i + 1).val = 0 := by rw [hnext, hwrap, Nat.mod_self]
      dsimp only
      rw [h0, w.getVert_zero]
      rw [hwrap, w.getVert_length] at hadj
      exact hadj
    · have hlt' : i.val + 1 < w.length := by omega
      have hkeep : (i + 1).val = i.val + 1 := by rw [hnext, Nat.mod_eq_of_lt hlt']
      dsimp only
      rwa [hkeep]
  obtain ⟨L, hL_def, hL_odd, c, hc⟩ :
      ∃ L, L = Nat.find hex ∧ Odd L ∧ ∃ c : ZMod L → V, ∀ i : ZMod L, G.Adj (c i) (c (i + 1)) := by
    obtain ⟨h1, c, hc⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, rfl, h1, c, hc⟩
  have hL_min : ∀ m < L, ¬ HasOddWalk m := fun m hm => Nat.find_min hex (hL_def ▸ hm)
  have hL_ge5 : L = 5 ∨ 7 ≤ L := by
    have hne1 : L ≠ 1 := by
      rintro rfl
      exact G.loopless.irrefl (c 0) (hc 0)
    have hne3 : L ≠ 3 := by
      rintro rfl
      exact hcf {c 0, c 1, c 2} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hc 0, (hc 2).symm, hc 1⟩)
    rcases hL_odd with ⟨k, hk⟩
    omega
  haveI : NeZero L := ⟨by rcases hL_ge5 with rfl | h <;> omega⟩
  have hL_ge5' : 5 ≤ L := by rcases hL_ge5 with rfl | h <;> omega
  have hcinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hval_ne : i.val ≠ j.val := fun h =>
      hne (by rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, h])
    have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp hval_ne
    suffices h : ∀ a b : ZMod L, a.val < b.val → c a = c b → False by
      rcases hlt_or with hlt | hlt
      · exact h i j hlt hij
      · exact h j i hlt hij.symm
    intro a b hab hcab
    let d := b.val - a.val
    have haL : a.val < L := ZMod.val_lt a
    have hbL : b.val < L := ZMod.val_lt b
    have hd_pos : 0 < d := by omega
    have hd_lt : d < L := by omega
    have hsub : d + (L - d) = L := by omega
    have hodd_or : Odd d ∨ Odd (L - d) := by
      by_contra hboth
      rw [not_or] at hboth
      have he1 : Even d := Nat.not_odd_iff_even.mp hboth.1
      have he2 : Even (L - d) := Nat.not_odd_iff_even.mp hboth.2
      exact Nat.not_odd_iff_even.mpr (hsub ▸ he1.add he2) hL_odd
    have hcast_eq : ∀ x y : ℕ, (x : ZMod L) = (y : ZMod L) → c (x : ZMod L) = c (y : ZMod L) :=
      fun _ _ h => congrArg c h
    have hc_nat : ∀ k : ℕ, c (k : ZMod L) = c ((k % L : ℕ) : ZMod L) := fun k => by
      congr 1; simp [ZMod.natCast_mod]
    have ha_cast : (a.val : ZMod L) = a := ZMod.natCast_zmod_val a
    have hb_cast : (b.val : ZMod L) = b := ZMod.natCast_zmod_val b
    rcases hodd_or with hd_odd | hLd_odd
    · haveI : NeZero d := ⟨by omega⟩
      have hwalk : HasOddWalk d := by
        refine ⟨hd_odd, fun k => c ((a.val + k.val : ℕ) : ZMod L), ?_⟩
        intro k
        have hk : k.val < d := ZMod.val_lt k
        by_cases h1 : d = 1
        · have hk0 : k.val = 0 := by have := ZMod.val_lt k; omega
          have hk1 : (k + 1).val = 0 := by have := ZMod.val_lt (k + 1); omega
          have hba : a.val + 1 = b.val := by omega
          dsimp only
          rw [hk0, hk1, add_zero, ha_cast]
          have hstep := hc a
          have hb' : a + 1 = b := by
            rw [← ha_cast, ← hb_cast, ← hba, Nat.cast_add, Nat.cast_one]
          rw [hb', ← hcab] at hstep
          exact hstep
        · have hd2 : 2 ≤ d := by omega
          have h1val : (1 : ZMod d).val = 1 :=
            (ZMod.val_one_eq_one_mod d).trans (Nat.mod_eq_of_lt hd2)
          have hnext : (k + 1).val = (k.val + 1) % d := by rw [ZMod.val_add, h1val]
          by_cases hwrap : k.val + 1 = d
          · have h0 : (k + 1).val = 0 := by rw [hnext, hwrap, Nat.mod_self]
            dsimp only
            rw [h0, add_zero, ha_cast, hcab]
            have hstep := hc ((a.val + k.val : ℕ) : ZMod L)
            have hlast : ((a.val + k.val : ℕ) : ZMod L) + 1 = b := by
              rw [← hb_cast]
              have hsum' : a.val + k.val + 1 = b.val := by omega
              have := congrArg (Nat.cast (R := ZMod L)) hsum'
              simpa [Nat.cast_add] using this
            rwa [hlast] at hstep
          · have hlt' : k.val + 1 < d := by omega
            have hkeep : (k + 1).val = k.val + 1 := by rw [hnext, Nat.mod_eq_of_lt hlt']
            dsimp only
            rw [hkeep]
            have hstep := hc ((a.val + k.val : ℕ) : ZMod L)
            have hsucc : ((a.val + k.val : ℕ) : ZMod L) + 1 = ((a.val + (k.val + 1) : ℕ) : ZMod L) := by
              push_cast; ring
            rwa [hsucc] at hstep
      exact hL_min d hd_lt hwalk
    · let d' := L - d
      have hd'_pos : 0 < d' := by omega
      have hd'_lt : d' < L := by omega
      haveI : NeZero d' := ⟨by omega⟩
      have hwalk : HasOddWalk d' := by
        refine ⟨hLd_odd, fun k => c ((b.val + k.val : ℕ) : ZMod L), ?_⟩
        intro k
        have hk : k.val < d' := ZMod.val_lt k
        by_cases h1 : d' = 1
        · have hk0 : k.val = 0 := by have := ZMod.val_lt k; omega
          have hk1 : (k + 1).val = 0 := by have := ZMod.val_lt (k + 1); omega
          have hba : b.val + 1 = a.val + L := by omega
          dsimp only
          rw [hk0, hk1, add_zero, hb_cast]
          have hstep := hc b
          have ha' : b + 1 = a := by
            rw [← ha_cast, ← hb_cast]
            have : (b.val + 1 : ZMod L) = (a.val + L : ZMod L) := by exact_mod_cast congrArg (Nat.cast (R := ZMod L)) hba
            simpa [ZMod.natCast_self] using this
          rw [ha', hcab] at hstep
          exact hstep
        · have hd2 : 2 ≤ d' := by omega
          have h1val : (1 : ZMod d').val = 1 :=
            (ZMod.val_one_eq_one_mod d').trans (Nat.mod_eq_of_lt hd2)
          have hnext : (k + 1).val = (k.val + 1) % d' := by rw [ZMod.val_add, h1val]
          by_cases hwrap : k.val + 1 = d'
          · have h0 : (k + 1).val = 0 := by rw [hnext, hwrap, Nat.mod_self]
            dsimp only
            rw [h0, add_zero, hb_cast, ← hcab]
            have hstep := hc ((b.val + k.val : ℕ) : ZMod L)
            have hlast : ((b.val + k.val : ℕ) : ZMod L) + 1 = a := by
              rw [← ha_cast]
              have hsum' : b.val + k.val + 1 = a.val + L := by omega
              have := congrArg (Nat.cast (R := ZMod L)) hsum'
              simpa [Nat.cast_add, ZMod.natCast_self] using this
            rwa [hlast] at hstep
          · have hlt' : k.val + 1 < d' := by omega
            have hkeep : (k + 1).val = k.val + 1 := by rw [hnext, Nat.mod_eq_of_lt hlt']
            dsimp only
            rw [hkeep]
            have hstep := hc ((b.val + k.val : ℕ) : ZMod L)
            have hsucc : ((b.val + k.val : ℕ) : ZMod L) + 1 = ((b.val + (k.val + 1) : ℕ) : ZMod L) := by
              push_cast; ring
            rwa [hsucc] at hstep
      exact hL_min d' hd'_lt hwalk
  rcases hL_ge5 with rfl | hL7
  · exact ⟨c, hc⟩
  · exfalso
    let S : Finset V := Finset.univ.image c
    have hScard : S.card = L := by
      rw [Finset.card_image_of_injective _ hcinj]
      simp [ZMod.card]
    have hbound : ∀ x : V, (S.filter (G.Adj x)).card ≤ 2 := by
      intro x
      by_contra hgt2
      have hge3 : 3 ≤ (Finset.univ.filter (fun i : ZMod L => G.Adj x (c i))).card := by
        have himg : (Finset.univ.filter (fun i : ZMod L => G.Adj x (c i))).card =
            (S.filter (G.Adj x)).card := by
          refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image] at hi ⊢
            exact ⟨⟨i, rfl⟩, hi⟩
          · intro i _ j _ h; exact hcinj h
          · intro v hv
            simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hv
            obtain ⟨⟨i, rfl⟩, hadj⟩ := hv
            exact ⟨i, by simp [hadj], rfl⟩
        omega
      let F := Finset.univ.filter (fun i : ZMod L => G.Adj x (c i))
      have hFge3 : 2 < F.card := by change 2 < (Finset.univ.filter (fun i : ZMod L => G.Adj x (c i))).card; omega
      obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hFge3
      have hx_adj : ∀ i ∈ F, G.Adj x (c i) := fun i hi => (Finset.mem_filter.mp hi).2
      have h_no_consec : ∀ p q : ZMod L, G.Adj x (c p) → G.Adj x (c q) → p + 1 ≠ q := by
        intro p q hp hq hpq
        subst hpq
        exact not_adj_both_of_adj hcf (hc p) ⟨hp, hq⟩
      have hvals_ne : i₁.val ≠ i₂.val ∧ i₁.val ≠ i₃.val ∧ i₂.val ≠ i₃.val :=
        ⟨fun h => h12 (by rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, h]),
         fun h => h13 (by rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₃, h]),
         fun h => h23 (by rw [← ZMod.natCast_zmod_val i₂, ← ZMod.natCast_zmod_val i₃, h])⟩
      have h3pts : ∃ a b e : ZMod L, a.val < b.val ∧ b.val < e.val ∧
          G.Adj x (c a) ∧ G.Adj x (c b) ∧ G.Adj x (c e) := by
        have h1 := hx_adj i₁ hi₁
        have h2 := hx_adj i₂ hi₂
        have h3 := hx_adj i₃ hi₃
        rcases lt_or_gt_of_ne hvals_ne.1 with ha | ha <;>
        rcases lt_or_gt_of_ne hvals_ne.2.1 with hb | hb <;>
        rcases lt_or_gt_of_ne hvals_ne.2.2 with hc' | hc'
        · exact ⟨i₁, i₂, i₃, ha, hc', h1, h2, h3⟩
        · exact ⟨i₁, i₃, i₂, hb, hc', h1, h3, h2⟩
        · exfalso; omega
        · exact ⟨i₃, i₁, i₂, hb, ha, h3, h1, h2⟩
        · exact ⟨i₂, i₁, i₃, ha, hb, h2, h1, h3⟩
        · exfalso; omega
        · exact ⟨i₂, i₃, i₁, hc', hb, h2, h3, h1⟩
        · exact ⟨i₃, i₂, i₁, hc', ha, h3, h2, h1⟩
      obtain ⟨a, b, e, hab, hbe, hxa, hxb, hxe⟩ := h3pts
      have haL : a.val < L := ZMod.val_lt a
      have hbL : b.val < L := ZMod.val_lt b
      have heL : e.val < L := ZMod.val_lt e
      let d₁ := b.val - a.val
      let d₂ := e.val - b.val
      let d₃ := L + a.val - e.val
      have hsum_d : d₁ + d₂ + d₃ = L := by omega
      have hd1_ge2 : 2 ≤ d₁ := by
        by_contra hd
        have h1 : b.val = a.val + 1 := by omega
        have hba : a + 1 = b := by
          rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h1]
          push_cast; ring
        exact h_no_consec a b hxa hxb hba
      have hd2_ge2 : 2 ≤ d₂ := by
        by_contra hd
        have h1 : e.val = b.val + 1 := by omega
        have heb : b + 1 = e := by
          rw [← ZMod.natCast_zmod_val b, ← ZMod.natCast_zmod_val e, h1]
          push_cast; ring
        exact h_no_consec b e hxb hxe heb
      have hd3_ge2 : 2 ≤ d₃ := by
        by_contra hd
        have h1 : e.val + 1 = a.val + L := by omega
        have hae : e + 1 = a := by
          rw [← ZMod.natCast_zmod_val e, ← ZMod.natCast_zmod_val a]
          have := congrArg (Nat.cast (R := ZMod L)) h1
          simpa [Nat.cast_add, ZMod.natCast_self] using this
        exact h_no_consec e a hxe hxa hae
      have hodd_d : Odd d₁ ∨ Odd d₂ ∨ Odd d₃ := by
        by_contra hnone
        rw [not_or, not_or] at hnone
        have he1 : Even d₁ := Nat.not_odd_iff_even.mp hnone.1
        have he2 : Even d₂ := Nat.not_odd_iff_even.mp hnone.2.1
        have he3 : Even d₃ := Nat.not_odd_iff_even.mp hnone.2.2
        exact Nat.not_odd_iff_even.mpr (hsum_d ▸ (he1.add he2).add he3) hL_odd
      have hshort : ∀ (s t : ZMod L) (d : ℕ), 2 ≤ d → d ≤ L - 4 → Odd d →
          G.Adj x (c s) → G.Adj x (c t) →
          ((s.val + d : ℕ) : ZMod L) = t → False := by
        intro s t d hd2 hdL hd_odd hxs hxt hst
        have hlt : d + 2 < L := by omega
        have hodd2 : Odd (d + 2) := by
          rcases hd_odd with ⟨m, rfl⟩
          exact ⟨m + 1, by ring⟩
        haveI : NeZero (d + 2) := ⟨by omega⟩
        let c' : ZMod (d + 2) → V := fun k =>
          if k.val = 0 then x else c ((s.val + (k.val - 1) : ℕ) : ZMod L)
        have hc' : ∀ k : ZMod (d + 2), G.Adj (c' k) (c' (k + 1)) := by
          intro k
          have hk : k.val < d + 2 := ZMod.val_lt k
          have h1val : (1 : ZMod (d + 2)).val = 1 :=
            (ZMod.val_one_eq_one_mod (d + 2)).trans (Nat.mod_eq_of_lt (by omega))
          have hnext : (k + 1).val = (k.val + 1) % (d + 2) := by rw [ZMod.val_add, h1val]
          by_cases hk0 : k.val = 0
          · have hk1 : (k + 1).val = 1 := by rw [hnext, hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
            simp only [c', hk0, ↓reduceIte, hk1, Nat.one_ne_zero, Nat.sub_self, add_zero,
              ZMod.natCast_zmod_val]
            exact hxs
          · by_cases hklast : k.val = d + 1
            · have hknext : (k + 1).val = 0 := by
                rw [hnext, hklast, show d + 1 + 1 = d + 2 by ring, Nat.mod_self]
              simp only [c', hk0, ↓reduceIte, hknext, hklast, Nat.add_sub_cancel]
              rw [hst]
              exact hxt.symm
            · have hknext : (k + 1).val = k.val + 1 := by
                rw [hnext, Nat.mod_eq_of_lt (by omega)]
              have hk1_ne0 : k.val + 1 ≠ 0 := by omega
              simp only [c', hk0, ↓reduceIte, hknext, hk1_ne0]
              have hstep := hc ((s.val + (k.val - 1) : ℕ) : ZMod L)
              have hsub1 : k.val + 1 - 1 = k.val - 1 + 1 := by omega
              rw [hsub1]
              have hsucc : ((s.val + (k.val - 1) : ℕ) : ZMod L) + 1 =
                  ((s.val + (k.val - 1 + 1) : ℕ) : ZMod L) := by push_cast; ring
              rwa [hsucc] at hstep
        exact hL_min (d + 2) hlt ⟨hodd2, c', hc'⟩
      rcases hodd_d with hd1 | hd2 | hd3
      · refine hshort a b d₁ hd1_ge2 (by omega) hd1 hxa hxb ?_
        rw [← ZMod.natCast_zmod_val b, show a.val + d₁ = b.val by omega]
      · refine hshort b e d₂ hd2_ge2 (by omega) hd2 hxb hxe ?_
        rw [← ZMod.natCast_zmod_val e, show b.val + d₂ = e.val by omega]
      · refine hshort e a d₃ hd3_ge2 (by omega) hd3 hxe hxa ?_
        rw [← ZMod.natCast_zmod_val a]
        have hsum_ea : e.val + d₃ = a.val + L := by omega
        have := congrArg (Nat.cast (R := ZMod L)) hsum_ea
        simpa [Nat.cast_add, ZMod.natCast_self] using this
    have hsum_le : ∑ u ∈ S, G.degree u ≤ 2 * Fintype.card V :=
      degree_sum_le_card_mul_bound S 2 hbound
    have h1 : L * (3 * Fintype.card V) < 8 * ∑ u ∈ S, G.degree u := by
      calc
        L * (3 * Fintype.card V) = ∑ _u ∈ S, (3 * Fintype.card V) := by
          simp [Finset.sum_const, hScard]
        _ < ∑ u ∈ S, 8 * G.degree u := by
          refine Finset.sum_lt_sum (fun u _ => (hdeg u).le) ?_
          exact ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_univ 0), hdeg (c 0)⟩
        _ = 8 * ∑ u ∈ S, G.degree u := by rw [← Finset.mul_sum]
    have hlt_16 : L * (3 * Fintype.card V) < 16 * Fintype.card V := by omega
    have hpos_V : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c 0⟩
    nlinarith

theorem haggkvist_c5_hom (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v : V, 3 * Fintype.card V < 8 * G.degree v) :
    ∃ f : V → ZMod 5, ∀ u v : V, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u := by
  classical
  obtain ⟨G', hGG', hmax⟩ := exists_maxTriangleFree_supergraph G hcf
  have hdeg' : ∀ v : V, 3 * Fintype.card V < 8 * G'.degree v := by
    intro v
    have hle : G.degree v ≤ G'.degree v := SimpleGraph.degree_le_of_le hGG'
    have hv := hdeg v
    omega
  by_cases hbip : G'.IsBipartite
  · obtain ⟨col⟩ := hbip
    refine ⟨fun v => if col v = 0 then 0 else 1, ?_⟩
    intro u v huv
    have huv' : G'.Adj u v := hGG' huv
    have hne : col u ≠ col v := col.valid huv'
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    rcases hfin2 (col u) with hcu | hcu <;> rcases hfin2 (col v) with hcv | hcv <;> simp_all
  · obtain ⟨c, hc⟩ := exists_c5_of_not_bipartite hmax.1 hdeg' hbip
    have hex_u : ∀ x : V, ∃ i : ZMod 5, G'.Adj x (c (i - 1)) ∧ G'.Adj x (c (i + 1)) := by
      intro x
      by_cases hhit : ∃ j : ZMod 5, G'.Adj x (c j)
      · obtain ⟨j, hxj⟩ := hhit
        let a : ZMod 5 → V := fun k => c (j + k)
        have ha : ∀ k : ZMod 5, G'.Adj (a k) (a (k + 1)) := by
          intro k
          simpa [a, add_assoc] using hc (j + k)
        have hx0 : G'.Adj x (a 0) := by simpa [a] using hxj
        rcases c5_adj_dichotomy hmax hdeg' a ha hx0 with hx2 | hx3
        · refine ⟨j + 1, ?_, ?_⟩
          · simpa [add_sub_cancel_right] using hxj
          · simpa [a, add_assoc, show (1 : ZMod 5) + 1 = 2 by decide] using hx2
        · refine ⟨j - 1, ?_, ?_⟩
          · have hsub : j - 1 - 1 = j + 3 := by
              calc j - 1 - 1 = j + ((-1 : ZMod 5) - 1) := by ring
              _ = j + 3 := by rw [show (-1 : ZMod 5) - 1 = 3 by decide]
            simpa [hsub, a] using hx3
          · simpa [sub_add_cancel] using hxj
      · push Not at hhit
        have hxne0 : x ≠ c 0 := by
          intro heq
          exact hhit 1 (heq ▸ hc 0)
        obtain ⟨w, hxw, hw0⟩ := hmax.2 x (c 0) hxne0 (hhit 0)
        rcases c5_adj_dichotomy hmax hdeg' c hc hw0 with hw2 | hw3
        · let a : ZMod 5 → V := ![w, c 2, c 3, c 4, c 0]
          have ha : ∀ k : ZMod 5, G'.Adj (a k) (a (k + 1)) := by
            intro k; fin_cases k
            · exact hw2
            · exact hc 2
            · exact hc 3
            · exact hc 4
            · exact hw0.symm
          have hxw' : G'.Adj x (a 0) := hxw
          rcases c5_adj_dichotomy hmax hdeg' a ha hxw' with hx2 | hx3
          · exact False.elim (hhit 3 hx2)
          · exact False.elim (hhit 4 hx3)
        · let a : ZMod 5 → V := ![w, c 0, c 1, c 2, c 3]
          have ha : ∀ k : ZMod 5, G'.Adj (a k) (a (k + 1)) := by
            intro k; fin_cases k
            · exact hw0
            · exact hc 0
            · exact hc 1
            · exact hc 2
            · exact hw3.symm
          have hxw' : G'.Adj x (a 0) := hxw
          rcases c5_adj_dichotomy hmax hdeg' a ha hxw' with hx2 | hx3
          · exact False.elim (hhit 1 hx2)
          · exact False.elim (hhit 2 hx3)
    refine ⟨fun x => Classical.choose (hex_u x), ?_⟩
    intro u v huv
    have huv' : G'.Adj u v := hGG' huv
    obtain ⟨fu, hfu⟩ : ∃ fu, fu = Classical.choose (hex_u u) := ⟨_, rfl⟩
    obtain ⟨fv, hfv⟩ : ∃ fv, fv = Classical.choose (hex_u v) := ⟨_, rfl⟩
    obtain ⟨hu1, hu2⟩ := hfu ▸ Classical.choose_spec (hex_u u)
    obtain ⟨hv1, hv2⟩ := hfv ▸ Classical.choose_spec (hex_u v)
    dsimp only
    rw [← hfu, ← hfv]
    have h11 : fu - 1 ≠ fv - 1 := fun h =>
      not_adj_both_of_adj hmax.1 huv' ⟨hu1.symm, (congrArg c h.symm ▸ hv1.symm)⟩
    have h12 : fu - 1 ≠ fv + 1 := fun h =>
      not_adj_both_of_adj hmax.1 huv' ⟨hu1.symm, (congrArg c h.symm ▸ hv2.symm)⟩
    have h21 : fu + 1 ≠ fv - 1 := fun h =>
      not_adj_both_of_adj hmax.1 huv' ⟨hu2.symm, (congrArg c h.symm ▸ hv1.symm)⟩
    have h22 : fu + 1 ≠ fv + 1 := fun h =>
      not_adj_both_of_adj hmax.1 huv' ⟨hu2.symm, (congrArg c h.symm ▸ hv2.symm)⟩
    exact (by decide : ∀ a b : ZMod 5,
      a - 1 ≠ b - 1 → a - 1 ≠ b + 1 → a + 1 ≠ b - 1 → a + 1 ≠ b + 1 →
      a + 1 = b ∨ b + 1 = a) fu fv h11 h12 h21 h22

private lemma rat_am_gm2 (u v : ℚ) : u * v ≤ ((u + v) / 2) ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

private lemma rat_am_gm4 {a b c d : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ ((a + b + c + d) / 4) ^ 4 := by
  have h1 := rat_am_gm2 a b
  have h2 := rat_am_gm2 c d
  have h12 : a * b * (c * d) ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 :=
    mul_le_mul h1 h2 (mul_nonneg hc hd) (sq_nonneg _)
  have h3 := rat_am_gm2 ((a + b) / 2) ((c + d) / 2)
  have hnn : 0 ≤ (a + b) / 2 * ((c + d) / 2) := mul_nonneg (by linarith) (by linarith)
  have h3sq : ((a + b) / 2 * ((c + d) / 2)) ^ 2 ≤ ((((a + b) / 2 + (c + d) / 2) / 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hnn h3 2
  calc
    a * b * c * d = a * b * (c * d) := by ring
    _ ≤ ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 := h12
    _ = ((a + b) / 2 * ((c + d) / 2)) ^ 2 := by ring
    _ ≤ ((((a + b) / 2 + (c + d) / 2) / 2) ^ 2) ^ 2 := h3sq
    _ = ((a + b + c + d) / 4) ^ 4 := by ring

private lemma rat_am_gm8_five {x0 x1 x2 x3 x4 m : ℚ}
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hm : 0 ≤ m)
    (hsum : x0 + x1 + x2 + x3 + x4 = 5 * m) :
    x0 * x1 * x2 * x3 * x4 * m ^ 3 ≤ m ^ 8 := by
  have hA := rat_am_gm4 hx0 hx1 hx2 hx3
  have hB := rat_am_gm4 hx4 hm hm hm
  have hB0 : 0 ≤ x4 * m * m * m := by positivity
  have hAB : (x0 * x1 * x2 * x3) * (x4 * m * m * m) ≤
      ((x0 + x1 + x2 + x3) / 4) ^ 4 * ((x4 + m + m + m) / 4) ^ 4 :=
    mul_le_mul hA hB hB0 (by positivity)
  have hu : 0 ≤ (x0 + x1 + x2 + x3) / 4 := by linarith
  have hv : 0 ≤ (x4 + m + m + m) / 4 := by linarith
  have h2 := rat_am_gm2 ((x0 + x1 + x2 + x3) / 4) ((x4 + m + m + m) / 4)
  have hpow4 : (((x0 + x1 + x2 + x3) / 4) * ((x4 + m + m + m) / 4)) ^ 4 ≤
      ((((x0 + x1 + x2 + x3) / 4 + (x4 + m + m + m) / 4) / 2) ^ 2) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg hu hv) h2 4
  have hlin : ((x0 + x1 + x2 + x3) / 4 + (x4 + m + m + m) / 4) / 2 = m := by linarith
  calc
    x0 * x1 * x2 * x3 * x4 * m ^ 3 = (x0 * x1 * x2 * x3) * (x4 * m * m * m) := by ring
    _ ≤ ((x0 + x1 + x2 + x3) / 4) ^ 4 * ((x4 + m + m + m) / 4) ^ 4 := hAB
    _ = (((x0 + x1 + x2 + x3) / 4) * ((x4 + m + m + m) / 4)) ^ 4 := by ring
    _ ≤ ((((x0 + x1 + x2 + x3) / 4 + (x4 + m + m + m) / 4) / 2) ^ 2) ^ 4 := hpow4
    _ = (m ^ 2) ^ 4 := by rw [hlin]
    _ = m ^ 8 := by ring

theorem am_gm_five_pair (a : ZMod 5 → ℕ) :
    ∃ i : ZMod 5, 25 * (a i * a (i + 1)) ≤ (∑ j : ZMod 5, a j) ^ 2 := by
  by_contra hnone
  push Not at hnone
  set s := ∑ j : ZMod 5, a j
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq0 : s = 0 := by omega
    have hz : ∀ j : ZMod 5, a j = 0 := fun j =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (by omega))
    have h0 := hnone 0
    simp [s, hz] at h0
  let x : ZMod 5 → ℚ := fun i => (a i : ℚ)
  let m : ℚ := (s : ℚ) / 5
  have hm_pos : 0 < m := by positivity
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i => by positivity
  have hsum_x : x 0 + x 1 + x 2 + x 3 + x 4 = 5 * m := by
    have hs_eq : (s : ℚ) = x 0 + x 1 + x 2 + x 3 + x 4 := by
      calc (s : ℚ) = ∑ j : ZMod 5, x j := by simp [s, x, Nat.cast_sum]
        _ = ∑ j : Fin 5, x j := rfl
        _ = x 0 + x 1 + x 2 + x 3 + x 4 := by rw [Fin.sum_univ_five]; rfl
    dsimp [m]
    linarith
  have hlt : ∀ i : ZMod 5, m ^ 2 < x i * x (i + 1) := by
    intro i
    have hi : (s : ℚ) ^ 2 < 25 * (x i * x (i + 1)) := by
      dsimp [x]
      exact_mod_cast hnone i
    rw [show m ^ 2 = (s : ℚ) ^ 2 / 25 by dsimp [m]; ring]
    linarith
  have h0 : m ^ 2 < x 0 * x 1 := by simpa [show (0 : ZMod 5) + 1 = 1 by decide] using hlt 0
  have h1 : m ^ 2 < x 1 * x 2 := by simpa [show (1 : ZMod 5) + 1 = 2 by decide] using hlt 1
  have h2 : m ^ 2 < x 2 * x 3 := by simpa [show (2 : ZMod 5) + 1 = 3 by decide] using hlt 2
  have h3 : m ^ 2 < x 3 * x 4 := by simpa [show (3 : ZMod 5) + 1 = 4 by decide] using hlt 3
  have h4 : m ^ 2 < x 4 * x 0 := by simpa [show (4 : ZMod 5) + 1 = 0 by decide] using hlt 4
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have hmul_lt : ∀ {a b c d : ℚ}, 0 < a → a < b → 0 < c → c < d → a * c < b * d :=
    fun ha hab hc hcd => (mul_lt_mul_of_pos_right hab hc).trans (mul_lt_mul_of_pos_left hcd (ha.trans hab))
  have hm10 : m ^ 10 < (x 0 * x 1 * x 2 * x 3 * x 4) ^ 2 := by
    have p1 := hmul_lt hm2_pos h0 hm2_pos h1
    have p2 := hmul_lt (mul_pos hm2_pos hm2_pos) p1 hm2_pos h2
    have p3 := hmul_lt (mul_pos (mul_pos hm2_pos hm2_pos) hm2_pos) p2 hm2_pos h3
    have p4 := hmul_lt (mul_pos (mul_pos (mul_pos hm2_pos hm2_pos) hm2_pos) hm2_pos) p3 hm2_pos h4
    calc
      m ^ 10 = m ^ 2 * m ^ 2 * m ^ 2 * m ^ 2 * m ^ 2 := by ring
      _ < x 0 * x 1 * (x 1 * x 2) * (x 2 * x 3) * (x 3 * x 4) * (x 4 * x 0) := p4
      _ = (x 0 * x 1 * x 2 * x 3 * x 4) ^ 2 := by ring
  have hm5 : m ^ 5 < x 0 * x 1 * x 2 * x 3 * x 4 := by
    by_contra hle
    push Not at hle
    have hsq : (x 0 * x 1 * x 2 * x 3 * x 4) ^ 2 ≤ (m ^ 5) ^ 2 := by
      calc (x 0 * x 1 * x 2 * x 3 * x 4) ^ 2
          = (x 0 * x 1 * x 2 * x 3 * x 4) * (x 0 * x 1 * x 2 * x 3 * x 4) := sq _
        _ ≤ m ^ 5 * m ^ 5 := mul_self_le_mul_self (by positivity) hle
        _ = (m ^ 5) ^ 2 := (sq _).symm
    exact absurd hm10 (not_lt_of_ge (by
      calc
        (x 0 * x 1 * x 2 * x 3 * x 4) ^ 2 ≤ (m ^ 5) ^ 2 := hsq
        _ = m ^ 10 := by ring))
  have h8 : x 0 * x 1 * x 2 * x 3 * x 4 * m ^ 3 ≤ m ^ 8 :=
    rat_am_gm8_five (hx_nonneg 0) (hx_nonneg 1) (hx_nonneg 2) (hx_nonneg 3) (hx_nonneg 4)
      hm_pos.le hsum_x
  have hm8_lt : m ^ 8 < x 0 * x 1 * x 2 * x 3 * x 4 * m ^ 3 := by
    calc
      m ^ 8 = m ^ 5 * m ^ 3 := by ring
      _ < x 0 * x 1 * x 2 * x 3 * x 4 * m ^ 3 := mul_lt_mul_of_pos_right hm5 (pow_pos hm_pos 3)
  exact absurd hm8_lt (not_lt_of_ge h8)

private def c5PartEdgePred (f : V → ZMod 5) (i : ZMod 5) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide ((f u = i ∧ f v = i + 1) ∨ (f u = i + 1 ∧ f v = i)),
    fun _ _ => by simp [or_comm, and_comm]⟩

private lemma zmod5_bipartite_check (du dv : ZMod 5)
    (hstep : du + 1 = dv ∨ dv + 1 = du)
    (hne_pair : ¬ ((du = 0 ∧ dv = 1) ∨ (du = 1 ∧ dv = 0))) :
    ((du = 0 ∨ du = 1 ∨ du = 3) ∧ ¬(dv = 0 ∨ dv = 1 ∨ dv = 3)) ∨
    (¬(du = 0 ∨ du = 1 ∨ du = 3) ∧ (dv = 0 ∨ dv = 1 ∨ dv = 3)) := by
  revert du dv hstep hne_pair
  decide

theorem exists_bipartite_del_c5_part (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ZMod 5) (hf : ∀ u v : V, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u)
    (i : ZMod 5) :
    let part := fun j : ZMod 5 => Finset.univ.filter (fun v : V => f v = j)
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (letI := Classical.decRel H.Adj;
        (G.edgeFinset \ H.edgeFinset).card ≤
          (G.edgeFinset.filter (fun e => c5PartEdgePred f i e = true)).card) ∧
      (G.edgeFinset.filter (fun e => c5PartEdgePred f i e = true)).card ≤
        (part i).card * (part (i + 1)).card := by
  classical
  let s : Set V := {v | f v = i ∨ f v = i + 1 ∨ f v = i + 3}
  let H : SimpleGraph V := G.between s sᶜ
  refine ⟨H, G.between_le, SimpleGraph.between_isBipartite disjoint_compl_right, ?_, ?_⟩
  · refine Finset.card_le_card ?_
    intro e he
    rw [Finset.mem_sdiff] at he
    obtain ⟨heG, heH⟩ := he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heG
      have heH' : ¬ H.Adj u v := fun hadj =>
        heH (by convert (H.mem_edgeFinset.mpr (by rw [SimpleGraph.mem_edgeSet]; exact hadj)))
      rw [Finset.mem_filter, G.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine ⟨heG, ?_⟩
      simp only [c5PartEdgePred, Sym2.lift_mk, decide_eq_true_eq]
      have hadj := hf u v heG
      by_contra hnot
      apply heH'
      rw [SimpleGraph.between_adj]
      refine ⟨heG, ?_⟩
      obtain ⟨du, hdu⟩ : ∃ du : ZMod 5, du = f u - i := ⟨_, rfl⟩
      obtain ⟨dv, hdv⟩ : ∃ dv : ZMod 5, dv = f v - i := ⟨_, rfl⟩
      have hstep : du + 1 = dv ∨ dv + 1 = du := by
        rcases hadj with h | h
        · left; rw [hdu]; calc f u - i + 1 = f u + 1 - i := by ring
            _ = f v - i := by rw [h]
            _ = dv := hdv.symm
        · right; rw [hdv]; calc f v - i + 1 = f v + 1 - i := by ring
            _ = f u - i := by rw [h]
            _ = du := hdu.symm
      have hne_pair : ¬ ((du = 0 ∧ dv = 1) ∨ (du = 1 ∧ dv = 0)) := by
        intro hbad; apply hnot
        rcases hbad with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · left
          rw [hdu] at h0; rw [hdv] at h1
          exact ⟨sub_eq_zero.mp h0, by linear_combination h1⟩
        · right
          rw [hdu] at h1; rw [hdv] at h0
          exact ⟨by linear_combination h1, sub_eq_zero.mp h0⟩
      have hs_u : u ∈ s ↔ du = 0 ∨ du = 1 ∨ du = 3 := by
        simp only [s, Set.mem_setOf_eq]
        rw [hdu]
        constructor <;> rintro (h | h | h)
        · left; rw [h, sub_self]
        · right; left; rw [h]; ring
        · right; right; rw [h]; ring
        · left; exact sub_eq_zero.mp h
        · right; left; linear_combination h
        · right; right; linear_combination h
      have hs_v : v ∈ s ↔ dv = 0 ∨ dv = 1 ∨ dv = 3 := by
        simp only [s, Set.mem_setOf_eq]
        rw [hdv]
        constructor <;> rintro (h | h | h)
        · left; rw [h, sub_self]
        · right; left; rw [h]; ring
        · right; right; rw [h]; ring
        · left; exact sub_eq_zero.mp h
        · right; left; linear_combination h
        · right; right; linear_combination h
      rw [Set.mem_compl_iff, Set.mem_compl_iff, hs_u, hs_v]
      exact zmod5_bipartite_check du dv hstep hne_pair
  · let part := fun j : ZMod 5 => Finset.univ.filter (fun v : V => f v = j)
    have hsub : G.edgeFinset.filter (fun e => c5PartEdgePred f i e = true) ⊆
        ((part i) ×ˢ (part (i + 1))).image (fun p : V × V => s(p.1, p.2)) := by
      intro e he
      rw [Finset.mem_filter] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [c5PartEdgePred, Sym2.lift_mk, decide_eq_true_eq] at he
        rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩ <;>
            simp [part, hu, hv]
        · refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨?_, ?_⟩, Sym2.eq_swap⟩ <;>
            simp [part, hu, hv]
    calc
      (G.edgeFinset.filter (fun e => c5PartEdgePred f i e = true)).card
          ≤ (((part i) ×ˢ (part (i + 1))).image (fun p : V × V => s(p.1, p.2))).card :=
            Finset.card_le_card hsub
      _ ≤ ((part i) ×ˢ (part (i + 1))).card := Finset.card_image_le
      _ = (part i).card * (part (i + 1)).card := Finset.card_product _ _

theorem c5_cut_partition_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ZMod 5) (hf : ∀ u v : V, G.Adj u v → f u + 1 = f v ∨ f v + 1 = f u) :
    ∑ i : ZMod 5, (G.edgeFinset.filter (fun e => c5PartEdgePred f i e = true)).card =
      G.edgeFinset.card := by
  classical
  have huniq : ∀ e ∈ G.edgeFinset, ∃! i : ZMod 5, c5PartEdgePred f i e = true := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases hf u v he with h | h
      · refine ⟨f u, by simp [c5PartEdgePred, h], ?_⟩
        intro j hj
        simp only [c5PartEdgePred, Sym2.lift_mk, decide_eq_true_eq] at hj
        rcases hj with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1.symm
        · exfalso
          have h2eq : (2 : ZMod 5) = 0 := by linear_combination h - h1 + h2
          revert h2eq; decide
      · refine ⟨f v, by simp [c5PartEdgePred, h], ?_⟩
        intro j hj
        simp only [c5PartEdgePred, Sym2.lift_mk, decide_eq_true_eq] at hj
        rcases hj with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exfalso
          have h2eq : (2 : ZMod 5) = 0 := by linear_combination h + h1 - h2
          revert h2eq; decide
        · exact h2.symm
  calc
    ∑ i : ZMod 5, (G.edgeFinset.filter (fun e => c5PartEdgePred f i e = true)).card
        = ∑ i : ZMod 5, ∑ e ∈ G.edgeFinset, if c5PartEdgePred f i e = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.card_filter]
    _ = ∑ e ∈ G.edgeFinset, ∑ i : ZMod 5, if c5PartEdgePred f i e = true then 1 else 0 :=
            Finset.sum_comm
    _ = ∑ _e ∈ G.edgeFinset, (1 : ℕ) := by
          refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨i₀, hi₀, hi₀_uniq⟩ := huniq e he
          have h1 : (Finset.univ.filter (fun i : ZMod 5 => c5PartEdgePred f i e = true)) = {i₀} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => hi₀_uniq j h, fun h => h ▸ hi₀⟩
          rw [← Finset.card_filter, h1, Finset.card_singleton]
    _ = G.edgeFinset.card := by simp

end EGSFree

end Erdos23

