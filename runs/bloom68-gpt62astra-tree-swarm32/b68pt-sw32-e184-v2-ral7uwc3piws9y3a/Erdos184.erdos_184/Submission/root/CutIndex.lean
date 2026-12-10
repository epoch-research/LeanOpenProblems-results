import Submission.CutPartition

/-! # Indexed cut-dense clusters and transport of their induced cut counts -/

open Finset Filter SimpleGraph

namespace Erdos184.CFS

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma interedges_induce (C : Set V) (X Y : Finset C) :
    ((G.induce C).interedges X Y).card =
    (G.interedges (X.map (Function.Embedding.subtype _)) (Y.map (Function.Embedding.subtype _))).card := by
  classical
  let f := Function.Embedding.subtype (fun v : V => v ∈ C)
  change _ = (G.interedges (X.map f) (Y.map f)).card
  rw [← Finset.card_map (f.prodMap f) (s := (G.induce C).interedges X Y)]
  congr 1
  ext ⟨v,w⟩
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,eq⟩ := Finset.mem_map.1 h
    rw [SimpleGraph.mk_mem_interedges_iff] at hm ⊢
    cases eq
    exact ⟨Finset.mem_map.2 ⟨x,hm.1,rfl⟩,Finset.mem_map.2 ⟨y,hm.2.1,rfl⟩, hm.2.2⟩
  · intro h
    rw [SimpleGraph.mk_mem_interedges_iff] at h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.1 h.1
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.1 h.2.1
    exact Finset.mem_map.2 ⟨⟨x,y⟩, ((G.induce C).mk_mem_interedges_iff).2 ⟨hx,hy,h.2.2⟩,rfl⟩

private lemma eventually_amp_rpow (k : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, k * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop k, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  dsimp at hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hpos
  rw [Real.rpow_sub hp] at hn
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mp hn

open scoped Classical in
/-- The cut surplus construction with polynomial parameters and an indexed fiber interface. -/
theorem exists_indexed_cut_clusters : ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), N₀ ≤ Fintype.card V →
    (∀ v : V, (Fintype.card V : ℝ) ^ (999 / 1000 : ℝ) ≤ G.degree v) →
    ∃ (k : ℕ) (cl : V → Fin k), (k : ℝ) ≤ (Fintype.card V : ℝ) ^ (5 / 1000 : ℝ) ∧
    ∀ i : Fin k,
      (Fintype.card V : ℝ) ^ (99 / 100 : ℝ) ≤ (Fintype.card {v : V // cl v = i} : ℝ) ∧
      ∀ X : Finset {v : V // cl v = i}, X.card * Xᶜ.card ≤
        ⌈(Fintype.card V : ℝ) ^ (1 / 50 : ℝ)⌉₊ *
        ((G.induce {v | cl v = i}).interedges Xᶜ X).card := by
  classical
  have s1 := eventually_amp_rpow 2 (by norm_num : (49 / 50 : ℝ) < 999 / 1000)
  have s2 := eventually_amp_rpow 2 (by norm_num : (995 / 1000 : ℝ) < 999 / 1000)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((s1.and s2).and (eventually_ge_atTop (1:ℕ)))
  refine ⟨N,?_⟩
  intro V _ _ G hNn hdeg
  let n : ℝ := Fintype.card V
  obtain ⟨⟨h1,h2⟩,hp⟩ := hN (Fintype.card V) hNn
  have hone : 1 ≤ n := by dsimp [n]; exact_mod_cast hp
  have hn : 0 < n := by linarith
  let d := n ^ (-(1 / 50) : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg hn.le _
  change 2 * n ^ (49 / 50 : ℝ) ≤ n ^ (999 / 1000 : ℝ) at h1
  change 2 * n ^ (995 / 1000 : ℝ) ≤ n ^ (999 / 1000 : ℝ) at h2
  have hs : d * n ≤ n ^ (999 / 1000 : ℝ) / 2 := by
    dsimp [d]; nth_rw 2 [← Real.rpow_one n]; rw [← Real.rpow_add hn]; norm_num; linarith
  obtain ⟨P,hpos,hdis,hcov,hint,hext⟩ := exists_cutPartition G d
  have hsz (S : Finset V) (hm : S ∈ P) : n^(995/1000:ℝ) ≤ (S.card : ℝ) := by
    have := part_large_of_mindeg G hd hdeg hdis hcov hext hm (hpos S hm)
    change n ^ (999 / 1000 : ℝ) - d * n ≤ S.card at this
    linarith
  have own (v : V) : ∃ S ∈ P, v ∈ S := by
    have hv : v ∈ P.biUnion id := by simp [hcov]
    simpa using hv
  let owner (v : V) : P := ⟨(own v).choose, (own v).choose_spec.1⟩
  have mem_own (v : V) : v ∈ (owner v).val := (own v).choose_spec.2
  let e := Fintype.equivFin P
  let cl (v : V) := e (owner v)
  refine ⟨_,cl,?_,?_⟩
  · change ((Fintype.card P : ℕ) : ℝ) ≤ n ^ (5/1000 : ℝ)
    rw [Fintype.card_coe]
    have hsum : (∑ S ∈ P, (S.card : ℝ)) = n := by
      dsimp [n]; norm_cast; rw [← Finset.card_univ, ← hcov, Finset.card_biUnion hdis]; rfl
    have hb := Finset.sum_le_sum (s := P) (f := fun _ => n^(995/1000:ℝ)) hsz
    rw [Finset.sum_const, nsmul_eq_mul, hsum] at hb
    apply le_of_mul_le_mul_right (a := n^(995/1000:ℝ)) _ (Real.rpow_pos_of_pos hn _)
    rwa [← Real.rpow_add hn, show (5/1000:ℝ) + 995/1000 = 1 by norm_num, Real.rpow_one]
  · intro i
    let S : Finset V := (e.symm i).1
    have hS : S ∈ P := (e.symm i).2
    let C : Set V := {v | cl v = i}
    let f := Function.Embedding.subtype (fun v : V => v ∈ C)
    have hf (v : V) : v ∈ C ↔ v ∈ S := by
      change e (owner v) = i ↔ v ∈ S
      rw [← e.eq_symm_apply]
      constructor
      · intro hv; simpa only [hv] using mem_own v
      · intro hs
        apply Subtype.ext
        by_contra hn
        exact Finset.disjoint_left.1 (hdis (owner v).2 hS hn) (mem_own v) hs
    have hu : (univ : Finset C).map f = S := by
      ext v
      constructor
      · intro h; obtain ⟨w,_,rfl⟩ := Finset.mem_map.1 h; exact (hf _).1 w.2
      · intro h; exact Finset.mem_map.2 ⟨⟨v,(hf _).2 h⟩,Finset.mem_univ _,rfl⟩
    have hcard : Fintype.card C = S.card := by rw [← hu]; simp
    constructor
    · change n^(99/100:ℝ) ≤ (Fintype.card C : ℝ)
      rw [hcard]
      exact (Real.rpow_le_rpow_of_exponent_le hone (by norm_num : (99/100:ℝ) ≤ 995/1000)).trans (hsz S hS)
    · intro X
      change X.card * Xᶜ.card ≤ ⌈n ^ (1/50:ℝ)⌉₊ * ((G.induce C).interedges Xᶜ X).card
      have hj := hint S hS (Xᶜ.map f) (X.map f) ((Finset.disjoint_map f).2 disjoint_compl_left)
        (by rw [← Finset.map_union, Finset.union_comm _ X, Finset.union_compl, hu])
      rw [← interedges_induce G C Xᶜ X, Finset.card_map, Finset.card_map] at hj
      have hpow : 0 < n ^ (1/50:ℝ) := Real.rpow_pos_of_pos hn _
      have hcut : (X.card : ℝ) * Xᶜ.card ≤ n^(1/50:ℝ) * ((G.induce C).interedges Xᶜ X).card := by
        change n ^ (-(1 / 50) : ℝ) * _ * _ ≤ _ at hj
        rw [Real.rpow_neg hn.le, mul_assoc, inv_mul_le_iff₀ hpow] at hj
        simpa [mul_comm] using hj
      exact_mod_cast hcut.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (n^(1/50:ℝ))) (Nat.cast_nonneg _))

end Erdos184.CFS
