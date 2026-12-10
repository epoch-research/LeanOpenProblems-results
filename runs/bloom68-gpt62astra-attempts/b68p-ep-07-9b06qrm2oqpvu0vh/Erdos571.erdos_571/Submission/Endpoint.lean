import Mathlib

open Filter SimpleGraph Asymptotics Finset
open scoped BigOperators Sym2
namespace Turan571Endpoint

abbrev P₃ := starGraph (0 : Fin 3)

lemma freeP₃ {V : Type*} (G : SimpleGraph V) :
    P₃.Free G ↔ ∀ x y z, G.Adj x y → G.Adj x z → y = z := by
  constructor
  · intro h x y z hxy hxz
    by_contra hyz
    apply h
    let f : Fin 3 → V := ![x,y,z]
    have hi : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [f, hxy.ne, hxz.ne, hxy.ne.symm, hxz.ne.symm, Ne.symm hyz]
    refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
    intro i j hAdj
    fin_cases i <;> fin_cases j <;> simp_all [P₃, f, hxy.symm, hxz.symm]
  · rintro h ⟨f⟩
    have h01 : G.Adj (f 0) (f 1) := f.toHom.map_adj (show P₃.Adj 0 1 by decide)
    have h02 : G.Adj (f 0) (f 2) := f.toHom.map_adj (show P₃.Adj 0 2 by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) (f.injective (h _ _ _ h01 h02))

lemma ex_le (n : ℕ) : extremalNumber n P₃ ≤ n/2 := by
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ h
  have hdeg : ∀ v, G.degree v ≤ 1 := by
    intro v
    apply card_le_one.mpr
    intro x hx y hy
    exact (freeP₃ G).mp h v x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)
  have H : 2 * G.edgeFinset.card ≤ n := calc
    2 * G.edgeFinset.card = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : Fin n, 1 := sum_le_sum fun v _ => hdeg v
    _ = n := by simp
  simp only [Fintype.card_fin]
  omega

def pairs (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x.val/2 = y.val/2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma ex_ge (n : ℕ) : n/2 ≤ extremalNumber n P₃ := by
  classical
  have hF : P₃.Free (pairs n) := by
    apply (freeP₃ _).2
    rintro x y z ⟨h1, h2⟩ ⟨h3, h4⟩
    apply Fin.ext
    have H1 := mt Fin.ext h1
    have H3 := mt Fin.ext h3
    omega
  let X (i : Fin (n/2)) : Fin n := ⟨2*i.val, by have := i.isLt; omega⟩
  let Y (i : Fin (n/2)) : Fin n := ⟨2*i.val+1, by have := i.isLt; omega⟩
  let f (i : Fin (n/2)) : ↥(pairs n).edgeFinset := ⟨s(X i, Y i), by
    apply mem_edgeFinset.mpr
    change X i ≠ Y i ∧ (2*i.val)/2 = (2*i.val+1)/2
    exact ⟨fun h => by have H := congrArg Fin.val h; dsimp [X,Y] at H; omega, by omega⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : s(X i, Y i) = s(X j, Y j) := congrArg Subtype.val hij
    apply Fin.ext
    rcases Sym2.eq_iff.mp he with h | h <;>
      have H := congrArg Fin.val h.1 <;> dsimp [X,Y] at H <;> omega
  have h1 := Fintype.card_le_of_injective f hf
  have h2 := card_edgeFinset_le_extremalNumber hF
  have H : n/2 ≤ (pairs n).edgeFinset.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using h1
  exact H.trans (by simpa only [Fintype.card_fin] using h2)

theorem exactEx (n : ℕ) : extremalNumber n P₃ = n/2 := le_antisymm (ex_le n) (ex_ge n)

theorem at_one : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  refine ⟨3, P₃, (isTree_starGraph _).isBipartite, ?_⟩
  simp only [exactEx, Rat.cast_one, Real.rpow_one]
  constructor
  · apply isBigO_iff.mpr
    refine ⟨1, .of_forall fun n => ?_⟩
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast Nat.div_le_self n 2
  · apply isBigO_iff.mpr
    refine ⟨3, (eventually_ge_atTop 2).mono fun n hn => ?_⟩
    simp only [Real.norm_natCast]
    exact_mod_cast (show n ≤ 3 * (n/2) by omega)

end Turan571Endpoint
