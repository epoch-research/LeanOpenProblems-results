import Submission.SixVertexClassify

/-!
# Breadth-first counting in bipartite girth-eight graphs

If a bipartite graph has no four- or six-cycle, nonbacktracking three-step
walks from one starting vertex have distinct endpoints.  Counting these walks
then gives the elementary Moore bound `d(d-1)² ≤ n` at minimum degree `d`.
This is proved using non-induced copies of cycles and explicit finite types.
-/

open SimpleGraph
open scoped BigOperators

namespace Erdos713SixVertexGirth

/-- Six distinct cyclically adjacent vertices give a non-induced six-cycle. -/
theorem cycle6_contained_of_hex {V : Type*} (G : SimpleGraph V) {a b c d e f : V}
    (h : Function.Injective (![a,b,c,d,e,f] : Fin 6 → V))
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : cycleGraph 6 ⊑ G := by
  let g : cycleGraph 6 →g G := {
    toFun := ![a,b,c,d,e,f]
    map_rel' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact False.elim ((by decide : ¬ (cycleGraph 6).Adj _ _) hij)
        | simpa using hab
        | simpa using hbc
        | simpa using hcd
        | simpa using hde
        | simpa using hef
        | simpa using hfa
        | simpa using hab.symm
        | simpa using hbc.symm
        | simpa using hcd.symm
        | simpa using hde.symm
        | simpa using hef.symm
        | simpa using hfa.symm
  }
  exact ⟨⟨g, h⟩⟩

/-- In the absence of four- and six-cycles, two nonbacktracking paths of
length three from the same start to the same end have identical midpoints. -/
theorem three_path_unique {V : Type*} (G : SimpleGraph V) (hbip : G.IsBipartite)
    (h4 : (cycleGraph 4).Free G) (h6 : (cycleGraph 6).Free G)
    {v a b c a' b' : V}
    (hva : G.Adj v a) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hva' : G.Adj v a') (ha'b' : G.Adj a' b') (hb'c : G.Adj b' c)
    (hbv : b ≠ v) (hb'v : b' ≠ v) (hca : c ≠ a) (hca' : c ≠ a') :
    a = a' ∧ b = b' := by
  classical
  have hvb'not : ¬ G.Adj v b' :=
    Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip hva' ha'b'.symm
  have hvbnot : ¬ G.Adj v b :=
    Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip hva hab.symm
  have hvcn : v ≠ c := by
    intro he
    apply hvbnot
    simpa [he] using hbc.symm
  have hab'n : a ≠ b' := by
    intro he
    apply hvb'not
    simpa [he] using hva
  have ha'bn : a' ≠ b := by
    intro he
    apply hvbnot
    simpa [he] using hva'
  by_cases haa : a = a'
  · subst a'
    have hbb : b = b' := by
      by_contra hbb
      apply h4
      exact Erdos713SixVertex.cycle4_contained_of_quad G hca.symm hbb hab hbc hb'c.symm ha'b'.symm
    exact ⟨rfl, hbb⟩
  · by_cases hbb : b = b'
    · subst b'
      apply False.elim
      apply h4
      exact Erdos713SixVertex.cycle4_contained_of_quad G hbv.symm haa hva hab ha'b'.symm hva'.symm
    · apply False.elim
      apply h6
      apply cycle6_contained_of_hex G (a := v) (b := a) (c := b) (d := c) (e := b') (f := a')
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [hva.ne, hva'.ne, hab.ne, ha'b'.ne, hbc.ne, hb'c.ne]
      · exact hva
      · exact hab
      · exact hbc
      · exact hb'c.symm
      · exact ha'b'.symm
      · exact hva'.symm

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A nonbacktracking length-three walk, represented as three nested choices. -/
abbrev ThreePaths (v : V) :=
  Σ a : ↥(G.neighborFinset v),
    Σ b : ↥((G.neighborFinset a).erase v), ↥((G.neighborFinset b).erase a)

/-- Its last vertex. -/
def endPoint {v : V} (p : ThreePaths G v) : V := p.2.2.1

/-- No two such walks can have the same endpoint. -/
theorem endPoint_injective (hbip : G.IsBipartite)
    (h4 : (cycleGraph 4).Free G) (h6 : (cycleGraph 6).Free G) (v : V) :
    Function.Injective (endPoint G (v := v)) := by
  rintro ⟨⟨a, ha⟩, ⟨⟨b, hb⟩, ⟨c, hc⟩⟩⟩ ⟨⟨a', ha'⟩, ⟨⟨b', hb'⟩, ⟨c', hc'⟩⟩⟩ he
  have hc_eq : c = c' := he
  subst c'
  have hva : G.Adj v a := by simpa using ha
  have hab : G.Adj a b := by simpa using (Finset.mem_erase.mp hb).2
  have hbc : G.Adj b c := by simpa using (Finset.mem_erase.mp hc).2
  have hva' : G.Adj v a' := by simpa using ha'
  have ha'b' : G.Adj a' b' := by simpa using (Finset.mem_erase.mp hb').2
  have hb'c : G.Adj b' c := by simpa using (Finset.mem_erase.mp hc').2
  have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
  have hb'v : b' ≠ v := (Finset.mem_erase.mp hb').1
  have hca : c ≠ a := (Finset.mem_erase.mp hc).1
  have hca' : c ≠ a' := (Finset.mem_erase.mp hc').1
  obtain ⟨rfl, rfl⟩ := three_path_unique G hbip h4 h6 hva hab hbc hva' ha'b' hb'c hbv hb'v hca hca'
  rfl

/-- Removing the preceding vertex from a neighbor set removes exactly one. -/
theorem forward_card (u v : V) (huv : G.Adj u v) :
    Fintype.card ↥((G.neighborFinset u).erase v) + 1 = G.degree u := by
  have hm : v ∈ G.neighborFinset u := by simpa using huv
  have hd : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩
  rw [Fintype.card_coe, Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree]
  omega

/-- At minimum degree `d`, there are at least `d(d-1)²` nonbacktracking
three-step walks from each vertex. -/
theorem threePaths_card_lower (d : ℕ) (hdeg : ∀ v, d ≤ G.degree v) (v : V) :
    d * (d - 1)^2 ≤ Fintype.card (ThreePaths G v) := by
  have hfirst : d ≤ Fintype.card ↥(G.neighborFinset v) := by
    simpa only [Fintype.card_coe, G.card_neighborFinset_eq_degree] using hdeg v
  have hmiddle (a : ↥(G.neighborFinset v)) :
      (d - 1)^2 ≤ ∑ b : ↥((G.neighborFinset a).erase v),
        Fintype.card ↥((G.neighborFinset b).erase a) := by
    have hva : G.Adj (a : V) v := by
      exact (G.mem_neighborFinset v a |>.mp a.property).symm
    have hcount : d - 1 ≤ Fintype.card ↥((G.neighborFinset a).erase v) := by
      have hf := forward_card G a v hva
      have hd := hdeg a
      omega
    calc
      (d - 1)^2 = (d - 1) * (d - 1) := by ring
      _ ≤ Fintype.card ↥((G.neighborFinset a).erase v) * (d - 1) := by gcongr
      _ = ∑ _b : ↥((G.neighborFinset a).erase v), (d - 1) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ b : ↥((G.neighborFinset a).erase v),
          Fintype.card ↥((G.neighborFinset b).erase a) := by
        apply Finset.sum_le_sum
        intro b _
        have hab : G.Adj (b : V) a := by
          exact (G.mem_neighborFinset a b |>.mp (Finset.mem_erase.mp b.property).2).symm
        have hf := forward_card G b a hab
        have hd := hdeg b
        omega
  calc
    d * (d - 1)^2 ≤ Fintype.card ↥(G.neighborFinset v) * (d - 1)^2 := by gcongr
    _ = ∑ _a : ↥(G.neighborFinset v), (d - 1)^2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ a : ↥(G.neighborFinset v),
        ∑ b : ↥((G.neighborFinset a).erase v),
          Fintype.card ↥((G.neighborFinset b).erase a) := by
      apply Finset.sum_le_sum
      intro a _
      exact hmiddle a
    _ = Fintype.card (ThreePaths G v) := by simp only [ThreePaths, Fintype.card_sigma]

/-- Bipartite girth at least eight implies the `d(d-1)² ≤ n` Moore bound. -/
theorem moore_bound [Nonempty V] (hbip : G.IsBipartite)
    (h4 : (cycleGraph 4).Free G) (h6 : (cycleGraph 6).Free G)
    (d : ℕ) (hdeg : ∀ v, d ≤ G.degree v) :
    d * (d - 1)^2 ≤ Fintype.card V := by
  let v : V := Classical.choice ‹Nonempty V›
  exact (threePaths_card_lower G d hdeg v).trans
    (Fintype.card_le_of_injective (endPoint G) (endPoint_injective G hbip h4 h6 v))

universe u

open scoped Classical in
/-- If `N < k³`, every bipartite graph of order at most `N` without four-
or six-cycles is `k`-degenerate, hence has at most `k n` edges. -/
theorem edge_bound_fixed_cube (N k : ℕ) (hcube : N < k^3) :
    ∀ m : ℕ, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = m → m ≤ N → H.IsBipartite →
      (cycleGraph 4).Free H → (cycleGraph 6).Free H →
      H.edgeFinset.card ≤ k * m := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ H hm hN hbip h4 h6
    by_cases hm0 : m = 0
    · have he := H.card_edgeFinset_le_card_choose_two
      rw [hm, hm0] at he
      simpa [hm0] using he
    · have hnonempty : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      let : Nonempty W := hnonempty
      have hlow : ∃ v, H.degree v ≤ k := by
        by_contra hn
        have hdeg : ∀ v, k + 1 ≤ H.degree v := by
          intro v
          by_contra hv
          exact hn ⟨v, by omega⟩
        have hmoore := moore_bound H hbip h4 h6 (k + 1) hdeg
        rw [hm] at hmoore
        have hk : k^3 ≤ (k + 1) * ((k + 1) - 1)^2 := by
          simp only [Nat.add_sub_cancel]
          nlinarith
        omega
      obtain ⟨v, hv⟩ := hlow
      let S : Set W := {v}ᶜ
      let H' : SimpleGraph S := H.induce S
      have hcard : Fintype.card S + 1 = m := by
        have hc : Fintype.card S + 1 = Fintype.card W := by
          change Fintype.card {w : W // w ≠ v} + 1 = Fintype.card W
          rw [← Fintype.card_option]
          exact Fintype.card_congr (Equiv.optionSubtypeNe v)
        omega
      let inc : H' →g H := ⟨Subtype.val, by intro x y hxy; exact hxy⟩
      have hcopy : H' ⊑ H := ⟨inc.toCopy Subtype.val_injective⟩
      have hbip' : H'.IsBipartite := SimpleGraph.Colorable.of_hom inc hbip
      have h4' : (cycleGraph 4).Free H' := fun h => h4 (h.trans hcopy)
      have h6' : (cycleGraph 6).Free H' := fun h => h6 (h.trans hcopy)
      have hsmall : Fintype.card S < m := by omega
      have he' := ih (Fintype.card S) hsmall S H' rfl (by omega) hbip' h4' h6'
      have hdel : H'.edgeFinset.card = H.edgeFinset.card - H.degree v := by
        dsimp [H', S]
        rw [H.card_edgeFinset_induce_compl_singleton, H.card_edgeFinset_deleteIncidenceSet]
      have hdeg_edge := H.degree_le_card_edgeFinset v
      calc
        H.edgeFinset.card = H'.edgeFinset.card + H.degree v := by omega
        _ ≤ k * Fintype.card S + k := Nat.add_le_add he' hv
        _ = k * m := by rw [← hcard, Nat.mul_add]; simp

open scoped Classical in
/-- Explicit natural-number girth-eight edge bound. -/
theorem edge_bound_nthRoot {W : Type u} [Fintype W] (H : SimpleGraph W)
    (hbip : H.IsBipartite) (h4 : (cycleGraph 4).Free H) (h6 : (cycleGraph 6).Free H) :
    H.edgeFinset.card ≤ Fintype.card W * (Nat.nthRoot 3 (Fintype.card W) + 1) := by
  classical
  have h := edge_bound_fixed_cube (Fintype.card W) (Nat.nthRoot 3 (Fintype.card W) + 1)
    (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (Fintype.card W))
    (Fintype.card W) W H rfl le_rfl hbip h4 h6
  simpa only [mul_comm] using h

end Erdos713SixVertexGirth
