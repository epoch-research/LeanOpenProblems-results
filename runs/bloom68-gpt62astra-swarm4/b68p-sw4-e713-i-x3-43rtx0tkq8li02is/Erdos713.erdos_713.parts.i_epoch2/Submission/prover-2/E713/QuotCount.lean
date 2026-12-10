import Submission.E713.PortStats

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section
namespace E713.Port.Quotient

variable {V : Type*} [Fintype V]

def bit (G : SimpleGraph V) (a b : V) : ℕ := if G.Adj a b then 1 else 0

def mass (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ T, bit G a b

def Full (G : SimpleGraph V) (S T : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ T, G.Adj a b

omit [Fintype V] in
theorem full_flip {G : SimpleGraph V} {S T : Finset V} (h : Full G S T) : Full G T S :=
  fun b hb a ha => (h a ha b hb).symm

def fullCount (G : SimpleGraph V) (K : Finset (Finset V)) : ℕ :=
  ∑ S ∈ K, ∑ T ∈ K, if Full G S T then 1 else 0

/-- Count a discordant pair of rows at a single tested vertex, in one orientation. -/
def diffBit (G : SimpleGraph V) (a a' b : V) : ℕ :=
  if G.Adj a b ∧ ¬ G.Adj a' b then 1 else 0

def osc (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ b ∈ T, ∑ a ∈ S, ∑ a' ∈ S, diffBit G a a' b

def error (G : SimpleGraph V) (K : Finset (Finset V)) : ℕ :=
  ∑ S ∈ K, ∑ a ∈ S, ∑ a' ∈ S, distN G a a'

def lost [DecidableEq V] (G : SimpleGraph V) (K : Finset (Finset V)) : ℕ :=
  ∑ a ∈ univ \ K.biUnion id, G.degree a

theorem degree_bit (G : SimpleGraph V) (a : V) : G.degree a = ∑ b, bit G a b := by
  have h : G.neighborFinset a = univ.filter (G.Adj a) := by ext; simp
  rw [← card_neighborFinset_eq_degree, h, card_filter]; rfl

omit [Fintype V] in
theorem mass_flip (G : SimpleGraph V) (S T : Finset V) : mass G S T = mass G T S := by
  unfold mass; rw [sum_comm]; simp_rw [bit, G.adj_comm]

theorem mass_univ (G : SimpleGraph V) (S : Finset V) : mass G S univ = ∑ a ∈ S, G.degree a := by
  simp only [mass, degree_bit]

omit [Fintype V] in
theorem mass_mono (G : SimpleGraph V) {S S' T T' : Finset V} (hs : S ⊆ S') (ht : T ⊆ T') :
    mass G S T ≤ mass G S' T' :=
  (sum_le_sum (fun _ _ => sum_le_sum_of_subset ht)).trans (sum_le_sum_of_subset hs)

omit [Fintype V] in
theorem mass_biUnion [DecidableEq V] (G : SimpleGraph V) (K : Finset (Finset V))
    (hd : (K : Set (Finset V)).PairwiseDisjoint id) :
    mass G (K.biUnion id) (K.biUnion id) = ∑ S ∈ K, ∑ T ∈ K, mass G S T := by
  have left (T : Finset V) : mass G (K.biUnion id) T = ∑ S ∈ K, mass G S T := sum_biUnion hd
  rw [left]; apply sum_congr rfl; intro S _
  rw [mass_flip, left]; apply sum_congr rfl; intro T _; exact mass_flip G T S

theorem mass_bounds [DecidableEq V] (G : SimpleGraph V) (K : Finset (Finset V)) :
    mass G (K.biUnion id) (K.biUnion id) ≤ Darts G ∧
    Darts G ≤ mass G (K.biUnion id) (K.biUnion id) + 2 * lost G K := by
  let P := K.biUnion id
  have hU : mass G univ univ = Darts G := mass_univ G _
  have hl : mass G (univ \ P) univ = lost G K := mass_univ G _
  have split (T : Finset V) : mass G (univ \ P) T + mass G P T = mass G univ T :=
    sum_sdiff (subset_univ _)
  have h₁ := split univ
  have h₂ := split P
  have h₃ : mass G (univ \ P) P ≤ mass G (univ \ P) univ := mass_mono _ Subset.rfl (subset_univ _)
  rw [hU, hl] at h₁
  rw [mass_flip G univ P] at h₂
  rw [hl] at h₃
  refine ⟨(mass_mono G (subset_univ _) (subset_univ _)).trans_eq hU, ?_⟩
  change Darts G ≤ mass G P P + _; omega

omit [Fintype V] in
private theorem osc_pos {G : SimpleGraph V} {S T : Finset V} {a a' b : V}
    (ha : a ∈ S) (ha' : a' ∈ S) (hb : b ∈ T) (h : G.Adj a b) (h' : ¬G.Adj a' b) :
    1 ≤ osc G S T := by
  calc 1 = diffBit G a a' b := by simp [diffBit, h, h']
    _ ≤ ∑ x ∈ S, diffBit G a x b := single_le_sum (f := fun x => diffBit G a x b) (fun _ _ => Nat.zero_le _) ha'
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, diffBit G x y b := single_le_sum (f := fun x => ∑ y ∈ S, diffBit G x y b) (fun _ _ => Nat.zero_le _) ha
    _ ≤ osc G S T := single_le_sum (f := fun z => ∑ x ∈ S, ∑ y ∈ S, diffBit G x y z) (fun _ _ => Nat.zero_le _) hb

omit [Fintype V] in
/-- A mixed block must change along a row or a column. This also works on the diagonal. -/
private theorem block_bounds (G : SimpleGraph V) {S T : Finset V}
    (hS : S.card = 4) (hT : T.card = 4) :
    16 * (if Full G S T then 1 else 0) ≤ mass G S T ∧
    mass G S T ≤ 16 * (if Full G S T then 1 else 0) + 16 * (osc G S T + osc G T S) := by
  by_cases hf : Full G S T
  · have he : mass G S T = 16 := by
      calc mass G S T = ∑ _a ∈ S, ∑ _b ∈ T, (1 : ℕ) :=
             sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => by simp [bit, hf a ha b hb]))
        _ = 16 := by simp [hS, hT]
    simp [hf, he]
  · simp only [hf, if_false, mul_zero, zero_le, true_and, zero_add]
    by_cases hab : ∃ a ∈ S, ∃ b ∈ T, G.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := hab
      change ¬∀ x ∈ S, ∀ y ∈ T, G.Adj x y at hf
      push Not at hf
      obtain ⟨x, hx, y, hy, hxy⟩ := hf
      have hosc : 1 ≤ osc G S T + osc G T S := by
        by_cases hxb : G.Adj x b
        · have hh := osc_pos hb hy hx hxb.symm (fun e => hxy e.symm)
          omega
        · have hh := osc_pos ha hx hb hab hxb
          omega
      have hm : mass G S T ≤ 16 := by
        calc mass G S T ≤ ∑ _a ∈ S, ∑ _b ∈ T, (1 : ℕ) :=
               sum_le_sum (fun a _ => sum_le_sum (fun b _ => by unfold bit; split <;> decide))
          _ = 16 := by simp [hS, hT]
      omega
    · have he : mass G S T = 0 := by
        apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
        simp [bit, show ¬ G.Adj a b from fun e => hab ⟨a, ha, b, hb, e⟩]
      rw [he]; exact Nat.zero_le _

private theorem sum_diffBit (G : SimpleGraph V) (a a' : V) :
    ∑ b, diffBit G a a' b = (G.neighborFinset a \ G.neighborFinset a').card := by
  have he : G.neighborFinset a \ G.neighborFinset a' =
      univ.filter (fun b => G.Adj a b ∧ ¬ G.Adj a' b) := by ext; simp
  rw [he, card_filter]; rfl

private theorem osc_bound (G : SimpleGraph V) (K : Finset (Finset V))
    (hd : (K : Set (Finset V)).PairwiseDisjoint id) :
    ∑ S ∈ K, ∑ T ∈ K, (osc G S T + osc G T S) ≤ error G K := by
  let d (a a' : V) := (G.neighborFinset a \ G.neighborFinset a').card
  have bound (S : Finset V) : ∑ T ∈ K, osc G S T ≤ ∑ a ∈ S, ∑ a' ∈ S, d a a' := by
    have hun : osc G S univ = ∑ a ∈ S, ∑ a' ∈ S, d a a' := by
      unfold osc; rw [sum_comm]; apply sum_congr rfl; intro a _
      rw [sum_comm]; exact sum_congr rfl (fun a' _ => sum_diffBit G a a')
    rw [← hun]; exact (sum_biUnion hd).symm.le.trans (sum_le_sum_of_subset (subset_univ _))
  have bd := sum_le_sum (s := K) (fun S _ => bound S)
  have he (S : Finset V) : ∑ a ∈ S, ∑ a' ∈ S, distN G a a' =
      (∑ a ∈ S, ∑ a' ∈ S, d a a') + ∑ a ∈ S, ∑ a' ∈ S, d a a' := by
    simp only [distN, sum_add_distrib, d]; congr 1; exact sum_comm
  simp only [sum_add_distrib, error, he]
  rw [sum_comm (f := fun S T => osc G T S)]
  exact add_le_add bd bd

/-- Compare all fine darts with sixteen times the number of directed full blocks. -/
theorem full_mass [DecidableEq V] (G : SimpleGraph V) (K : Finset (Finset V))
    (h4 : ∀ S ∈ K, S.card = 4) (hd : (K : Set (Finset V)).PairwiseDisjoint id) :
    16 * fullCount G K ≤ Darts G ∧
    Darts G ≤ 16 * fullCount G K + 16 * error G K + 2 * lost G K := by
  let P := K.biUnion id
  have hlo : 16 * fullCount G K ≤ mass G P P := by
    rw [mass_biUnion G K hd]; simp only [fullCount, mul_sum]
    exact sum_le_sum (fun S hS => sum_le_sum (fun T hT => (block_bounds G (h4 S hS) (h4 T hT)).1))
  have hhi : mass G P P ≤ 16 * fullCount G K +
      16 * (∑ S ∈ K, ∑ T ∈ K, (osc G S T + osc G T S)) := by
    rw [mass_biUnion G K hd]; simp only [fullCount, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun S hS => sum_le_sum (fun T hT => (block_bounds G (h4 S hS) (h4 T hT)).2))
  obtain ⟨h₁,h₂⟩ := mass_bounds G K
  have he := osc_bound G K hd
  change Darts G ≤ mass G P P + _ at h₂
  exact ⟨hlo.trans h₁, by omega⟩

end E713.Port.Quotient
