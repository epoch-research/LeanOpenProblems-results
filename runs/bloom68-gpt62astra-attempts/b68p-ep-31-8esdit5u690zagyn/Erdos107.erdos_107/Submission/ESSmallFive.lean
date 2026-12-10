import Submission.ESSmallModel
import Submission.ESSmallReflect
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! # The nine-label rooted signotope theorem

A counterexample restricted to five *non-root* labels must have one of just
35 ten-bit words: its packets are legal, none is all positive (it would give
a pentagon with the root), and they are not all convex. The first Boolean
check verifies this small domain, without trusting an order-type database.

The second check splits on the word on labels `2,3,4,5,6`. In each branch,
two to eight common-literal propagation steps give a conflict.
The checker and both computations use only kernel reduction.
-/

namespace ES107Small
namespace Five
open Reflection

private abbrev G (a b c d : Bool) := a = b ∧ c = d
private abbrev Good {N} (s : Table N) (i j k l) := G (s i j k) (s i j l) (s i k l) (s j k l)
private abbrev Pent {N} (s : Table N) := ∃ S : Finset (Fin N), S.card = 5 ∧ GoodOn s S

/-- The five good packets on an increasing five-tuple give the required witness. -/
private lemma pent {N} {s : Table N} {a b c d e : Fin N} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (h₀ : Good s a b c d) (h₁ : Good s a b c e)
    (h₂ : Good s a b d e) (h₃ : Good s a c d e) (h₄ : Good s b c d e) : Pent s := by
  let p : Fin 5 → Fin N := ![a,b,c,d,e]
  have asc : StrictMono p := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i <;> assumption)
  let f : Fin 5 ↪ Fin N := ⟨p, asc.injective⟩
  refine ⟨Finset.univ.map f, by simp, ?_⟩
  intro i hi j hj k hk l hl hij hjk hkl
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hi; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hk; obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hl
  replace hij := asc.lt_iff_lt.mp hij; replace hjk := asc.lt_iff_lt.mp hjk; replace hkl := asc.lt_iff_lt.mp hkl
  have cases4 : (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) ∨ (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 4) ∨
      (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 4) ∨ (i = 0 ∧ j = 2 ∧ k = 3 ∧ l = 4) ∨
      (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 4) := by omega
  rcases cases4 with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> assumption

private abbrev Legal (a b c d : Bool) := Packet a b c d ∧ ¬(a = true ∧ b = true ∧ c = true ∧ d = true)

private lemma legal {s : Table 9} (hs : Signotope s) (hr : Rooted s) (hn : ¬Pent s)
    {a b c d : Fin 9} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Legal (s a b c) (s a b d) (s a c d) (s b c d) := by
  refine ⟨hs a b c d hab hbc hcd, ?_⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  apply hn (pent ha hab hbc hcd _ _ _ _ _) <;>
    simp [Good, G, hr 0 _ _ rfl ha hab, hr 0 _ _ rfl ha (hab.trans hbc),
      hr 0 _ _ rfl ha (hab.trans (hbc.trans hcd)), hr 0 _ _ rfl (ha.trans hab) hbc,
      hr 0 _ _ rfl (ha.trans hab) (hbc.trans hcd), hr 0 _ _ rfl (ha.trans (hab.trans hbc)) hcd,
      h₁,h₂,h₃,h₄]

/-- Each entry gives a word (lexicographic triples, low bit first) and a short
list of five-label constraints to propagate. The indices are zero-based in
lexicographic order of five-subsets of `1,...,8`. The hints are untrusted:
`local_check` checks coverage and `closed` checks every refutation. -/
private def certificate : List (Nat × List Nat) :=
  [(1,[3,4]),(3,[5,8,54,55,7,50]),(11,[4,7,47,50]),
   (15,[11,50,49,1,29]),(31,[38,53,49,50]),(63,[16,50]),
   (64,[21,45,1,19,34]),(72,[47,10,39,38,55,28,41,19]),(74,[4,1]),
   (192,[50,48,41,54]),(200,[53,0,13]),(202,[50,0,13]),
   (218,[0,7,53,33,1]),(222,[7,3,53,2,55,50]),(254,[42,7,3,51]),
   (448,[26,45]),(456,[39,12,14]),(472,[54,55,12,45,15]),
   (504,[49,10,55,15,54,38]),(508,[50,1,0,30]),(512,[50,41]),
   (513,[51,42]),(515,[50,6,7]),(519,[55,6,54,41,9]),
   (551,[2,55,54,33,9,38]),(567,[50,10,26,0]),(768,[41,38,33,49]),
   (769,[0,45,16]),(801,[1,5,50,48,4,34]),(805,[7,5,6,54,33,50]),
   (821,[45,8,5,50]),(896,[42,17,0,24]),(928,[53,45,17,18,36,32]),
   (944,[23,36,10,22,55,18,44,41]),(948,[4,0])]

private def profiles := certificate.map Prod.fst

private def pack : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*pack bs

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 2048 in
private theorem local_check : ∀ a b c d e f g h i j : Bool,
    Legal a b d g → Legal a c e h → Legal b c f i → Legal d e f j → Legal g h i j →
    ¬(G a b d g ∧ G a c e h ∧ G b c f i ∧ G d e f j ∧ G g h i j) →
    pack [a,b,c,d,e,f,g,h,i,j] ∈ profiles := by
  unfold Legal G Packet
  decide +kernel

private def key (i j k : Fin 9) := 81*i.val + 9*j.val + k.val
private def val (s : Table 9) (x : Nat) := s (Fin.ofNat 9 (x/81)) (Fin.ofNat 9 (x/9)) (Fin.ofNat 9 x)

@[simp] private lemma val_key (s : Table 9) (i j k : Fin 9) : val s (key i j k) = s i j k := by
  unfold val key; congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> omega

private def keys (a b c d e : Fin 9) :=
  [key a b c,key a b d,key a b e,key a c d,key a c e,key a d e,key b c d,key b c e,key b d e,key c d e]

private lemma local_word {s : Table 9} (hs : Signotope s) (hr : Rooted s) (hn : ¬Pent s)
    {a b c d e : Fin 9} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    word (val s) (keys a b c d e) ∈ profiles := by
  have hc := local_check _ _ _ _ _ _ _ _ _ _
    (legal hs hr hn ha hab hbc hcd) (legal hs hr hn ha hab hbc (hcd.trans hde))
    (legal hs hr hn ha hab (hbc.trans hcd) hde) (legal hs hr hn ha (hab.trans hbc) hcd hde)
    (legal hs hr hn (ha.trans hab) hbc hcd hde)
    (fun ⟨h₀,h₁,h₂,h₃,h₄⟩ => hn (pent hab hbc hcd hde h₀ h₁ h₂ h₃ h₄))
  simpa only [keys, word, val_key, pack] using hc

/-- Irrelevant or ill-ordered tuples give the unconstrained row. -/
private def relation : List (Fin 9) → List Row
  | [a,b,c,d,e] => if 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e then
      profiles.map (scatter (keys a b c d e)) else [⟨0,0⟩]
  | _ => [⟨0,0⟩]

private lemma local_model {s : Table 9} (hs : Signotope s) (hr : Rooted s) (hn : ¬Pent s)
    (l : List (Fin 9)) : ∃ r ∈ relation l, Holds (val s) r := by
  unfold relation; split
  · split
    · rename_i a b c d e h
      rcases h with ⟨ha,hab,hbc,hcd,hde⟩
      exact ⟨_, List.mem_map_of_mem (local_word hs hr hn ha hab hbc hcd hde), holds_scatter ..⟩
    · exact ⟨⟨0,0⟩, by simp, by simp [Holds]⟩
  · exact ⟨⟨0,0⟩, by simp, by simp [Holds]⟩

private def layouts := (([1,2,3,4,5,6,7,8] : List (Fin 9)).sublistsLen 5).reverse
private def schedule (js : List Nat) := js.map fun i => relation (layouts.getD i [])
private def central := keys 2 3 4 5 6
private def seed : Row := ⟨2^729-1,2^729-1⟩

private def refuted (c : Nat × List Nat) := rejected seed (schedule c.2) (scatter central c.1)

set_option maxRecDepth 2048 in
private theorem closed : certificate.all refuted = true := by decide +kernel

end Five

/-- Nine labels suffice in the finite rooted signotope problem. -/
theorem forces_five_nine : ForcesPolygon 5 9 := by
  intro s hs hr
  by_contra hn
  have hword : Reflection.word (Five.val s) Five.central ∈ Five.profiles :=
    Five.local_word hs hr hn (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hword
  have hm : Reflection.Models (Five.val s) (Five.schedule c.2) := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
    exact Five.local_model hs hr hn _
  have hn' : Five.refuted c = false := Reflection.not_rejected hm Five.seed (he ▸ Reflection.holds_scatter ..)
  exact Bool.noConfusion (hn'.symm.trans (List.all_eq_true.mp Five.closed c hc))

end ES107Small
