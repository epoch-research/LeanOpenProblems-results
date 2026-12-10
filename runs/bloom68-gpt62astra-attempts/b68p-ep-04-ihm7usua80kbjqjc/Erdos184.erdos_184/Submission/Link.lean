import Submission.LinkJoin
import Submission.LinkGreedy

/-! Edge-disjoint linking of terminal demands within their common router labels. -/

namespace EG
open SimpleGraph Finset Linking

open Classical in
/-- Greedily link all demands. A nontrivial join uses two fresh port edges and
a simple path in their common cluster; a trivial join uses the nil walk. -/
theorem link {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {W S : Finset V} {k : ℕ}
    (R : Routers G W S k) (hk : Scale k S.card) (hW : W.card ≤ 3*S.card)
    (a b : I → V) (ha : ∀ i, a i ∈ R.T) (hb : ∀ i, b i ∈ R.T)
    (hl : ∀ i, R.label (a i) = R.label (b i)) (hI : Fintype.card I ≤ k^1050)
    (hload : ∀ v, (Finset.univ.filter (fun i => a i = v ∨ b i = v)).card ≤ k^760) :
    Nonempty (Linked R a b) := by
  classical
  let C (i : I) := R.label (a i)
  have hC (i) : C i ∈ R.clusters := R.label_mem _ (ha i)
  have iso (i) : Disjoint (C i) R.T := R.isolated _ (hC i)
  have B := Linking.budget hk hW
  have next (i : I) (F : Finset (Sym2 V)) (hF : F.card ≤ k^1050*k^60)
      (hd : ∀ v ∈ R.T, Linking.inc F v ≤ k^760) :
      ∃ r : Route G R.T (C i) k (a i) (b i), Disjoint r.edges F := by
    by_cases he : a i = b i
    · rw [← he]
      exact ⟨Route.nil _, by simp [Route.nil, Route.edges]⟩
    · have hfan : k^930 ≤ degIn G (C i) (b i) := by
        simpa only [C, hl i] using R.fans _ (hb i)
      obtain ⟨p, q, htp, huq, hpt, hqu, m, hm, hc, hL⟩ :=
        connector B (card_le_card (R.inW _ (hC i))) (R.exp _ (hC i)) hF
          (R.fans _ (ha i)) hfan (hd _ (ha i)) (hd _ (hb i))
      exact Route.join (iso i) (ha i) (hb i) he htp huq hpt hqu hm hc hL
  obtain ⟨P⟩ := greedy iso hI hload next univ
  exact ⟨{ walk := fun i => (P.route i (mem_univ i)).walk
           insideCluster := fun i => (P.route i (mem_univ i)).insideCluster
           notTT := fun i => (P.route i (mem_univ i)).notTT
           disj := fun i j hij => P.disj i (mem_univ i) j (mem_univ j) hij }⟩

end EG
