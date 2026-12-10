import Submission.Trident.OpenEvents
import Submission.Trident.OpenBounds
import Submission.Trident.OpenPack
import Submission.Trident.OpenSample

/-! Conversion of an event-free independent sample into a clean layout, and the resulting
finite inequality for a graph avoiding a capped fan. -/
namespace Trident.OpenTriple
open SimpleGraph Finset Fintype
open scoped Classical
variable {V I : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}

lemma layout_of_avoids (f : I → Avail G k)
    (h1 : ∀ i, f i ∉ event1 G k)
    (h2 : ∀ i j, i ≠ j → (f i, f j) ∉ event2 G k)
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → (f i, f j, f l) ∉ event3 G k) :
    Layout G k (fun i => (f i).val) := by
  have pair {i j : I} (hij : i ≠ j) (a b : Fin 3) :
      loc (f i) a ≠ loc (f j) b ∧ ¬G.Adj (loc (f i) a) (loc (f j) b) ∧
        w G (loc (f i) a) (loc (f j) b) = k := by
    have hbasic : ¬(loc (f i) a = loc (f j) b ∨ G.Adj (loc (f i) a) (loc (f j) b) ∨
        (loc (f i) a, loc (f j) b) ∈ badPairs G k) := fun h => h2 i j hij
      (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨a,b,h⟩⟩)
    have hn : loc (f i) a ≠ loc (f j) b := fun h => hbasic (Or.inl h)
    refine ⟨hn,fun h => hbasic (Or.inr (Or.inl h)),by_contra fun h => ?_⟩
    exact hbasic (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,hn,h⟩)))
  have mixed2 {i j : I} (hij : i ≠ j) {a b c : Fin 3} (hab : a ≠ b) {l : V}
      (ha : G.Adj (loc (f i) a) l) (hb : G.Adj (loc (f i) b) l) (hc : G.Adj (loc (f j) c) l) : False :=
    h2 i j hij (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨a,b,c,hab,l,ha,hb,hc⟩⟩)
  refine ⟨fun z => good_avail (f z), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ e
    rcases eq_or_ne i j with rfl|hn
    · exact Prod.ext rfl ((good_avail (f i)).1 e)
    · exact ((pair hn a b).1 e).elim
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases eq_or_ne i j with rfl|hn
    · exact h1 i (mem_filter.mpr ⟨mem_univ _,a,b,h⟩)
    · exact (pair hn a b).2.1 h
  · rintro ⟨i,a⟩ ⟨j,b⟩ hn
    rcases eq_or_ne i j with rfl|hij
    · exact (good_avail (f i)).2.2.1 a b (fun h => hn (Prod.ext rfl h))
    · exact (pair hij a b).2.2
  · rintro ⟨i,a⟩ ⟨j,b⟩ ⟨z,c⟩ l hab hbc hac ha hb hc
    rcases eq_or_ne i j with rfl|hij
    · rcases eq_or_ne i z with rfl|hiz
      · exact ⟨rfl,rfl⟩
      · exact (mixed2 hiz (fun h => hab (Prod.ext rfl h)) ha hb hc).elim
    rcases eq_or_ne j z with rfl|hjz
    · exact (mixed2 hij.symm (fun h => hbc (Prod.ext rfl h)) hb hc ha).elim
    rcases eq_or_ne i z with rfl|hiz
    · exact (mixed2 hij (fun h => hac (Prod.ext rfl h)) ha hc hb).elim
    apply False.elim (h3 i j z hij hjz hiz ?_)
    exact mem_filter.mpr ⟨mem_univ _,a,b,c,(pair hij a b).2.2,l,ha,hb,hc⟩

lemma card_blocks_le (G : SimpleGraph V) (k D : ℕ) [DecidableRel G.Adj] (hD : ∀ v,G.degree v ≤ D) :
    (blocks G k).card ≤ card V * D^3 := by
  rw [card_eq_sum_card_fiberwise (s := blocks G k) (t := univ) (f := fun e => e.2 0)
    (fun _ _ => mem_univ _)]
  simpa using sum_le_sum (s := (univ : Finset V)) (fun x _ => count_marginal G k D hD x 0)

/-- The literal cubic counting bound, before passing to a sparse sequence. -/
theorem cubic_bound {r b p : ℕ} (T : Fan r b p) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k D : ℕ) (hk : 3 ≤ k) (hcap : T.Capped k) (hf : T.graph.Free G) (hD : ∀ v,G.degree v ≤ D) :
    let M := (blocks G k).card
    let n := card V
    let s := card (Fin p ⊕ T.Point)
    let B := (badPairs G k).card
    M^3 ≤ s * (9*k*n*D^2) * M^2 + s^2 * (9*(n+n*D+B)*D^6 + 27*M*k*D^4)*M +
      s^3 * (27*M^2*k*D^4) := by
  dsimp only
  by_cases hpos : 0 < (blocks G k).card
  · by_contra! hsmall
    have hlt : card (Fin p ⊕ T.Point)*(event1 G k).card*(blocks G k).card^2 +
        card (Fin p ⊕ T.Point)^2*(event2 G k).card*(blocks G k).card +
        card (Fin p ⊕ T.Point)^3*(event3 G k).card < (blocks G k).card^3 := by
      apply lt_of_le_of_lt _ hsmall
      gcongr
      · exact card_event1 G k D hD
      · exact card_event2 G k D hD
      · exact card_event3 G k D hD
    obtain ⟨f,h1,h2,h3⟩ := exists_sample_avoiding (I := Fin p ⊕ T.Point)
      (event1 G k) (event2 G k) (event3 G k) (by simpa only [Avail,Fintype.card_coe] using hpos) (by simpa only [Avail,card_coe] using hlt)
    exact hf (contains_of_layout T G hk hcap _ (layout_of_avoids f h1 h2 h3))
  · simp [Nat.eq_zero_of_not_pos hpos]
end Trident.OpenTriple
