import Submission.HereditaryCount713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Realizing a robust tie on a strong spine
Every vertex below is a physical vertex of the original graph, including both
orientations of every page. No assumption about a bipartition is made.
-/
namespace Erdos713.Hereditary
open Finset SimpleGraph OneSide
open scoped Classical
noncomputable section
variable {V : Type*}

/-- Turn repeated clean walks into disjoint, simple pages. Including the spine
ends in `U` excludes the degenerate walks. The two internals differ by looplessness. -/
theorem pack_pages (I : Type*) [Fintype I] {G : SimpleGraph V} {k : ℕ} {x w : V}
    (hc : Clean G k x w) (U : Finset V) (hb : U.card + 2*Fintype.card I ≤ k) :
    ∃ e : I × Bool ↪ V, (∀ p, e p ∉ U) ∧
      ∀ i, G.Adj x (e (i,false)) ∧ G.Adj (e (i,false)) (e (i,true)) ∧ G.Adj (e (i,true)) w := by
  let Good (f : I → Bool → V) (i : I) := G.Adj x (f i false) ∧ G.Adj (f i false) (f i true) ∧ G.Adj (f i true) w
  have aux (S : Finset I) (A : Finset V) (hb' : A.card + 2*S.card ≤ k) :
      ∃ f : I → Bool → V, (∀ i ∈ S, Good f i ∧ ∀ b, f i b ∉ A) ∧
        ∀ i ∈ S, ∀ j ∈ S, ∀ b c, f i b = f j c → i = j ∧ b = c := by
    induction S using Finset.induction_on generalizing A with
    | empty => exact ⟨fun _ _ => x,by simp⟩
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi] at hb'
      obtain ⟨a,b,ha,hb,hxa,hab,hbw⟩ := hc A (by omega)
      let A' := insert a (insert b A)
      have hc' : A'.card + 2*S.card ≤ k := by
        have := card_insert_le b A; have := card_insert_le a (insert b A); dsimp [A']; omega
      obtain ⟨f,good,inj⟩ := ih A' hc'
      let g : Bool → V := fun c => if c then b else a
      have ginj : Function.Injective g := by rintro (_|_) (_|_) he <;> simp_all [g,hab.ne,hab.ne']
      have gin (c : Bool) : g c ∈ A' := by cases c <;> simp [g,A']
      have gout (c : Bool) : g c ∉ A := by cases c <;> simp [g,ha,hb]
      let f' := Function.update f i g
      have eqi : f' i = g := Function.update_self ..
      have eqS {j : I} (hj : j ∈ S) : f' j = f j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      refine ⟨f',?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · exact ⟨by simpa [Good,eqi,g] using And.intro hxa (And.intro hab hbw), by simpa [eqi] using gout⟩
        · obtain ⟨hg,ho⟩ := good j hj
          exact ⟨by simpa only [Good,eqS hj] using hg, fun c hmem => ho c (by simp [A',← eqS hj,hmem])⟩
      · intro j hj j' hj' b c he
        rcases mem_insert.mp hj with e1|hs1 <;> rcases mem_insert.mp hj' with e2|hs2
        · subst j; subst j'; rw [eqi] at he; exact ⟨rfl,ginj he⟩
        · subst j; rw [eqi,eqS hs2] at he; exact ((good j' hs2).2 c (he ▸ gin b)).elim
        · subst j'; rw [eqS hs1,eqi] at he; exact ((good j hs1).2 b (he ▸ gin c)).elim
        · rw [eqS hs1,eqS hs2] at he; exact inj j hs1 j' hs2 b c he
  obtain ⟨f,hg,hi⟩ := aux univ U (by simpa using hb)
  let e : I × Bool ↪ V := ⟨fun p => f p.1 p.2, fun p q he => Prod.ext (hi _ (mem_univ _) _ (mem_univ _) _ _ he).1 (hi _ (mem_univ _) _ (mem_univ _) _ _ he).2⟩
  exact ⟨e,fun p => (hg p.1 (mem_univ _)).2 p.2,fun i => (hg i (mem_univ _)).1⟩

private def loc : TieRole → Fin 4 ⊕ Page × Bool
  | none => .inl 0
  | some .x => .inl 1
  | some .y => .inl 2
  | some .w => .inl 3
  | some (.a i) => .inr (i,false)
  | some (.b i) => .inr (i,true)
private theorem loc_inj : Function.Injective loc := by decide

/-- `4000` is deliberately generous compared with the `3000`-vertex robust
blacklist. Every rich codegree, line-row count, and spine port uses the same
threshold. The ambient `G` need not be finite. -/
theorem robust_row {G : SimpleGraph V} {s R : Finset V} {h z : V}
    (hR : R ⊆ rich (strong G 4000) s 4000 h)
    (hz : 4000 < (nb (strong G 4000) R z).card)
    (hd : ∀ x ∈ s, 4000 ≤ (nb (strong G 4000) s x).card) : Robust G h z := by
  intro U hU; let J := strong G 4000
  obtain ⟨u,hu,huo⟩ := exists_mem_notMem_of_card_lt_card (hU.trans_lt (by dsimp only [J]; omega : 3000 < (nb J R z).card))
  obtain ⟨huR,hzu⟩ := mem_nb.mp hu
  obtain ⟨_,hcode⟩ := mem_rich.mp (hR huR)
  let A := insert u U
  have cA : A.card ≤ 3001 := (card_insert_le _ _).trans (by omega)
  obtain ⟨x,hx,hxo⟩ := exists_mem_notMem_of_card_lt_card (cA.trans_lt (by dsimp only [J]; omega : 3001 < (cmn J s h u).card))
  let B := insert x A
  have cB : B.card ≤ 3002 := (card_insert_le _ _).trans (by omega)
  obtain ⟨y,hy,hyo⟩ := exists_mem_notMem_of_card_lt_card (cB.trans_lt (by dsimp only [J]; omega : 3002 < (cmn J s h u).card))
  obtain ⟨⟨hxs,hhx⟩,hux⟩ := mem_cmn.mp hx
  obtain ⟨⟨_,hhy⟩,huy⟩ := mem_cmn.mp hy
  let D := insert y B
  have cD : D.card ≤ 3003 := (card_insert_le _ _).trans (by omega)
  obtain ⟨w,hw,hwo⟩ := exists_mem_notMem_of_card_lt_card (cD.trans_lt (by dsimp only [J]; have := hd x hxs; omega : 3003 < (nb J s x).card))
  obtain ⟨_,hxw⟩ := mem_nb.mp hw
  let E := insert w D
  have cE : E.card ≤ 3004 := (card_insert_le _ _).trans (by omega)
  have hp8 : Fintype.card Page = 8 := by decide
  have pages := pack_pages Page hxw.2 E (by omega)
  obtain ⟨e,avoid,page⟩ := pages
  let t : Fin 4 → V := ![u,x,y,w]
  have tinj : Function.Injective t := by
    intro i j he
    simp only [A,B,D,mem_insert,not_or] at hxo hyo hwo
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have tin (i : Fin 4) : t i ∈ E := by fin_cases i <;> simp [t,E,D,B,A]
  have tout (i : Fin 4) : t i ∉ U := by
    simp only [A,B,D,mem_insert,not_or] at hxo hyo hwo
    fin_cases i <;> simp_all [t]
  let place := Sum.elim t e
  have pinj : Function.Injective place := by
    rintro (i|p) (j|q) he
    · exact congrArg Sum.inl (tinj he)
    · change t i = e q at he; exact (avoid q (he ▸ tin i)).elim
    · change e p = t j at he; exact (avoid p (he.symm ▸ tin j)).elim
    · exact congrArg Sum.inr (e.injective he)
  let emb : TieRole ↪ V := ⟨place ∘ loc,pinj.comp loc_inj⟩
  refine ⟨emb,⟨hzu.1.symm,hhx.1,hhy.1,hux.1,huy.1,?_⟩,?_⟩
  · rintro (_|_|_|i|i) (_|_|_|j|j) h <;> try exact False.elim h
    · exact hxw.1
    · exact (page j).1
    · obtain rfl := h; exact (page i).2.1
    · exact (page i).2.2
  · intro a; change place (loc a) ∉ U
    cases loc a with
    | inl i => exact tout i
    | inr p => intro hp; change e p ∈ U at hp; exact avoid p (by simp [E,D,B,A,hp])

end
end Erdos713.Hereditary
