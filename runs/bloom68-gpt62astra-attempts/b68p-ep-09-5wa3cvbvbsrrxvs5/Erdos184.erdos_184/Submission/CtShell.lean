import Submission.CtCost

/-! Physical shell payment and high-port counting. Neither isolates nor edges of the terminal
are thrown away in the shell step. -/
namespace EG.Ct
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (B D : Finset V)

abbrev emb (B : Finset V) : B ↪ V := Function.Embedding.subtype (· ∈ B)

def shell := G.between (↑B) (↑(D \ B))

theorem shell_pay (hBD : B ⊆ D) : q G ≤ 2*D.card + q (G \ shell G B D) := by
  classical
  let S := shell G B D
  let F := S.induce (D : Set V)
  have hsup : S.support ⊆ (D : Set V) := by
    rintro x ⟨y,_,ht⟩
    rcases ht with h | h
    · exact hBD h.1
    · exact (mem_sdiff.mp h.1).1
  have hcost : q S ≤ q F := by
    apply push (Hom.comap (emb D) S) (emb D).injective
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      have h : S.Adj x y := he
      exact ⟨s(⟨x,hsup h.mem_support_left⟩,⟨y,hsup h.mem_support_right⟩),h,rfl⟩
  have hbip := G.between_isBipartite (s := (B : Set V)) (t := (↑(D \ B) : Set V))
    (Set.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
  have hF : F.IsBipartite := hbip.of_hom (Hom.comap (emb D) S)
  have hc : Fintype.card (D : Set V) = D.card := Fintype.card_coe D
  simpa only [hc] using (q_split (G := G) (K := S) G.between_le).trans
    (Nat.add_le_add_right (hcost.trans (q_bip hF)) _)

theorem shell_internal : (G \ shell G B D).induce (B : Set V) = G.induce (B : Set V) := by
  ext a b
  simp [shell,between_adj,sdiff_adj]

/-- Exact external row after paying the shell. -/
theorem shell_row (hBD : B ⊆ D) (a : B) (y : V) :
    (y ∉ B ∧ (G \ shell G B D).Adj a y) ↔ (y ∉ D ∧ G.Adj a y) := by
  simp only [sdiff_adj,shell,between_adj,Finset.mem_coe,Finset.mem_sdiff, a.property, true_and,
    not_true_eq_false, and_false, false_and, or_false]
  constructor
  · rintro ⟨hn,h,hx⟩; exact ⟨fun hy => hx ⟨h,hy,hn⟩,h⟩
  · rintro ⟨hn,h⟩; exact ⟨fun hy => hn (hBD hy),h, fun hh => hn hh.2.1⟩

/-- All remaining external links, oriented by their (typed) terminal endpoint. -/
def links (F : SimpleGraph V) (B : Finset V) : Finset (B × V) :=
  univ.filter fun e => e.2 ∉ B ∧ F.Adj e.1 e.2

@[simp] theorem mem_links {F : SimpleGraph V} {B : Finset V} {a : B} {y : V} :
    (a,y) ∈ links F B ↔ y ∉ B ∧ F.Adj a y := by simp [links]

theorem shell_links (hBD : B ⊆ D) :
    ((links (G \ shell G B D) B).card : ℝ) = PacketCut.links G B (univ \ D) := by
  unfold PacketCut.links
  congr 1
  apply card_bij' (fun (e : B × V) _ => (e.1.val,e.2))
    (fun e h => (⟨e.1,(G.mem_interedges_iff.mp h).1⟩,e.2))
    (by rintro ⟨a,y⟩ he; obtain ⟨hy,h⟩ := (shell_row G B D hBD a y).mp (mem_links.mp he)
        exact G.mem_interedges_iff.mpr ⟨a.property,by simpa using hy,h⟩)
    (by intro e he; obtain ⟨ha,hy,h⟩ := G.mem_interedges_iff.mp he
        exact mem_links.mpr ((shell_row G B D hBD _ _).mpr ⟨(mem_sdiff.mp hy).2,h⟩))
    (by intros; rfl) (by intros; rfl)

def row (E : Finset (B × V)) (v : B) := E.filter (fun e => e.1 = v)

def ports (E : Finset (B × V)) (s : ℝ) := univ.filter (fun a => s/64 < ((row B E a).card : ℝ))

def low (E : Finset (B × V)) (P : Finset B) := E.filter fun e => e.1 ∉ P

theorem ports_bill (E : Finset (B × V)) (s : ℝ) :
    ((ports B E s).card : ℝ)*s ≤ 64 * E.card := by
  let P := ports B E s
  have h : ∑ v ∈ P, s/64 ≤ ∑ v ∈ P, ((row B E v).card : ℝ) := sum_le_sum fun v hv =>
    (mem_filter.mp hv).2.le
  have ht : (∑ v ∈ P, (row B E v).card) ≤ E.card := by
    rw [← card_biUnion (by intro i hi j hj hn; apply Finset.disjoint_left.mpr
                           intro e he he'; exact hn ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2))]
    exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)
  simp only [sum_const, nsmul_eq_mul] at h
  have hh : (∑ v ∈ P, ((row B E v).card : ℝ)) ≤ E.card := by exact_mod_cast ht
  change (P.card : ℝ)*s ≤ _
  linarith

theorem low_load (E : Finset (B × V)) {s : ℝ} (hs : 0 ≤ s) (a : B) :
    ((row B (low B E (ports B E s)) a).card : ℝ) ≤ s/64 := by
  by_cases ha : a ∈ ports B E s
  · have emp : row B (low B E (ports B E s)) a = ∅ := eq_empty_iff_forall_notMem.mpr
      fun e he => (mem_filter.mp (mem_filter.mp he).1).2 ((mem_filter.mp he).2 ▸ ha)
    rw [emp,card_empty,Nat.cast_zero]; positivity
  · have hr : row B (low B E (ports B E s)) a ⊆ row B E a := filter_subset_filter _ (filter_subset ..)
    exact le_trans (by exact_mod_cast card_le_card hr) (not_lt.mp (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)))

/-- All-cut density expressed on the actual subtype on which the router runs. -/
theorem expands_induce {u : ℝ} (hu : 0 ≤ u) (hd : PacketCut.CutDense G u B) :
    Expands (G.induce (B : Set V)) ((B.card : ℝ)*u/2) := by
  classical
  intro T hT hh
  have eq : (univ : Finset B).map (emb B) = B := by ext; simp [emb]
  have sub : T.map (emb B) ⊆ B := fun x hx => by obtain ⟨v,_,rfl⟩ := mem_map.mp hx; exact v.property
  have h := PacketCut.CutDense.expands G hd hu hT.map sub (by simpa using hh)
  rw [card_map,mul_comm u] at h
  have H : B \ T.map (emb B) = (univ \ T).map (emb B) := by rw [Finset.map_sdiff,eq]
  rw [H] at h
  convert h using 1
  simp only [PacketCut.links, interedges_def, natCast_card_filter, sum_product, sum_map]
  congr! 4

end
end EG.Ct
