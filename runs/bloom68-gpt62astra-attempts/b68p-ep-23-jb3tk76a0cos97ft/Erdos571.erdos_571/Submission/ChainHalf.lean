import Submission.DensifyPowers

/-!
# The endpoint `P/B=1/2`, including exact counts for unreduced pairs

The template is `K_{2,P}` rooted on its two-vertex part. Its clean power is
`K_{2,tP}`. The elementary forcing calculation counts the two-edge walks from
one vertex to a *different* vertex; it needs no heavy-path theorem.
-/
namespace E571.Chain.Half
open Finset Fintype SimpleGraph Erdos571Clean

abbrev G (P : ℕ) := completeBipartiteGraph (Fin 2) (Fin P)
def roots (P : ℕ) : Finset (Fin 2 ⊕ Fin P) := univ.disjSum ∅

@[simp] theorem roots_card (P : ℕ) : (roots P).card = 2 := by simp [roots]
@[simp] theorem free_count (P : ℕ) : Fintype.card {v // v ∉ roots P} = P := by
  rw [Fintype.card_subtype_compl (· ∈ roots P), Fintype.card_coe]; simp

open scoped Classical in
theorem edge_count (P : ℕ) : (G P).edgeFinset.card = 2*P := by
  have h := encard_edgeSet_completeBipartiteGraph (W₁ := Fin 2) (W₂ := Fin P)
  simpa only [Set.encard_eq_coe_toFinset_card,Set.toFinset_card,ENat.card_eq_coe_fintype_card,
    Fintype.card_fin,← Nat.cast_mul, Nat.cast_inj,card_edgeSet] using h

theorem eligible {P : ℕ} (hp : 0 < P) : Densify.Eligible P (2*P) (G P) (roots P) := by
  let z : Fin P := ⟨0,hp⟩
  constructor
  · refine (connected_iff_exists_forall_reachable _).mpr ⟨Sum.inl 0,?_⟩
    rintro (i|j)
    · exact (Adj.reachable (G := G P) (u := .inl 0) (v := .inr z) (by simp [G])).trans
        (Adj.reachable (G := G P) (u := .inr z) (v := .inl i) (by simp [G]))
    · exact Adj.reachable (G := G P) (u := .inl 0) (v := .inr j) (by simp [G])
  · apply Densify.Proper.bipartite (c := Sum.isLeft)
    rintro (i|j) (i'|j') h <;> simp_all [G,completeBipartiteGraph]
  · rintro (i|j) hi (i'|j') hi' <;> simp_all [roots,G,completeBipartiteGraph]
  · exact ⟨.inl 0,by simp [roots]⟩
  · intro he; have : Sum.inr z ∈ roots P := he ▸ mem_univ _; simp [roots] at this
  · simp
  · exact edge_count P

/-- No relabelling of the clean power is needed: the parts are literally
`R` and `Fin t × Rᶜ`. -/
theorem power_eq (P t : ℕ) : cleanPower (G P) (roots P) t =
    completeBipartiteGraph ↥(roots P) (Fin t × {v // v ∉ roots P}) := by
  classical
  have cross (x : ↥(roots P)) (y : {v // v ∉ roots P}) : (G P).Adj x.val y.val := by
    rcases x with ⟨i|j,hx⟩
    · rcases y with ⟨u|v,hy⟩
      · exact (hy (by simp [roots])).elim
      · simp [G]
    · simp [roots] at hx
  ext x y
  constructor
  · rintro ⟨i,v,w,ha,rfl,rfl⟩; cases v <;> cases w <;> simp_all [roots,rootSlice,G,completeBipartiteGraph]
  · cases x with
    | inl x =>
      cases y with
      | inl y => intro hh; simp at hh
      | inr p =>
        intro _; refine ⟨p.1,x.val,p.2.val,?_,by simp [rootSlice,x.property],by simp [rootSlice,p.2.property]⟩
        exact cross x p.2
    | inr p =>
      cases y with
      | inr q => intro hh; simp at hh
      | inl y =>
        intro _; refine ⟨p.1,p.2.val,y.val,?_,by simp [rootSlice,p.2.property],by simp [rootSlice,y.property]⟩
        exact (cross y p.2).symm

open scoped Classical in
/-- Fixed-centre two-path pigeonhole bound. -/
theorem contains {n d : ℕ} (hn : 0 < n) (H : Host n) (hd : ∀ v, d ≤ H.G.degree v)
    (A B : Type*) [Fintype A] [Fintype B] (ha : Fintype.card A = 2)
    (big : (Fintype.card B + 1)*n < d^2) : completeBipartiteGraph A B ⊑ H.G := by
  classical
  let x : Fin n := ⟨0,hn⟩
  let s := H.G.neighborFinset x
  let T := (univ : Finset (Fin n)).erase x
  by_contra hncopy
  have bound (z : Fin n) (hz : z ∈ T) : (s.bipartiteBelow H.G.Adj z).card ≤ Fintype.card B := by
    by_contra! he
    obtain ⟨U,hU,hu⟩ := exists_subset_card_eq he.le
    apply hncopy; apply completeBipartiteGraph_isContained_iff.mpr
    have hzx := (mem_erase.mp hz).1
    refine ⟨{x,z},U,by simp [ha,hzx.symm],hu,?_⟩
    intro a h₁ b h₂; obtain ⟨hb,hz'⟩ := (mem_filter.mp (hU h₂))
    rcases mem_insert.mp h₁ with rfl|hh
    · exact (H.G.mem_neighborFinset _ _).mp hb
    · exact (mem_singleton.mp hh) ▸ hz'.symm
  have low (v : Fin n) (hv : v ∈ s) : d-1 ≤ (T.bipartiteAbove H.G.Adj v).card := by
    have mem : x ∈ H.G.neighborFinset v := (H.G.mem_neighborFinset _ _).mpr ((H.G.mem_neighborFinset _ _).mp hv).symm
    have he : T.bipartiteAbove H.G.Adj v = (H.G.neighborFinset v).erase x := by
      ext; simp [T]
    rw [he,card_erase_of_mem mem,card_neighborFinset_eq_degree]; have := hd v; omega
  have hh := card_nsmul_le_card_nsmul (s := s) (t := T) (m := (d-1 : ℕ)) (n := Fintype.card B) H.G.Adj low bound
  simp only [s,T,card_neighborFinset_eq_degree,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin,smul_eq_mul] at hh
  have hdn := (hd x).trans_lt (H.G.degree_lt_card_verts x)
  rw [Fintype.card_fin] at hdn
  have h₁ := Nat.mul_le_mul_right (d-1) (hd x)
  have h₂ := Nat.mul_le_mul_right (Fintype.card B) (Nat.sub_le n 1)
  cases d with
  | zero => simp at big
  | succ d =>
    have chain := h₁.trans (hh.trans h₂)
    simp only [Nat.add_sub_cancel] at chain
    nlinarith only [chain,hdn,big]

/-- Finite forcing bound in the same interface as the sparse-chain induction. -/
theorem forces {P : ℕ} (hp : 0 < P) (t : ℕ) :
    Forces P (2*P) (fun H => cleanPower (G P) (roots P) t ⊑ H.G) := by
  intro K; refine ⟨(t*P+1)^P,?_⟩
  intro n d H hn hr big
  rw [← Nat.mul_pow, Nat.pow_mul, Nat.pow_lt_pow_iff_left hp.ne'] at big
  rw [power_eq]; apply contains hn H (fun v => (hr v).1) _ _ (by simp [Fintype.card_coe])
  simpa using big

end E571.Chain.Half
