import Submission.Compiler713.BareLift

/-! # A finite heavy-energy obstruction for every common robust hub pool
All counts are over ordinary undirected host labels, not tagged incidence
vertices. Inputs and conclusions are in `ℕ`; no asymptotic transfer and no
minimum-degree assumption. -/

open SimpleGraph Finset
namespace Compiler713

abbrev common {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) := G.neighborFinset x ∩ G.neighborFinset y

abbrev inSet {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (l : V) := P ∩ G.neighborFinset l

abbrev energy {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) := ∑ l : V, ((inSet G P l).card)^2

/-- Swapping the two coordinates of a flag count, with finset-filter normal form. -/
theorem sum_counts_flip {α β : Type*} (s : Finset α) (t : Finset β) (p : α → β → Prop)
    [DecidableRel p] : (∑ i∈s, (t.filter (p i)).card) = ∑ j∈t, (s.filter (fun i => p i j)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow p

private theorem finSelect {V : Type*} (s : Finset V) (k : ℕ) (hk : k ≤ s.card) :
    ∃ f : Fin k ↪ V, ∀ i, f i∈s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin k) (β:=s) (by simpa using hk)
  exact ⟨f.trans (Function.Embedding.subtype _), fun i => (f i).property⟩

namespace Bare

abbrev Job := Fin 3 ⊕ Fin 15

def portIndex : Port → Line × Fin 3
  | .abpA => (.abp,0)
  | .abpB => (.abp,1)
  | .abpP => (.abp,2)
  | .cdpC => (.cdp,0)
  | .cdpP => (.cdp,1)
  | .cdpD => (.cdp,2)
  | .acqA => (.acq,0)
  | .acqC => (.acq,1)
  | .acqQ => (.acq,2)
  | .bdqD => (.bdq,0)
  | .bdqQ => (.bdq,1)
  | .bdqB => (.bdq,2)
  | .adrD => (.adr,0)
  | .adrR => (.adr,1)
  | .adrA => (.adr,2)
  | .bcrB => (.bcr,0)
  | .bcrR => (.bcr,1)
  | .bcrC => (.bcr,2)
  | .pqP => (.pq,0)
  | .pqQ => (.pq,1)
  | .prP => (.pr,0)
  | .prR => (.pr,1)

private theorem idxinj : Function.Injective portIndex := by decide

private def coreTag : Slots → Point ⊕ (Line × Job)
  | .inl (.inl p) => .inl p
  | .inl (.inr z) => .inr ((portIndex z).1,.inl (portIndex z).2)
  | .inr (l,k) => .inr (l,.inr k)

private lemma taginj : Function.Injective coreTag := by
  rintro ((p|z)|⟨l,k⟩) ((q|w)|⟨m,j⟩) h <;> simp [coreTag] at h ⊢
  · exact h
  · exact idxinj (Prod.ext h.1 h.2)
  · exact h

variable {V : Type*}

/-- Universal line job: two designated ports on 15 distinct lines, plus an
extra port on the true line. Each job is identical and entirely private. -/
structure JobFlags (G : SimpleGraph V) (P : Finset V) (w : Job → V) : Prop where
  pts : ∀ i, w (.inl i) ∈ P
  adj : ∀ i j, i.val<2 ∨ j=0 → G.Adj (w (.inl i)) (w (.inr j))

/-- In an S-free graph each common hub pool has a bounded hitting set
for every universal line job. Hitting set size is independent of root degrees. -/
theorem job_cover (G : SimpleGraph V) (free : S.Free G) (π : Point ↪ V) (P : Finset V)
    (rob : ∀ p z, z∈P → Robust G 57 K₀ (π p) z) :
    ∃ Z : Finset V, Z.card≤151 ∧ ∀ w : Job → V, JobFlags G P w → Function.Injective w → ∃ k, w k∈Z := by
  classical
  by_contra! bad
  let C := (univ : Finset Point).image π
  have hC : C.card=7 := card_image_of_injective _ π.injective |>.trans (by decide)
  have hc : C.card + Fintype.card Line * Fintype.card Job ≤ 151 := by rw [hC]; decide
  obtain ⟨w,hw,hi,hZ⟩ := greedy_reservations (ι:=Line) C (fun _ => JobFlags G P)
    (fun _ Z h => by simpa [and_assoc] using bad Z (h.trans hc))
  let g := Sum.elim (π : Point → V) (Function.uncurry w)
  have hgi : Function.Injective g := by
    rintro (p|i) (q|j) h
    · exact congrArg Sum.inl (π.injective h)
    · change π p = w j.1 j.2 at h
      exact False.elim (hZ j.1 j.2 (h ▸ mem_image_of_mem _ (mem_univ p)))
    · change w i.1 i.2 = π q at h
      exact False.elim (hZ i.1 i.2 (h.symm ▸ mem_image_of_mem _ (mem_univ q)))
    · exact congrArg Sum.inr (hi h)
  apply free
  apply contains_of_core H G (g ∘ coreTag) (hgi.comp taginj)
  · intro z l k hk
    have idx : ∀ (z : Port) (l : Line) (k : Fin 15), LineFlag H z l k →
        (portIndex z).1=l ∧ ((portIndex z).2.val<2 ∨ k=0) := by unfold LineFlag; decide
    obtain ⟨he,hk⟩ := idx _ _ _ hk
    change G.Adj (w (portIndex z).1 (.inl (portIndex z).2)) (w l (.inr k))
    rw [he]; exact (hw l).adj _ _ hk
  · exact fun z => rob _ _ ((hw (portIndex z).1).pts _)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def triple {x y z : V} (hzx : z≠x) (hzy : z≠y) (hxy : x≠y) : Fin 3 ↪ V :=
  ⟨![x,y,z], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

private theorem job_at {P Z : Finset V} {x y l : V} (hl : l∉Z)
    (hx : x∈inSet G P l \ Z) (hy : y∈inSet G P l \ Z) (hxy : x≠y)
    (hN : Z.card+3≤(inSet G P l).card) (hco : Z.card+18≤(common G x y).card) :
    ∃ w : Job → V, JobFlags G P w ∧ Function.Injective w ∧ ∀ k, w k∉Z := by
  let N := inSet G P l
  let U := N \ Z
  have huu : 3 ≤ U.card := by have h := card_le_card_sdiff_add_card (s:=N) (t:=Z); change _ ≤ U.card+_ at h; change _ ≤ N.card at hN; omega
  have hzu : 0 < (U \ {x,y}).card := by
    have h := card_le_card_sdiff_add_card (s:=U) (t:={x,y})
    have hxycard : ({x,y}:Finset V).card ≤ 2 := by simp [hxy]
    omega
  obtain ⟨z,hz'⟩ := card_pos.mp hzu
  obtain ⟨hz,hne⟩ := mem_sdiff.mp hz'
  have hzx : z≠x := fun h => hne (by simp [h])
  have hzy : z≠y := fun h => hne (by simp [h])
  let p := triple hzx hzy hxy
  have hp (i : Fin 3) : p i ∈ U := by fin_cases i <;> first | exact hx | exact hy | exact hz
  have had (i : Fin 3) : G.Adj (p i) l := ((G.mem_neighborFinset l (p i)).mp
    (mem_inter.mp (mem_sdiff.mp (hp i)).1).2).symm
  let C := Z ∪ {l,z,x,y}
  let M := common G x y \ C
  have h4 : ({l,z,x,y}:Finset V).card ≤ 4 := by
    have h1 := card_insert_le x ({y}:Finset V)
    have h2 := card_insert_le z ({x,y}:Finset V)
    have h3 := card_insert_le l ({z,x,y}:Finset V)
    simp only [card_singleton] at h1; omega
  have hC : C.card ≤ Z.card+4 := (card_union_le ..).trans (Nat.add_le_add_left h4 _)
  have hM : 14 ≤ M.card := by
    have h := card_le_card_sdiff_add_card (s:=common G x y) (t:=C)
    change _ ≤ M.card+_ at h; omega
  obtain ⟨e,he⟩ := finSelect M 14 hM
  let a : Fin 15 → V := Fin.cases l e
  have ama (i : Fin 14) : e i ∉ C := (mem_sdiff.mp (he i)).2
  have hai : Function.Injective a := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · rename_i j; exact False.elim (ama j (by simp [C, ←show l=e j from h]))
    · rename_i i; exact False.elim (ama i (by simp [C, show e i=l from h]))
    · exact congrArg Fin.succ (e.injective h)
  have hdi (i : Fin 3) (k : Fin 15) : p i ≠ a k := by
    intro heq
    cases k using Fin.cases with
    | zero => exact (had i).ne heq
    | succ k =>
      apply ama k
      change p i=e k at heq
      rw [←heq]; fin_cases i
      · change x ∈ C; simp [C]
      · change y ∈ C; simp [C]
      · change z ∈ C; simp [C]
  use Sum.elim p a
  refine ⟨⟨fun i => (mem_inter.mp (mem_sdiff.mp (hp i)).1).1,?_⟩,?_,?_⟩
  · intro i j h
    cases j using Fin.cases with
    | zero => exact had i
    | succ j =>
      obtain ⟨h₁,h₂⟩ := mem_inter.mp (mem_sdiff.mp (he j)).1
      fin_cases i
      · exact (G.mem_neighborFinset x _).mp h₁
      · exact (G.mem_neighborFinset y _).mp h₂
      · simp at h
  · rintro (i|k) (j|q) he
    · exact congrArg Sum.inl (p.injective he)
    · exact (hdi i q he).elim
    · exact (hdi j k he.symm).elim
    · exact congrArg Sum.inr (hai he)
  · rintro (i|k)
    · exact (mem_sdiff.mp (hp i)).2
    · cases k using Fin.cases with
      | zero => exact hl
      | succ k => exact fun h => ama k (mem_union_left _ h)


/-- The finite common-hub obstruction, as a second-moment inequality.
The constant 320 is valid for the literal T=28 singleton; in particular
there is no ambient `+ n` loss for small or empty pools. -/
theorem energy_cap (free : S.Free G) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (π : Point ↪ V) (P : Finset V) (rob : ∀ p z, z∈P → Robust G 57 K₀ (π p) z) :
    energy G P ≤ 320 * P.card * (P.card+Δ) := by
  classical
  obtain ⟨Z,hZ,cover⟩ := job_cover G free π P rob
  let small := P.offDiag.filter (fun xy => (common G xy.1 xy.2).card ≤ 169)
  let both (i : V) (p : V × V) := G.Adj p.1 i ∧ G.Adj p.2 i
  let hit (l : V) := (small.filter (both l)).card
  have hs (l : V) : (inSet G P l).card^2 ≤
      305*(inSet G P l).card + hit l + (if l∈Z then P.card^2 else 0) := by
    let N := inSet G P l
    let U := N \ Z
    have hN : N.card ≤ P.card := card_le_card inter_subset_left
    by_cases hl : l∈Z
    · simp only [hl,ite_true]
      exact le_add_of_nonneg_of_le (Nat.zero_le _) (Nat.pow_le_pow_left hN 2)
    simp only [hl,ite_false,add_zero]
    by_cases rich : Z.card+3 ≤ N.card
    · have hf : U.offDiag ⊆ small.filter (both l) := by
        intro p hp
        obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
        obtain ⟨⟨hxP,hxA⟩,hxZ⟩ := And.imp_left mem_inter.mp (mem_sdiff.mp hx)
        obtain ⟨⟨hyP,hyA⟩,hyZ⟩ := And.imp_left mem_inter.mp (mem_sdiff.mp hy)
        have hlow : (common G p.1 p.2).card ≤ 169 := by
          by_contra! hhi
          obtain ⟨w,hp,hi,hw⟩ := job_at G hl hx hy hxy rich (by omega)
          obtain ⟨k,hk⟩ := cover w hp hi; exact hw k hk
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hxP,hyP,hxy⟩,hlow⟩,
          ((G.mem_neighborFinset _ _).mp hxA).symm,((G.mem_neighborFinset _ _).mp hyA).symm⟩
      have hq := card_le_card hf
      rw [offDiag_card] at hq
      have hxq : U.card * U.card ≤ hit l + U.card := Nat.sub_le_iff_le_add.mp hq
      have hU : U.card ≤ N.card := card_le_card sdiff_subset
      have hNU : N.card ≤ U.card+151 := (card_le_card_sdiff_add_card (s:=N) (t:=Z)).trans (Nat.add_le_add_left hZ _)
      change N.card^2 ≤ 305*N.card+hit l
      nlinarith [Nat.mul_le_mul_left N.card hNU,Nat.mul_le_mul_left U.card hNU]
    · change N.card^2 ≤ 305*N.card+hit l
      have hl : N.card ≤ 305 := by omega
      nlinarith [Nat.mul_le_mul_right N.card hl]
  have hlN (l : V) : inSet G P l = P.filter (fun p => G.Adj p l) := by
    ext p; simp [G.adj_comm l p]
  have hdeg : ∑ l, (inSet G P l).card ≤ P.card * Δ := by
    simp only [hlN]
    rw [sum_counts_flip (univ : Finset V) P (fun l p => G.Adj p l)]
    calc
      _ ≤ ∑ _p∈P, Δ := sum_le_sum (fun p _ => by
        have hF : univ.filter (G.Adj p) = G.neighborFinset p := by ext l; simp
        rw [hF, G.card_neighborFinset_eq_degree]; exact hΔ p)
      _ = _ := by simp
  have hsmall : small.card ≤ P.card^2 := by
    apply (card_filter_le ..).trans
    rw [offDiag_card, pow_two]; exact Nat.sub_le _ _
  have hhit : ∑ l, hit l ≤ P.card^2*169 := by
    change (∑ l, (small.filter (both l)).card) ≤ _
    rw [sum_counts_flip univ small both]
    calc
      _ ≤ ∑ _p∈small, 169 := sum_le_sum (fun p hp => by
        have he : univ.filter (fun l => both l p) = common G p.1 p.2 := by ext l; simp [both]
        rw [he]; exact (mem_filter.mp hp).2)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right 169 hsmall
  have hcost : (∑ l : V, if l∈Z then P.card^2 else 0) = Z.card*P.card^2 := by
    rw [←sum_filter]; simp
  have h := sum_le_sum (s:=univ) (fun l _ => hs l)
  simp only [sum_add_distrib,←mul_sum,hcost] at h
  change _ ≤ _ at h
  nlinarith [Nat.mul_le_mul_right (P.card^2) hZ]

end Bare
end Compiler713
