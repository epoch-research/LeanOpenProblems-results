import Submission.Reduction

/-! # An anchor reduction to intersecting families -/
namespace Erdos20
open Set
variable {α : Type} {F : Set (Set α)} {n k r : ℕ}

def Meets (F : Set (Set α)) := ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty

theorem popular_anchor (h : Avoids F n k) (hn : 0 < n) (hf : 0 < F.ncard) :
    ∃ A ∈ F, F.ncard ≤ k * {B ∈ F | (A ∩ B).Nonempty}.ncard := by
  classical
  by_contra! he
  have aux (i : ℕ) (hi : i ≤ k) : ∃ S ⊆ F, S.ncard = i ∧ IsSunflowerWithKernel S ∅ := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, ncard_empty _, isSunflowerWithKernel_empty _⟩
    | succ i ih =>
      obtain ⟨S, hs, hc, hd⟩ := ih (by omega)
      have sf := h.finite.subset hs
      let g := fun A : Set α => {B ∈ F | (A ∩ B).Nonempty}
      have hu : ¬ F ⊆ ⋃ A ∈ S, g A := by
        intro hu
        have hle := ncard_le_ncard hu (sf.biUnion (fun _ _ => h.finite.subset fun _ ha => ha.1))
        have he' := hle.trans (sf.ncard_biUnion_le g)
        rw [finsum_mem_eq_finite_toFinset_sum _ sf] at he'
        have hl : k * F.ncard ≤ i * (F.ncard - 1) := by
          refine (Nat.mul_le_mul_left k he').trans ?_
          rw [Finset.mul_sum, ← hc, ncard_eq_toFinset_card S sf, ← smul_eq_mul,
            ← Finset.sum_const]
          exact Finset.sum_le_sum fun A ha => Nat.le_sub_one_of_lt (he A (hs (sf.mem_toFinset.1 ha)))
        have := Nat.mul_le_mul_right (F.ncard - 1) (show i ≤ k by omega)
        exact (Nat.mul_lt_mul_of_pos_left (show F.ncard - 1 < F.ncard by omega)
          (show 0 < k by omega)).not_ge (hl.trans this)
      obtain ⟨B, hb, ho⟩ := not_subset.1 hu
      have hj (A : Set α) (ha : A ∈ S) : A ∩ B = ∅ := by
        exact not_nonempty_iff_eq_empty.1 fun he => ho (mem_biUnion ha (show B ∈ g A from ⟨hb, he⟩))
      have hb' : B ∉ S := by
        intro hbs
        have e : B = ∅ := by simpa using hj B hbs
        have sz := h.rank_eq B hb
        rw [e, ncard_empty] at sz
        omega
      refine ⟨insert B S, insert_subset hb hs, ?_, ?_⟩
      · rw [ncard_insert_of_notMem hb' sf, hc]
      · intro X hx Y hy hne
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (hne rfl).elim
        · rw [inter_comm]; exact hj _ hy
        · exact hj _ hx
        · exact hd hx hy hne
  obtain ⟨S, hs, hc, hd⟩ := aux k le_rfl
  exact h.free ⟨S, hs, hc, ∅, hd⟩

private theorem cardSet (S : Set α) [Fintype S] : Fintype.card S = S.ncard := by
  rw [← Set.ncard_coe S, ncard_univ, Nat.card_eq_fintype_card]

variable {d : ℕ}
private def box (G : Fin d → Set (Set α)) := {x : Fin d → Set α | ∀ i, x i ∈ G i}

private theorem box_card (G : Fin d → Set (Set α)) (hg : ∀ i, (G i).Finite) :
    (box G).ncard = ∏ i, (G i).ncard := by
  classical
  let : ∀ i, Fintype (G i) := fun i => (hg i).fintype
  let : Fintype (box G) := (Set.Finite.pi' hg).fintype
  let e : ↥(box G) ≃ (∀ i, ↥(G i)) :=
    ⟨fun f i => ⟨f.val i, f.property i⟩, fun f => ⟨fun i => (f i).val, fun i => (f i).property⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [← cardSet, Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl (fun i _ => cardSet _)

private def enc (x : Fin d → Set α) : Set (Fin d × α) := {p | p.2 ∈ x p.1}
private def dec (i : Fin d) (B : Set (Fin d × α)) : Set α := {a | (i,a) ∈ B}

private theorem enc_inj : Function.Injective (enc (d := d) (α := α)) := by
  intro x y he
  funext i
  exact congrArg (dec i) he

private theorem slices (B : Set (Fin d × α)) (hb : ∀ i, (dec i B).Finite) :
    B.Finite ∧ B.ncard = ∑ i, (dec i B).ncard := by
  classical
  let u := fun i => (Prod.mk i) '' (dec i B)
  have hu (i) : (u i).Finite := (hb i).image _
  have he : B = ⋃ i, u i := by
    ext ⟨i,a⟩
    simp [u,dec]
  have hd : Pairwise (Function.onFun Disjoint u) := by
    intro i j hij
    apply Set.disjoint_left.2
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact hij (congrArg Prod.fst h.symm)
  refine ⟨he.symm ▸ Set.finite_iUnion hu, ?_⟩
  conv => lhs; rw [he, ncard_iUnion_of_finite hu hd, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem pow_ineq (m : ℕ) (hm : 0 < m) : 2 * (m - 1) ^ m ≤ m ^ m := by
  have aux (i : ℕ) : ((m - 1) + i) * (m - 1) ^ i ≤ m ^ i * (m - 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ m * ((m - 1 + i) * (m - 1) ^ i) := by
          have hl : (m - 1 + (i+1)) * (m - 1) ≤ m * (m - 1 + i) := by
            have hh : m = m - 1 + 1 := by omega
            conv => rhs; lhs; rw [hh]
            nlinarith
          nlinarith [Nat.mul_le_mul_right ((m - 1)^i) hl]
        _ ≤ _ := by nlinarith [Nat.mul_le_mul_left m ih]
  by_cases hh : m = 1
  · simp [hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m - 1 by omega)
  nlinarith [aux m, Nat.mul_le_mul_right ((m - 1)^m) (show 2 * (m - 1) ≤ m - 1 + m by omega)]

/-- Every nonempty spread counterexample of positive rank yields an intersecting one. -/
theorem anchor_product (h : Avoids F n k) (hn : 0 < n) (hf : 0 < F.ncard)
    (hk : 2 ≤ k) (hr : Spread (2 * k * r) F) :
    ∃ (β : Type) (G : Set (Set β)) (m : ℕ),
      0 < m ∧ 0 < G.ncard ∧ Avoids G m k ∧ Meets G ∧ Spread r G := by
  classical
  obtain ⟨A, ha, hA⟩ := popular_anchor h hn hf
  let U := {B ∈ F | (A ∩ B).Nonempty}
  have hu : U.Finite := h.finite.subset fun _ hb => hb.1
  have haU : A ∈ U := ⟨ha, by rw [inter_self]; exact (ncard_pos (h.small _ ha)).1
                                               ((h.rank_eq _ ha).symm ▸ hn)⟩
  let l := U.ncard
  have hl : 0 < l := (ncard_pos hu).2 ⟨A, haU⟩
  let V := box (fun _ : Fin l => U)
  let W := box (fun _ : Fin l => U \ {A})
  have hv : V.Finite := Set.Finite.pi' (fun _ => hu)
  have hw : W ⊆ V := fun _ hx i => (hx i).1
  let G := enc '' (V \ W)
  have hg : G.Finite := hv.sdiff.image _
  have hsize : l^l ≤ 2 * G.ncard := by
    have ev : V.ncard = l^l := by simp [V,box_card _ (fun _ => hu),l]
    have ew : W.ncard = (l-1)^l := by
      simp [W,box_card _ (fun _ => hu.sdiff (t := {A})), ncard_sdiff_singleton_of_mem haU,l]
    have eg : G.ncard = l^l - (l-1)^l := by
      rw [show G = _ from rfl, ncard_image_of_injective _ enc_inj, ncard_sdiff' hw hv,ev,ew]
    have := pow_ineq l hl
    omega
  have hgpos : 0 < G.ncard := by have := Nat.pow_pos (n := l) hl; omega
  have hd (B) (hb : B ∈ G) (i : Fin l) : dec i B ∈ F := by
    obtain ⟨x,hx,rfl⟩ := hb
    exact (hx.1 i).1
  refine ⟨Fin l × α, G, l*n, Nat.mul_pos hl hn, hgpos, ⟨hg, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun B hb => (slices B (fun i => h.small _ (hd _ hb i))).1
  · intro B hb
    rw [(slices B (fun i => h.small _ (hd _ hb i))).2]
    simp [fun i => h.rank_eq _ (hd _ hb i)]
  · rintro ⟨S,hs,hc,K,hK⟩
    have eq (i : Fin l) (B : Set (Fin l × α)) (hb : B ∈ S) (C) (hc' : C ∈ S) (hne : B ≠ C) :
        dec i B ∩ dec i C = dec i K := congrArg (dec i) (hK hb hc' hne)
    have he (i : Fin l) (B C) (hb : B ∈ S) (hc' : C ∈ S) : dec i B = dec i C := by
      by_contra he
      apply h.free
      have hi : InjOn (dec i) S := by
        intro D hd' E he' hde
        by_contra hne
        have eh := eq i D hd' E he' hne
        rw [← hde, inter_self] at eh
        have allD (X) (hx : X ∈ S) : dec i D = dec i X := by
          by_cases hdx : D = X
          · rw [hdx]
          apply eq_of_subset_of_ncard_le _ _ (h.small _ (hd _ (hs hx) i))
          · have hsub := eq i D hd' X hx hdx
            rw [← eh] at hsub
            exact hsub ▸ (inter_subset_right : dec i D ∩ dec i X ⊆ dec i X)
          · rw [h.rank_eq _ (hd _ (hs hd') i),h.rank_eq _ (hd _ (hs hx) i)]
        exact he ((allD B hb).symm.trans (allD C hc'))
      refine ⟨dec i '' S, ?_, hi.ncard_image.trans hc, dec i K, ?_⟩
      · rintro _ ⟨D, hD,rfl⟩; exact hd _ (hs hD) i
      · rintro _ ⟨D,hD,rfl⟩ _ ⟨E,hE,rfl⟩ hne
        exact eq i D hD E hE (fun e => hne (congrArg (dec i) e))
    have hle : S.ncard ≤ 1 := by
      apply (ncard_le_one (hg.subset hs)).2
      intro B hb C hc'
      ext ⟨i,x⟩
      exact Set.ext_iff.1 (he i B C hb hc') x
    omega
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have ha' : ∃ i, x i = A := by
      by_contra! hno
      exact hx.2 fun i => ⟨hx.1 i, hno i⟩
    obtain ⟨i,hi⟩ := ha'
    obtain ⟨v,hv,hw⟩ := (hy.1 i).2
    exact ⟨(i,v), show v ∈ x i from hi.symm ▸ hv, hw⟩
  · intro B hb hne
    let D := fun i => dec i B
    have fd (i) : (D i).Finite := hb.preimage (f := Prod.mk i) (fun _ _ _ _ he => congrArg Prod.snd he)
    let H := fun i => above U (D i)
    have fh (i) : (H i).Finite := hu.subset fun _ hx => hx.1
    have bd (i) : (H i).ncard * (2*r)^(D i).ncard ≤ l := by
      by_cases hh : (D i).Nonempty
      · have he := hr _ (fd i) hh
        have hj : (H i).ncard ≤ (above F (D i)).ncard := ncard_le_ncard
          (fun _ hx => ⟨hx.1.1,hx.2⟩) (h.finite.subset fun _ hx => hx.1)
        apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
        calc
          _ = (H i).ncard * ((2*r)^(D i).ncard * k) := by ring
          _ ≤ (above F (D i)).ncard * (2*k*r)^(D i).ncard := by
            rw [show 2*k*r = 2*r*k by ring, mul_pow (2*r) k]
            exact Nat.mul_le_mul hj (Nat.mul_le_mul_left _ (Nat.le_self_pow (by
              exact (ncard_pos (fd i)).2 hh |>.ne') _))
          _ ≤ _ := he.trans (by simpa [l,U,mul_comm] using hA)
      · rw [not_nonempty_iff_eq_empty.1 hh,ncard_empty,pow_zero,mul_one]
        exact ncard_le_ncard (fun _ hx => hx.1) hu
    have le : (above G B).ncard ≤ (box H).ncard := by
      have hsub : above G B ⊆ enc '' box H := by
        rintro _ ⟨⟨x,hx,rfl⟩,he⟩
        exact ⟨x, fun i => ⟨hx.1 i, fun v hv => he (show (i,v) ∈ B from hv)⟩, rfl⟩
      exact (ncard_le_ncard hsub ((Set.Finite.pi' fh).image _)).trans (ncard_image_le (Set.Finite.pi' fh))
    have eqB : B.ncard = ∑ i, (D i).ncard := (slices B fd).2
    have hp : (box H).ncard * (2*r)^B.ncard ≤ l^l := by
      rw [box_card H fh,eqB, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      simpa using (Finset.prod_le_prod' (s := Finset.univ) (fun i _ => bd i))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
    have hh := (Nat.mul_le_mul_right _ le).trans (hp.trans hsize)
    rw [mul_pow] at hh
    have htt : 2 ≤ 2^B.ncard := Nat.le_self_pow ((ncard_pos hb).2 hne).ne' _
    nlinarith [Nat.mul_le_mul_left ((above G B).ncard * r^B.ncard) htt]

end Erdos20
