import Submission.BatchesLoad

/-! A capacity-limited greedy coloring. Upon inserting a fan, each intersecting
fan forbids one color; the number of additional colors forbidden because they
are full is at most the size of this type divided by the capacity. -/

open SimpleGraph
open scoped Classical
namespace Weighted184.Batches
noncomputable section
universe u
variable {V : Type u}

private theorem cappedColor (s : Finset (Fan V)) {d h : ℕ} (hh : 0 < h)
    (hd : ∀ x ∈ s, (s.filter fun y => ¬Disjoint x.verts y.verts).card ≤ d) :
    ∃ c : Fan V → ℕ, (∀ x ∈ s, c x < d + 1 + s.card / h) ∧
      (∀ j, (s.filter fun x => c x = j).card ≤ h) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → c x = c y → Disjoint x.verts y.verts := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x s hx ih =>
    have inc : s ⊆ insert x s := Finset.subset_insert ..
    obtain ⟨c,hr,hsize,hsep⟩ := ih (fun y hy =>
      (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (hd y (inc hy)))
    let N := d + 1 + (insert x s).card / h
    let full := (Finset.range N).filter fun j => (s.filter (fun y => c y = j)).card = h
    have hf : full.card ≤ s.card / h := by
      apply (Nat.le_div_iff_mul_le hh).mpr
      calc
        full.card * h = ∑ j ∈ full, (s.filter fun y => c y = j).card :=
          (Finset.sum_const_nat fun j hj => (Finset.mem_filter.mp hj).2).symm
        _ = (s.filter fun y => c y ∈ full).card := Finset.sum_card_fiberwise_eq_card_filter ..
        _ ≤ _ := Finset.card_filter_le ..
    let bad := (s.filter fun y => ¬Disjoint x.verts y.verts).image c
    have hb : bad.card ≤ d := Finset.card_image_le.trans <|
      (Finset.card_le_card (Finset.filter_subset_filter _ inc)).trans (hd x (Finset.mem_insert_self ..))
    have hdiv := Nat.div_le_div_right (c := h) (Finset.card_le_card inc)
    have less : (full ∪ bad).card < (Finset.range N).card := by
      rw [Finset.card_range]
      have := Finset.card_union_le full bad
      dsimp [N]; omega
    obtain ⟨k,hk,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card less
    have hroom : (s.filter fun y => c y = k).card < h := by
      refine lt_of_le_of_ne (hsize k) fun he => hnot (Finset.mem_union_left _ ?_)
      exact Finset.mem_filter.mpr ⟨hk,he⟩
    have free (y) (hy : y ∈ s) (he : c y = k) : Disjoint x.verts y.verts := by
      by_contra hxy
      exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hxy⟩,he⟩))
    let c' (y) := if y = x then k else c y
    have newc : c' x = k := if_pos rfl
    have old (y) (hy : y ∈ s) : c' y = c y := if_neg (show y ≠ x from fun he => hx (he ▸ hy))
    refine ⟨c',?_,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with e | hy
      · subst y; exact newc ▸ Finset.mem_range.mp hk
      · rw [old _ hy]; exact lt_of_lt_of_le (hr _ hy) (by omega)
    · intro j
      have same : (s.filter fun y => c' y = j) = s.filter fun y => c y = j :=
        Finset.filter_congr fun y hy => by rw [old _ hy]
      rw [Finset.filter_insert,same,newc]
      split_ifs with e
      · subst j
        exact (Finset.card_insert_le ..).trans hroom
      · exact hsize j
    · intro y hy z hz hne he
      rcases Finset.mem_insert.mp hy with e | hy
      · subst y
        have hs := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hne)
        exact free _ hs ((old z hs).symm.trans (he.symm.trans newc))
      · rcases Finset.mem_insert.mp hz with e | hz
        · subst z; exact (free _ hy ((old y hy).symm.trans (he.trans newc))).symm
        · exact hsep _ hy _ hz hne ((old y hy).symm.trans (he.trans (old z hz)))

abbrev Bin (V : Type u) := (Finset V × Finset V) × ℕ

/-- The key consists of the ordered type and a color internal to that type. -/
structure Colored (P : Finset (Fan V)) (label : V → Finset V) (key : Fan V → Bin V)
    (bins : Finset (Bin V)) (h : ℕ) : Prop where
  typed : ∀ f, (key f).1 = kind label f
  into : ∀ f ∈ P, key f ∈ bins
  small : ∀ k ∈ bins, (P.filter fun f => key f = k).card ≤ h
  sep : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → key f = key g → Disjoint f.verts g.verts

variable [Fintype V] {F : SimpleGraph V} {T : Finset V} {parts : Finset (Finset V)}
  {P : Finset (Fan V)} {R : Finset (Sym2 V)} {label : V → Finset V} {D h : ℕ}

theorem palette (H : Stock F T parts P R label) (hD : ∀ v ∈ T, F.degree v ≤ D)
    (hh : 0 < h) (hs : ∑ C ∈ parts, C.card ≤ Fintype.card V) :
    ∃ key bins, Colored P label key bins h ∧ bins.card ≤ 3 * Fintype.card V +
      4 * parts.card^2 * (D+1) + F.edgeFinset.card / h := by
  classical
  let Q := parts ×ˢ parts
  let size (t : Finset V × Finset V) := (pile P label t).card
  let N (t : Finset V × Finset V) := cap D t + 1 + size t / h
  have ex (t : Finset V × Finset V) := cappedColor (pile P label t) hh
    (fun f _ => conflicts H hD t f)
  choose c hr hsmall hsep using ex
  let key (f : Fan V) : Bin V := (kind label f, c (kind label f) f)
  let bins := P.image key
  have ty (f) (hf : f ∈ P) : kind label f ∈ Q := Finset.mem_product.mpr
    ⟨(H.labels _ (H.ends f hf).1).1,(H.labels _ (H.ends f hf).2).1⟩
  have atKey (f) (hf : f ∈ P) : f ∈ pile P label (kind label f) := Finset.mem_filter.mpr ⟨hf,rfl⟩
  have memKey (k : Bin V) (hk : k ∈ bins) : k.1 ∈ Q ∧ k.2 < N k.1 := by
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨ty f hf,hr _ _ (atKey f hf)⟩
  refine ⟨key,bins,⟨fun _ => rfl,fun f hf => Finset.mem_image_of_mem _ hf,?_,?_⟩,?_⟩
  · intro k _
    apply le_trans (Finset.card_le_card ?_) (hsmall k.1 k.2)
    intro f hf
    obtain ⟨hf,he⟩ := Finset.mem_filter.mp hf
    have ht : kind label f = k.1 := congrArg Prod.fst he
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,ht⟩,
      by simpa only [key,ht] using congrArg Prod.snd he⟩
  · intro f hf g hg hne he
    have ht : kind label g = kind label f := congrArg Prod.fst he.symm
    apply hsep _ f (atKey f hf) g (Finset.mem_filter.mpr ⟨hg,ht⟩) hne
    simpa only [key,ht] using congrArg Prod.snd he
  · have count : bins.card ≤ ∑ t ∈ Q, N t := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Q) (fun k hk => (memKey k hk).1)]
      apply Finset.sum_le_sum
      intro t ht
      rw [← Finset.card_range (N t)]
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro k hk
        obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_range.mpr (he ▸ (memKey k hk).2)
      · intro k hk l hl he
        exact Prod.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm) he
    have divs : ∑ t ∈ Q, size t / h ≤ F.edgeFinset.card / h := by
      apply (Nat.le_div_iff_mul_le hh).mpr
      calc
        _ = ∑ t ∈ Q, size t / h * h := Finset.sum_mul ..
        _ ≤ ∑ t ∈ Q, size t := Finset.sum_le_sum fun t _ => Nat.div_mul_le_self ..
        _ = (P.filter fun f => kind label f ∈ Q).card := Finset.sum_card_fiberwise_eq_card_filter ..
        _ ≤ _ := (Finset.card_filter_le ..).trans (stock_card H)
    let diag (t : Finset V × Finset V) := if t.1 = t.2 then t.1.card else 0
    have diagSum : ∑ t ∈ Q, diag t = ∑ C ∈ parts, C.card := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro C hC
      simp [diag,hC]
    have term (t) : N t ≤ (4 * (D+1) + 3 * diag t) + size t / h := by dsimp [N,cap,diag]; omega
    have est := count.trans (Finset.sum_le_sum fun t (_ : t ∈ Q) => term t)
    simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum,diagSum] at est
    have cq : Q.card = parts.card^2 := by simp [Q,pow_two]
    rw [cq] at est
    have mul : parts.card ^ 2 * (4 * (D+1)) = 4 * parts.card ^ 2 * (D+1) := by ring
    rw [mul] at est
    omega

end
end Weighted184.Batches
