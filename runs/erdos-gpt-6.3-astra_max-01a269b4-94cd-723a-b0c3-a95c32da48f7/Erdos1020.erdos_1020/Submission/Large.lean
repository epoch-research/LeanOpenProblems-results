import Submission.Endpoints

/-!
# The matching bound on a large ground set

Use the shadow of the edges avoiding the first `k` vertices. All `k` singleton
links contain it; a Hall obstruction in a random collection of disjoint blocks
controls their total size with extra weight on the common link. This is a version
of Frankl's large-ground-set argument. We use a shadow estimate with the matching
condition imposed on the lower family rather than on the upper one.
-/

namespace Erdos1020
open Finset

variable {n k l b t : ℕ}

private def Stable (Y : Finset (Fin n)) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ G, ∀ x ∈ e, ∀ y ∈ Y, y < x → y ∉ e → insert y (e.erase x) ∈ G

private def NoPack (k : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G) ∧
    Pairwise (fun i j ↦ Disjoint (g i) (g j))

private lemma extend_disjoint {α : Type} [DecidableEq α] (f : Fin k ↪ α)
    (g : Fin k → Finset α) (hg : Pairwise (fun i j ↦ Disjoint (g i) (g j)))
    (ha : ∀ i j, f i ∉ g j) :
    Pairwise (fun i j ↦ Disjoint (insert (f i) (g i)) (insert (f j) (g j))) := by
  intro i j hij
  have hd := disjoint_left.mp (hg hij)
  have ne : f i ≠ f j := fun h ↦ hij (f.injective h)
  rw [disjoint_left]
  simp only [mem_insert]
  grind

private lemma local_shadow {Y : Finset (Fin n)} {A G : Finset (Finset (Fin n))}
    (ha : A ⊆ Y.powersetCard (l+1)) (hg : G ⊆ Y.powersetCard l)
    (hs : ∀ e ∈ A, ∀ x ∈ e, e.erase x ∈ G) :
    (l+1) * A.card ≤ (Y.card - l) * G.card := by
  have lo (e) (he : e ∈ A) : l+1 ≤ (G.filter (· ⊆ e)).card := by
    rw [← (mem_powersetCard.mp (ha he)).2]
    apply card_le_card_of_injOn (fun x ↦ e.erase x)
    · exact fun x hx ↦ mem_filter.mpr ⟨hs _ he x hx, erase_subset _ _⟩
    · intro x hx y hy h
      by_contra hxy
      have hm := mem_erase.mpr ⟨hxy, show x ∈ e from hx⟩
      dsimp only at h
      rw [← h] at hm
      exact notMem_erase _ _ hm
  have hi (d) (hd : d ∈ G) : (A.filter (d ⊆ ·)).card ≤ Y.card - l := by
    obtain ⟨hdy, hdl⟩ := mem_powersetCard.mp (hg hd)
    rw [← hdl, ← card_sdiff_of_subset hdy]
    apply card_le_card_of_surjOn (fun x ↦ insert x d)
    intro e he
    obtain ⟨hae,hde⟩ := mem_filter.mp he
    obtain ⟨hey,hel⟩ := mem_powersetCard.mp (ha hae)
    obtain ⟨x,hxe,hxd⟩ := exists_mem_notMem_of_card_lt_card (show d.card < e.card by omega)
    exact ⟨x, mem_sdiff.mpr ⟨hey hxe,hxd⟩, eq_of_subset_of_card_le
      (insert_subset hxe hde) (by rw [card_insert_of_notMem hxd]; omega)⟩
  calc
    _ = ∑ _e ∈ A, (l+1) := by simp [mul_comm]
    _ ≤ ∑ e ∈ A, (G.filter (· ⊆ e)).card := sum_le_sum lo
    _ = ∑ d ∈ G, (A.filter (d ⊆ ·)).card := by simp only [card_filter]; rw [sum_comm]
    _ ≤ ∑ _d ∈ G, (Y.card - l) := sum_le_sum hi
    _ = _ := by simp [mul_comm]

private def lnAt (G : Finset (Finset (Fin n))) (x : Fin n) :=
  (G.filter (x ∈ ·)).image (·.erase x)

private lemma mem_lnAt {G : Finset (Finset (Fin n))} {x : Fin n} {a : Finset (Fin n)} :
    a ∈ lnAt G x ↔ x ∉ a ∧ insert x a ∈ G := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact ⟨notMem_erase _ _, by rwa [insert_erase hx]⟩
  · rintro ⟨hx, he⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨he,mem_insert_self _ _⟩,erase_insert hx⟩

private lemma card_lnAt (G : Finset (Finset (Fin n))) (x : Fin n) :
    (lnAt G x).card + (G.filter (x ∉ ·)).card = G.card := by
  rw [lnAt, card_image_iff.mpr, card_filter_add_card_filter_not]
  intro a ha b hb h
  have h₁ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp hb).2
  simpa only [insert_erase h₁, insert_erase h₂] using congrArg (insert x) h

private lemma lnAt_level {Y : Finset (Fin n)} {G : Finset (Finset (Fin n))}
    (hg : G ⊆ Y.powersetCard (l+1)) (x : Fin n) :
    lnAt G x ⊆ (Y.erase x).powersetCard l := by
  intro a ha
  obtain ⟨hn, he⟩ := mem_lnAt.mp ha
  obtain ⟨h,c⟩ := mem_powersetCard.mp (hg he)
  rw [card_insert_of_notMem hn] at c
  exact mem_powersetCard.mpr ⟨by simpa [erase_insert hn] using erase_subset_erase x h, by omega⟩

private lemma lnAt_noPack {Y : Finset (Fin n)} {G : Finset (Finset (Fin n))}
    (hY : Y.Nonempty) (hy : (l+1)*k ≤ Y.card)
    (hg : G ⊆ Y.powersetCard (l+1)) (hm : NoPack k G) (hst : Stable Y G) :
    NoPack k (lnAt G (Y.max' hY)) := by
  let x := Y.max' hY
  rintro ⟨g,hg',hd⟩
  let W := Y \ univ.biUnion g
  have hw : k ≤ W.card := by
    have h : (univ.biUnion g).card ≤ k * l := by
      refine card_biUnion_le.trans ?_
      have hcard (i) : (g i).card = l := (mem_powersetCard.mp (lnAt_level hg x (hg' i))).2
      simp [hcard]
    rw [add_mul, one_mul, mul_comm l k] at hy
    exact le_trans (show k ≤ Y.card - (univ.biUnion g).card by omega) (le_card_sdiff _ _)
  let v : Fin k ↪ Fin n := (Fin.castLEEmb hw).trans (W.orderEmbOfFin rfl).toEmbedding
  have hv (i) : v i ∈ W := orderEmbOfFin_mem W rfl _
  have hvg (i j) : v i ∉ g j := fun h ↦ (mem_sdiff.mp (hv i)).2
    (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  apply hm
  refine ⟨fun i ↦ insert (v i) (g i), ?_, extend_disjoint v g hd hvg⟩
  intro i
  obtain ⟨hn,he⟩ := mem_lnAt.mp (hg' i)
  have hi := (mem_sdiff.mp (hv i)).1
  rcases (Y.le_max' (v i) hi).eq_or_lt with h|h
  · simpa only [h] using he
  · simpa [erase_insert hn] using hst _ he _ (mem_insert_self _ _) (v i) hi h
      (by simp [h.ne, hvg])

private lemma shadow_pack {Y : Finset (Fin n)} {A G : Finset (Finset (Fin n))}
    (hb : l*(k-1) ≤ (l+1)*b + 1)
    (ha : A ⊆ Y.powersetCard (l+1)) (hg : G ⊆ Y.powersetCard l)
    (hs : ∀ e ∈ A, ∀ x ∈ e, e.erase x ∈ G) (hm : NoPack k G) (hst : Stable Y G) :
    A.card ≤ b * G.card := by
  induction Y using Finset.strongInductionOn generalizing l A G with | _ Y ih =>
  by_cases hy : Y.card < l*k
  · have h := local_shadow ha hg hs
    apply Nat.le_of_mul_le_mul_left _ (show 0 < l+1 by omega)
    rw [← mul_assoc]
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    rw [Nat.mul_sub, mul_one] at hb
    omega
  cases l with
  | zero =>
    have hA : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hc := (mem_powersetCard.mp (ha he)).2
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
      have hh : e.erase x = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hx]; omega)
      have h := hs _ he _ hx
      rw [hh] at h
      exact hm ⟨fun _ ↦ ∅, fun _ ↦ h, fun _ _ _ ↦ disjoint_empty_left _⟩
    simp [hA]
  | succ l =>
    by_cases hY : Y.Nonempty
    · let x := Y.max' hY
      have hx : x ∈ Y := Y.max'_mem hY
      have hb' : l * (k-1) ≤ (l+1)*b + 1 := by
        simp only [add_mul, one_mul] at hb ⊢
        by_cases h : k-1 ≤ b
        · exact (Nat.mul_le_mul_left l h).trans (by omega)
        omega
      have h₁ : (lnAt A x).card ≤ b * (lnAt G x).card := by
        refine ih (Y.erase x) (erase_ssubset hx) hb' (lnAt_level ha x) (lnAt_level hg x) ?_
          (lnAt_noPack hY (le_of_not_gt hy) hg hm hst) ?_
        · intro a ha' u hu
          obtain ⟨hn,hi⟩ := mem_lnAt.mp ha'
          refine mem_lnAt.mpr ⟨by simp [hn], ?_⟩
          have ne : x ≠ u := by grind
          simpa [erase_insert_of_ne, ne, ne.symm] using hs _ hi u (mem_insert_of_mem hu)
        · intro a ha' u hu y hy' hyu hya
          obtain ⟨hn,hi⟩ := mem_lnAt.mp ha'
          obtain ⟨hne,hmy⟩ := mem_erase.mp hy'
          have ne : x ≠ u := by grind
          refine mem_lnAt.mpr ⟨by simp [hn,hne.symm], ?_⟩
          have h := hst _ hi u (mem_insert_of_mem hu) y hmy hyu (by simp [hne,hya])
          simpa [erase_insert_of_ne,ne,ne.symm,insert_comm] using h
      have h₂ : (A.filter (x ∉ ·)).card ≤ b * (G.filter (x ∉ ·)).card := by
        refine ih (Y.erase x) (erase_ssubset hx) hb ?_ ?_ ?_ ?_ ?_
        · intro a h
          obtain ⟨ha',hn⟩ := mem_filter.mp h
          obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (ha ha')
          exact mem_powersetCard.mpr ⟨fun y hy ↦ mem_erase.mpr ⟨by grind,h₁ hy⟩,h₂⟩
        · intro a h
          obtain ⟨ha',hn⟩ := mem_filter.mp h
          obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp (hg ha')
          exact mem_powersetCard.mpr ⟨fun y hy ↦ mem_erase.mpr ⟨by grind,h₁ hy⟩,h₂⟩
        · intro a h u hu
          obtain ⟨ha',hn⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨hs _ ha' u hu, by simp [hn]⟩
        · rintro ⟨g,hg',hd⟩
          exact hm ⟨g,fun i ↦ (mem_filter.mp (hg' i)).1,hd⟩
        · intro a h u hu y hy' hyu hya
          obtain ⟨ha',hn⟩ := mem_filter.mp h
          obtain ⟨hne,hmy⟩ := mem_erase.mp hy'
          exact mem_filter.mpr ⟨hst _ ha' _ hu _ hmy hyu hya, by simp [hne.symm,hn]⟩
      rw [← card_lnAt A x, ← card_lnAt G x, mul_add]
      exact Nat.add_le_add h₁ h₂
    · have he : A = ∅ := eq_empty_iff_forall_notMem.mpr fun a h ↦ by
        obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp (ha h)
        exact (hY ((card_pos.mp (show 0 < a.card by omega)).mono h₃)).elim
      simp [he]

/-- For a Hall obstruction among `t` disjoint blocks, even after charging each
common block `b` extra times there are at most `(k-1)t` incidences. -/
private lemma hall_weight (ht : k + b ≤ t) (E : Fin k → Finset (Fin t))
    (W : Finset (Fin t)) (hw : ∀ i, W ⊆ E i)
    (hbad : ¬ ∃ f, Function.Injective f ∧ ∀ i, f i ∈ E i) :
    (∑ i, (E i).card) + b * W.card ≤ (k-1) * t := by
  rw [← all_card_le_biUnion_card_iff_exists_injective] at hbad
  push Not at hbad
  obtain ⟨J,hJ⟩ := hbad
  let U := J.biUnion E
  have hu : U.card < J.card := hJ
  have hj : J.card ≤ k := by simpa using card_le_univ J
  have h₁ : ∑ i ∈ J, (E i).card ≤ J.card * U.card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi ↦ card_le_card fun _ h ↦ mem_biUnion.mpr ⟨i,hi,h⟩
  have h₂ : ∑ i ∈ univ \ J, (E i).card ≤ (k - J.card) * t := by
    calc
      _ ≤ ∑ _i ∈ univ \ J, t := sum_le_sum fun i _ ↦ by simpa using card_le_univ (E i)
      _ = _ := by simp [card_sdiff_of_subset (subset_univ J)]
  have h₃ : W.card ≤ U.card := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
    exact card_le_card fun _ h ↦ mem_biUnion.mpr ⟨i,hi,hw i h⟩
  rw [← sum_sdiff (subset_univ J), add_assoc]
  refine (Nat.add_le_add h₂ (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₃))).trans ?_
  rw [← add_mul]
  have h : (J.card + b) * U.card ≤ (J.card - 1) * t := by
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (Nat.add_le_add_left h _).trans (by rw [← add_mul, show k-J.card+(J.card-1)=k-1 by omega])

private lemma links_bound (ht : k + b ≤ t) (hn : l * t ≤ n)
    (F : Fin k → Finset (Finset (Fin n))) (G : Finset (Finset (Fin n)))
    (hF : ∀ i, F i ⊆ univ.powersetCard l) (hG : G ⊆ univ.powersetCard l)
    (hc : ∀ i, G ⊆ F i)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F i) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) (hp : 0 < t) :
    (∑ i, (F i).card) + b * G.card ≤ (k-1) * n.choose l := by
  let v : Fin l × Fin t ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hn)
  let a (i : Fin t) : Finset (Fin n) := univ.image (fun x ↦ v (x,i))
  have ha (i : Fin t) : (a i).card = l := by
    have hinj : Function.Injective (fun x ↦ v (x,i)) := fun _ _ h ↦ (Prod.mk.inj (v.injective h)).1
    simp [a, card_image_of_injective _ hinj]
  let g (σ : Equiv.Perm (Fin n)) (i : Fin t) := (a i).map σ.toEmbedding
  let M (σ : Equiv.Perm (Fin n)) (R : Finset (Finset (Fin n))) :=
    (univ.filter (fun j ↦ g σ j ∈ R)).card
  have hb (σ : Equiv.Perm (Fin n)) :
      (∑ i, M σ (F i)) + b * M σ G ≤ (k-1)*t := by
    refine hall_weight ht (fun i ↦ univ.filter (fun j ↦ g σ j ∈ F i))
      (univ.filter (fun j ↦ g σ j ∈ G)) ?_ ?_
    · exact fun i _ h ↦ mem_filter.mpr ⟨mem_univ _, hc i (mem_filter.mp h).2⟩
    rintro ⟨f,hf,h⟩
    refine hm ⟨fun i ↦ g σ (f i), fun i ↦ (mem_filter.mp (h i)).2, ?_⟩
    intro i j hij
    simp only [g,disjoint_map]
    rw [disjoint_left]
    intro u hi hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    obtain ⟨w, _, hw⟩ := mem_image.mp hj
    exact hij (hf (Prod.mk.inj (v.injective hw)).2.symm)
  let P := Fintype.card (Equiv.Perm (Fin n))
  have he (R : Finset (Finset (Fin n))) (hr : R ⊆ univ.powersetCard l) :
      n.choose l * ∑ σ, M σ R = t * (P * R.card) := by
    simp only [M, card_filter]
    rw [sum_comm, mul_sum]
    calc
      _ = ∑ _j : Fin t, P * R.card := sum_congr rfl fun i _ ↦
        count_perms R (fun _ h ↦ (mem_powersetCard.mp (hr h)).2) _ (ha i)
      _ = _ := by simp
  have hP : 0 < P := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hP)
  calc
    _ = (∑ i, t * (P * (F i).card)) + b * (t * (P * G.card)) := by
      rw [mul_add, mul_sum]; simp only [mul_assoc, mul_left_comm]
    _ = n.choose l * (∑ σ, ((∑ i, M σ (F i)) + b * M σ G)) := by
      rw [sum_add_distrib, sum_comm, ← mul_sum _ _ b, mul_add, mul_sum _ _ (n.choose l), mul_left_comm (n.choose l) b,
        he G hG]
      congr 1
      exact sum_congr rfl fun i _ ↦ (he _ (hF i)).symm
    _ ≤ n.choose l * ∑ _σ : Equiv.Perm (Fin n), (k-1)*t :=
      Nat.mul_le_mul_left _ (sum_le_sum fun σ _ ↦ hb σ)
    _ = _ := by simp [P,mul_comm,mul_assoc,mul_left_comm]

private lemma large_shifted (hk : 0 < k) (hn : l * (k+b) ≤ n)
    (hb : l*(k-1) ≤ (l+1)*b + 1)
    (H : Finset (Finset (Fin (k+n)))) (hH : ∀ e ∈ H, e.card = l+1)
    (hm : NoPack k H) (hst : Stable univ H) :
    H.card ≤ (k+n).choose (l+1) - (n+1).choose (l+1) := by
  let u : Fin k ↪ Fin (k+n) := Fin.castAddEmb n
  let v : Fin n ↪ Fin (k+n) := Fin.natAddEmb k
  have huv (i : Fin k) (x : Fin n) : u i < v x := by
    change i.val < k + x.val
    omega
  have hu (i : Fin k) (a : Finset (Fin n)) : u i ∉ a.map v := by
    intro h
    obtain ⟨x,_,he⟩ := mem_map.mp h
    exact (huv i x).ne he.symm
  let L := (univ : Finset (Fin n)).powersetCard l
  let R := (univ : Finset (Fin n)).powersetCard (l+1)
  let A := R.filter (fun a ↦ a.map v ∈ H)
  let q (i : Fin k) (a : Finset (Fin n)) := insert (u i) (a.map v)
  let F (i : Fin k) := L.filter (fun a ↦ q i a ∈ H)
  let z : Fin k := ⟨k-1,by omega⟩
  have hf (i : Fin k) : F i ⊆ L := filter_subset _ _
  have hc (i : Fin k) : F z ⊆ F i := by
    by_cases hi : i = z
    · rw [hi]
    have hiz : u i < u z := by
      have hne : i.val ≠ z.val := fun h ↦ hi (Fin.ext h)
      change i.val < z.val
      simp only [z] at hne ⊢
      omega
    intro a ha
    obtain ⟨hl,h⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hl, ?_⟩
    simpa only [q, erase_insert (hu z a)] using hst (q z a) h _ (mem_insert_self _ _)
      _ (mem_univ _) hiz (by simp [q, hiz.ne, hu])
  have hbad : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F i) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j)) := by
    rintro ⟨g,hg,hd⟩
    refine hm ⟨fun i ↦ q i (g i), fun i ↦ (mem_filter.mp (hg i)).2,
      extend_disjoint u (fun i ↦ (g i).map v) ?_ (fun i j ↦ hu _ _)⟩
    exact fun i j h ↦ (disjoint_map _).mpr (hd h)
  have hno : NoPack k (F z) := by
    rintro ⟨g,hg,hd⟩
    exact hbad ⟨g,fun i ↦ hc i (hg i),hd⟩
  have hshift : Stable univ (F z) := by
    intro a ha x hx y _ hy hn
    obtain ⟨hl,h⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · have h₁ := (mem_powersetCard.mp hl).2
      have h₂ := card_pos.mpr ⟨x,hx⟩
      rw [card_insert_of_notMem (by simp [hn]), card_erase_of_mem hx]
      omega
    have hv : v y < v x := Nat.add_lt_add_left hy k
    have h₂ : v x ∈ a.map v := mem_map.mpr ⟨_,hx,rfl⟩
    have h₃ := hst _ h _ (mem_insert_of_mem h₂) _ (mem_univ _) hv
      (by simp [q,(huv z y).ne.symm,hn])
    simpa only [q,map_insert,map_erase,erase_insert_of_ne (huv z x).ne,insert_comm] using h₃
  have hshadow : ∀ e ∈ A, ∀ x ∈ e, e.erase x ∈ F z := by
    intro e he x hx
    obtain ⟨hr,h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_erase_of_mem hx,(mem_powersetCard.mp hr).2,Nat.add_sub_cancel]
    · simp only [q,map_erase]
      exact hst _ h _ (mem_map.mpr ⟨_,hx,rfl⟩) _ (mem_univ _) (huv _ _) (hu _ _)
  have has : A.card ≤ b * (F z).card :=
    shadow_pack hb (filter_subset _ _) (hf z) hshadow hno hshift
  have hbase := links_bound le_rfl hn F (F z) hf (hf z) hc hbad (by omega)
  -- Count missing sets containing at most one of the first k vertices.
  let P := (univ : Finset (Fin (k+n))).powersetCard (l+1)
  let D₀ := (R \ A).image (fun a ↦ a.map v)
  let D (i : Fin k) := (L \ F i).image (q i)
  have hmem (i) (d) (hd : d ∈ D i) : u i ∈ d := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact mem_insert_self _ _
  have hdj : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint D := by
    intro i _ j _ hij
    change Disjoint (D i) (D j)
    rw [disjoint_left]
    intro d hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    have h := hmem _ _ hi
    exact (hu _ _) ((mem_insert.mp h).resolve_left (fun e ↦ hij (u.injective e)))
  have hdj' : Disjoint D₀ (univ.biUnion D) := by
    rw [disjoint_left]
    intro d h h'
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h'
    exact hu i a (hmem _ _ hi)
  have hsub : D₀ ∪ univ.biUnion D ⊆ P \ H := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨hr,ha⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        fun h ↦ ha (mem_filter.mpr ⟨hr,h⟩)⟩
      rw [card_map, (mem_powersetCard.mp hr).2]
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨hl,ha⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
        fun h ↦ ha (mem_filter.mpr ⟨hl,h⟩)⟩
      dsimp only [q]
      rw [card_insert_of_notMem (hu i a), card_map, (mem_powersetCard.mp hl).2]
  have hc₀ : D₀.card + A.card = n.choose (l+1) := by
    rw [show D₀.card = (R \ A).card by exact card_image_of_injective _ (map_injective v),
      card_sdiff_add_card_eq_card (show A ⊆ R from filter_subset _ _)]
    simp [R]
  have hc₁ (i : Fin k) : (D i).card + (F i).card = n.choose l := by
    have hq : Function.Injective (q i) := by
      intro a a' he
      have h := congrArg (fun e : Finset (Fin (k+n)) ↦ e.erase (u i)) he
      apply map_injective v
      simpa only [q,erase_insert (hu i a),erase_insert (hu i a')] using h
    dsimp only [D]
    rw [card_image_of_injective _ hq, card_sdiff_add_card_eq_card (hf i)]
    simp [L]
  have hc₂ : (∑ i, (D i).card) + (∑ i, (F i).card) = k * n.choose l := by
    rw [← sum_add_distrib]
    simp [hc₁]
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdj',card_biUnion hdj] at hle
  have hHH : H ⊆ P := fun e h ↦ mem_powersetCard.mpr ⟨subset_univ _,hH _ h⟩
  have ht := card_sdiff_add_card_eq_card hHH
  rw [show P.card = (k+n).choose (l+1) by simp [P]] at ht
  rw [Nat.choose_succ_succ']
  rw [Nat.sub_mul, one_mul] at hbase
  have := Nat.mul_le_mul_right (n.choose l) (show 1 ≤ k by omega)
  rw [one_mul] at this
  omega

/-- The star bound on large ground sets. The integral parameter `b` bounds
how many edges avoiding the first `k` vertices can be charged per common link. -/
theorem upper_large {r : ℕ} (hr : 2 ≤ r) (hk : 0 < k)
    (hn : k + (r-1)*(k+b) ≤ n) (hb : (r-1)*(k-1) ≤ r*b + 1)
    (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    F.card ≤ n.choose r - (n-k+1).choose r := by
  obtain ⟨m, he⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  subst n
  obtain ⟨G,hg,hg',hm',hs⟩ := shiftEx hF hm
  rw [← hg, Nat.add_sub_cancel_left]
  have h₁ : r-1+1 = r := by omega
  have ht := large_shifted (l := r-1) (b := b) hk (show (r-1)*(k+b) ≤ m by omega)
    (by rwa [h₁]) G (by rwa [h₁]) hm' (fun e he x hx y _ ↦ hs e he x hx y)
  rwa [h₁] at ht


/-- To propagate the star bound, it suffices to check one ground size per rank.
The cutoffs may be chosen separately, provided they increase strictly. -/
theorem propagate_star {r : ℕ} (hk : 0 < k) (a : ℕ → ℕ)
    (ha : StrictMono a) (hsize : ∀ j ≤ r, j*k ≤ a j)
    (base : ∀ j ≤ r, ∀ Y : Finset (Fin n), Y.card = a j →
      ∀ G : Finset (Finset (Fin n)), G ⊆ Y.powersetCard j →
      (¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ G) ∧
        Pairwise (fun i j ↦ Disjoint (g i) (g j))) →
      G.card ≤ Y.card.choose j - (Y.card-k+1).choose j)
    (hn : a r ≤ n) (F : Finset (Finset (Fin n))) (hf : ∀ e ∈ F, e.card = r)
    (hm : ¬ ∃ g : Fin k → Finset (Fin n), (∀ i, g i ∈ F) ∧
      Pairwise (fun i j ↦ Disjoint (g i) (g j))) :
    F.card ≤ n.choose r - (n-k+1).choose r := by
  have aux (Y : Finset (Fin n)) (j : ℕ) (hj : j ≤ r) (hy : a j ≤ Y.card)
      (G : Finset (Finset (Fin n))) (hg : G ⊆ Y.powersetCard j)
      (hno : NoPack k G) (hst : Stable Y G) :
      G.card ≤ Y.card.choose j - (Y.card-k+1).choose j := by
    induction Y using Finset.strongInductionOn generalizing j G with | _ Y ih =>
    rcases hy.eq_or_lt with he|hy
    · exact base j hj Y he.symm G hg hno
    cases j with
    | zero =>
      have he : G = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        have he' := card_eq_zero.mp (mem_powersetCard.mp (hg he)).2
        subst e
        exact hno ⟨fun _ ↦ ∅,fun _ ↦ he, fun _ _ _ ↦ disjoint_empty_left _⟩
      simp [he]
    | succ l =>
      have hY : Y.Nonempty := card_pos.mp (by omega)
      let x := Y.max' hY
      have hx : x ∈ Y := Y.max'_mem hY
      have hcard := card_erase_of_mem hx
      have hx' : a (l+1) ≤ (Y.erase x).card := by omega
      have h₁ := ih (Y.erase x) (erase_ssubset hx) l (by omega)
        ((ha (Nat.lt_succ_self l)).le.trans hx') (lnAt G x) (lnAt_level hg x)
        (lnAt_noPack hY ((hsize _ hj).trans hy.le) hg hno hst) (by
          intro d hd u hu y hy' hyu hyd
          obtain ⟨hn',hi⟩ := mem_lnAt.mp hd
          obtain ⟨hne,hmy⟩ := mem_erase.mp hy'
          have ne : x ≠ u := by grind
          refine mem_lnAt.mpr ⟨by simp [hn',hne.symm], ?_⟩
          have h := hst _ hi u (mem_insert_of_mem hu) y hmy hyu (by simp [hne,hyd])
          simpa [erase_insert_of_ne,ne,ne.symm,insert_comm] using h)
      have h₂ := ih (Y.erase x) (erase_ssubset hx) (l+1) hj hx' (G.filter (x ∉ ·)) (by
          intro d h
          obtain ⟨hd,hn'⟩ := mem_filter.mp h
          obtain ⟨hdY,hdc⟩ := mem_powersetCard.mp (hg hd)
          exact mem_powersetCard.mpr ⟨fun y hy' ↦ mem_erase.mpr ⟨by grind,hdY hy'⟩,hdc⟩)
        (by
          rintro ⟨g,hg',hd⟩
          exact hno ⟨g,fun i ↦ (mem_filter.mp (hg' i)).1,hd⟩)
        (by
          intro d h u hu y hy' hyu hyd
          obtain ⟨hd,hn'⟩ := mem_filter.mp h
          obtain ⟨hne,hmy⟩ := mem_erase.mp hy'
          exact mem_filter.mpr ⟨hst _ hd _ hu _ hmy hyu hyd, by simp [hne.symm,hn']⟩)
      have hky : k ≤ (Y.erase x).card := by
        have h := (hsize _ hj).trans hx'
        rw [Nat.succ_mul] at h
        omega
      have hle : (Y.erase x).card-k+1 ≤ (Y.erase x).card := by omega
      have h₃ := Nat.choose_le_choose l hle
      have h₄ := Nat.choose_le_choose (l+1) hle
      have h₅ : Y.card.choose (l+1) = (Y.erase x).card.choose l + (Y.erase x).card.choose (l+1) := by
        simpa only [show (Y.erase x).card+1 = Y.card by omega] using Nat.choose_succ_succ' (Y.erase x).card l
      rw [← card_lnAt G x, h₅, show Y.card-k+1 = ((Y.erase x).card-k+1)+1 by omega,
        Nat.choose_succ_succ']
      omega
  obtain ⟨G,hG,hG',hm',hs⟩ := shiftEx hf hm
  have h := aux univ r le_rfl (by simpa using hn) G
    (fun e he ↦ mem_powersetCard.mpr ⟨subset_univ _,hG' e he⟩) hm'
    (fun e he x hx y _ ↦ hs e he x hx y)
  simpa [hG] using h
end Erdos1020
