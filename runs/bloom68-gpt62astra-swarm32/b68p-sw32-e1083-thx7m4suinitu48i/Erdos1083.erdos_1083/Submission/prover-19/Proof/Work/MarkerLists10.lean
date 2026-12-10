import Submission.Proof.Work.MarkerCut10
import Submission.Proof.Work.MarkerWall10

/-!
# Coarse short-list cover of mixed null-marker patches

Balance an occurrence in the open patch for each selected edge. Although the witnesses
move independently, each surviving component is charged just a seed list and the groups
with a vertex wall hitting that component. Thus it covers entire row-neighborhoods.
-/

namespace Erdos1083.MarkerLists10

open Finset MvPolynomial Set
open MarkerCut10
open scoped Classical

noncomputable section

universe u

variable {G Y E : Type*} [Fintype G] {H v : ℕ}


def rowList (A : G → Finset Y) (f : G → Fin v → ℝ) : Finset Y :=
  (univ.filter fun i => (∃ j, 0 < f i j) ∧ ∃ j, f i j < 0).biUnion A

@[simp] lemma mem_rowList (A : G → Finset Y) (f : G → Fin v → ℝ) (y : Y) :
    y ∈ rowList A f ↔ ∃ i, ((∃ j, 0 < f i j) ∧ ∃ j, f i j < 0) ∧ y ∈ A i := by
  classical simp [rowList]


def touched (A : G → Finset Y) (p : G → Fin v → Poly H) (c : Set (Point H)) : Finset Y :=
  (univ.filter fun i => ∃ j, Hits (p i j) c).biUnion A



def cost (A : G → Finset Y) (p : G → Fin v → Poly H) (c : Set (Point H)) : ℕ :=
  ∑ i, ∑ j, if Hits (p i j) c then (A i).card else 0

lemma touched_le_cost (A : G → Finset Y) (p : G → Fin v → Poly H) (c : Set (Point H)) :
    (touched A p c).card ≤ cost A p c := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  rw [cost, sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    exact (le_of_eq (if_pos hj).symm).trans (single_le_sum (f := fun j =>
      if Hits (p i j) c then (A i).card else 0) (fun _ _ => Nat.zero_le _) (mem_univ j))
  · exact Nat.zero_le _

lemma sum_cost {S : Finset (Set (Point H))} (A : G → Finset Y) (p : G → Fin v → Poly H)
    {n K : ℕ} (hn : (∑ i, (A i).card) ≤ n) (h : ∀ i j, (S.filter (Hits (p i j))).card ≤ K) :
    (∑ c ∈ S, cost A p c) ≤ v*K*n := by
  classical
  simp only [cost]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, ∑ _ : Fin v, K * (A i).card := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      simpa [← sum_filter, nsmul_eq_mul] using Nat.mul_le_mul_right (A i).card (h i j)
    _ = v*K * (∑ i, (A i).card) := by simp [mul_sum, mul_assoc]
    _ ≤ v*K*n := Nat.mul_le_mul_left _ hn

private theorem pos_of_pos_of_noHit {c : Set (Point H)} (hc : IsPreconnected c)
    {x z : Point H} (hx : x ∈ c) (hz : z ∈ c) {p : Poly H} (hn : ¬Hits p c)
    (h : 0 < eval x p) : 0 < eval z p := by
  by_contra! he
  exact hn (hc.intermediate_value hz hx p.continuous_eval.continuousOn ⟨he,h.le⟩)

private theorem neg_of_neg_of_noHit {c : Set (Point H)} (hc : IsPreconnected c)
    {x z : Point H} (hx : x ∈ c) (hz : z ∈ c) {p : Poly H} (hn : ¬Hits p c)
    (h : eval x p < 0) : eval z p < 0 := by
  by_contra! he
  exact hn (hc.intermediate_value hx hz p.continuous_eval.continuousOn ⟨h.le,he⟩)



lemma rowList_subset (A : G → Finset Y) (p : G → Fin v → Poly H)
    {f s : G → Fin v → ℝ} {c : Set (Point H)} (hc : IsPreconnected c)
    {x z : Point H} (hx : x ∈ c) (hz : z ∈ c)
    (hfx : ∀ i j, 0 < eval x (p i j) * f i j) (hsz : ∀ i j, 0 < eval z (p i j) * s i j) :
    rowList A f ⊆ rowList A s ∪ touched A p c := by
  classical
  intro y hy
  obtain ⟨i,⟨⟨j,hj⟩,k,hk⟩,hi⟩ := (mem_rowList ..).mp hy
  by_cases hb : ∃ l, Hits (p i l) c
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hb⟩,hi⟩)
  · have h1 : 0 < eval x (p i j) := (mul_pos_iff_of_pos_right hj).mp (hfx i j)
    have h2 : eval x (p i k) < 0 := ((mul_pos_iff.mp (hfx i k)).resolve_left (fun h => hk.not_gt h.2)).1
    have h3 := pos_of_pos_of_noHit hc hx hz (fun h ↦ hb ⟨j,h⟩) h1
    have h4 := neg_of_neg_of_noHit hc hx hz (fun h ↦ hb ⟨k,h⟩) h2
    exact mem_union_left _ ((mem_rowList ..).mpr ⟨i,
      ⟨⟨j,(mul_pos_iff_of_pos_left h3).mp (hsz i j)⟩,
       ⟨k,((mul_pos_iff.mp (hsz i k)).resolve_left (fun h => h4.not_gt h.1)).2⟩⟩,hi⟩)


theorem exceed_bound {α : Type*} (s : Finset α) (f : α → ℕ) (d n : ℕ) :
    n * (s.filter fun a => n < d * f a).card ≤ d * (∑ a ∈ s, f a) := by
  classical
  calc
    _ = ∑ _ ∈ s.filter (fun a => n < d * f a), n := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ s.filter (fun a => n < d * f a), d * f a := by
      apply sum_le_sum; intro a ha; exact (mem_filter.mp ha).2.le
    _ ≤ ∑ a ∈ s, d * f a := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
    _ = _ := (mul_sum ..).symm


theorem heavy_le (k C n U L : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H) (hn : 1 ≤ n)
    (hkL : L * (2*U*v*C) ≤ k) {α : Type*} (E : Finset α) (w : α → Point H)
    (I : Finset (Set (Point H))) (d : Set (Point H) → ℕ)
    (hcost : (∑ c ∈ I, d c) ≤ v*(C*k^(H-1))*n)
    (hload : ∀ c ∈ I, k^H*(E.filter fun e => w e ∈ c).card ≤ E.card) :
    L*((I.filter fun c => n < 2*U*d c).biUnion fun c => E.filter fun e => w e ∈ c).card ≤ E.card := by
  classical
  let bad := I.filter fun c => n < 2*U*d c
  have hb : bad.card ≤ (2*U*v*C)*k^(H-1) := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    calc
      _ ≤ 2*U * (∑ c ∈ I, d c) := exceed_bound I d _ n
      _ ≤ 2*U * (v*(C*k^(H-1))*n) := Nat.mul_le_mul_left _ hcost
      _ = _ := by ring
  have hh : k^H *(bad.biUnion fun c => E.filter fun e => w e ∈ c).card ≤ bad.card * E.card := by
    calc
      _ ≤ k^H * (∑ c ∈ bad, (E.filter fun e => w e ∈ c).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = _ := mul_sum ..
      _ ≤ ∑ _ ∈ bad, E.card := sum_le_sum (fun c hc => hload c ((filter_subset ..) hc))
      _ = _ := by simp
  have ha : L * bad.card ≤ k^H := by
    have he : H-1+1=H := by omega
    calc
      _ ≤ L*((2*U*v*C)*k^(H-1)) := Nat.mul_le_mul_left _ hb
      _ = (L*(2*U*v*C))*k^(H-1) := (Nat.mul_assoc ..).symm
      _ ≤ k*k^(H-1) := Nat.mul_le_mul_right _ hkL
      _ = k^H := by rw [← he, pow_succ']; simp
  apply Nat.le_of_mul_le_mul_left (c := k^H) _ (pow_pos hk _)
  calc
    _ = L*(k^H * (bad.biUnion fun c => E.filter fun e => w e ∈ c).card) := by dsimp only [bad]; ring
    _ ≤ L*(bad.card*E.card) := Nat.mul_le_mul_left _ hh
    _ ≤ k^H*E.card := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ha


def uncovered {α : Type*} (E : Finset α) (R : α → Finset Y) (F : Finset (Finset Y)) : Finset α :=
  E.filter fun e => ¬∃ l ∈ F, R e ⊆ l

theorem mem_uncovered {α : Type*} (E : Finset α) (R : α → Finset Y) (F : Finset (Finset Y)) (e : α) :
    e ∈ uncovered E R F ↔ e ∈ E ∧ ¬∃ l ∈ F, R e ⊆ l := Finset.mem_filter




theorem lists_at {α : Type u} {C d b n U L : ℕ} (Hpos : 1 ≤ H) (hn : 1 ≤ n)
    (cut : CutFamily.{u} H C d) (hk : L * (2*U*v*C) ≤ 2^b)
    (E : Finset α) (A : G → Finset Y) (hA : (∑ i, (A i).card) ≤ n)
    (p : G → Fin v → Poly H) (hp : ∀ i j, p i j ≠ 0 ∧ (p i j).totalDegree ≤ 2)
    (f : α → G → Fin v → ℝ) (hl : ∀ e ∈ E, 2*U*(rowList A (f e)).card ≤ n)
    (patch : α → Set (Point H)) (ho : ∀ e ∈ E, IsOpen (patch e))
    (hne : ∀ e ∈ E, (patch e).Nonempty)
    (hpatch : ∀ e ∈ E, ∀ w ∈ patch e, ∀ i j, 0 < eval w (p i j) * f e i j) :
    ∃ F : Finset (Finset Y), F.card ≤ C*(2^b)^H ∧ (∀ l ∈ F, U*l.card ≤ n) ∧
      L*(uncovered E (fun e => rowList A (f e)) F).card ≤
        E.card + L*MarkerWallBudget10 H (d*2^b) := by
  classical
  obtain ⟨w,hw,hwall,-⟩ := MarkerGenericFinset10 (d*2^b) E patch ho hne
  obtain ⟨m⟩ := cut b E w
  let heavy := m.I.filter fun c => n < 2*U*cost A p c
  let light := m.I.filter fun c => 2*U*cost A p c ≤ n
  have hfine : ∀c ∈ light, ∃ e ∈ E, w e ∈ c := by
    intro c hc
    obtain ⟨e,he,hn,rfl⟩ := m.mem_I.mp (filter_subset _ _ hc)
    exact ⟨e,he,mem_connectedComponentIn hn⟩
  choose seed hseed hcell using hfine
  let key (c : ↥light) := rowList A (f (seed c c.prop)) ∪ touched A p c.val
  let F := light.attach.image key
  refine ⟨F, (card_image_le.trans ?_), ?_, ?_⟩
  · rw [card_attach]
    exact (card_filter_le ..).trans m.card_le
  · intro l hlF
    obtain ⟨c,-,rfl⟩ := mem_image.mp hlF
    have hlc := (mem_filter.mp c.prop).2
    have hh := Nat.mul_le_mul_left (2*U) (touched_le_cost A p c.val)
    have hu := card_union_le (rowList A (f (seed c c.prop))) (touched A p c.val)
    have h1 := hl _ (hseed _ c.prop)
    dsimp [key]
    have : 2 * (U*(rowList A (f (seed c c.prop)) ∪ touched A p c.val).card) ≤ 2*n := calc
      _ ≤ (2*U)*((rowList A (f (seed c c.prop))).card + (touched A p c.val).card) := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu
      _ ≤ n+n := by rw [Nat.mul_add]; exact Nat.add_le_add h1 (hh.trans hlc)
      _ = _ := (two_mul _).symm
    omega
  · let wall := E.filter fun e => eval (w e) m.P = 0
    let bad := heavy.biUnion fun c => E.filter fun e => w e ∈ c
    have hsub : uncovered E (fun e => rowList A (f e)) F ⊆ wall ∪ bad := by
      intro e he
      obtain ⟨he,hebad⟩ := mem_filter.mp he
      by_cases hz : eval (w e) m.P = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨he,hz⟩)
      obtain ⟨hc,hxc⟩ := m.strict_cell he hz
      let c := cell m.P (w e)
      by_cases hH : n < 2*U*cost A p c
      · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,hH⟩,mem_filter.mpr ⟨he,hxc⟩⟩)
      have hlc : c ∈ light := mem_filter.mpr ⟨hc,by omega⟩
      let c' : ↥light := ⟨c,hlc⟩
      apply (hebad ⟨key c',mem_image_of_mem _ (mem_attach ..),?_⟩).elim
      exact rowList_subset A p (m.cell_spec hc).2.1.isPreconnected hxc (hcell c hlc)
        (hpatch e he _ (hw e he))
        (hpatch _ (hseed c hlc) _ (hw _ (hseed c hlc)))
    have hwB : wall.card ≤ MarkerWallBudget10 H (d*2^b) := hwall m.P m.nonzero m.degree_le
    have hcB : L*bad.card ≤ E.card :=
      heavy_le (2^b) C n U L (Nat.one_le_pow _ _ (by decide)) Hpos hn hk E w m.I _
        (sum_cost A p hA (fun i j => m.hits_le _ (hp i j).1 (hp i j).2)) m.load_le
    have hs := (Finset.card_le_card hsub).trans (card_union_le ..)
    calc
      _ ≤ L*(wall.card + bad.card) := Nat.mul_le_mul_left _ hs
      _ = L*bad.card + L*wall.card := by rw [Nat.mul_add, Nat.add_comm]
      _ ≤ _ := Nat.add_le_add hcB (Nat.mul_le_mul_left _ hwB)

end
end Erdos1083.MarkerLists10
