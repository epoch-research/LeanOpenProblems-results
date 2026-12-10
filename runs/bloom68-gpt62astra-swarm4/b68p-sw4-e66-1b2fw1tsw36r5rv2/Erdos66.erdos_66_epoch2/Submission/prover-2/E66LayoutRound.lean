import Submission.E66LayoutBase

/-! Geometry of the uniform layout and of the merge and grow rounds. All intervals below
are half-open. The results allow zero factors and the two endpoints of a round. -/
namespace E66Layout

namespace Layout

/-- Positive-width tilings of successive bit intervals cannot share even a single slot. -/
theorem IsTiling.disjoint_of_le {s t : Finset Slot} {a b c d : ℕ}
    (hs : IsTiling s a b) (ht : IsTiling t c d) (h : b ≤ c) : Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨hp, _, hstop⟩ := hs.1 u hu
  have hstart := (ht.1 u hv).2.1
  unfold Slot.stop at hstop
  omega

theorem IsTiling.append {s t : Finset Slot} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hs : IsTiling s a b) (ht : IsTiling t b c) : IsTiling (s ∪ t) a c := by
  constructor
  · intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨hp, hstart, hstop⟩ := hs.1 u h
      exact ⟨hp, hstart, hstop.trans hbc⟩
    · obtain ⟨hp, hstart, hstop⟩ := ht.1 u h
      exact ⟨hp, hab.trans hstart, hstop⟩
  · intro i hai hic
    by_cases hib : i < b
    · obtain ⟨u, ⟨hu, hi⟩, huniq⟩ := hs.2 i hai hib
      refine ⟨u, ⟨Finset.mem_union_left _ hu, hi⟩, ?_⟩
      rintro v ⟨hv,hvi⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · exact huniq v ⟨hv,hvi⟩
      · exact (hib.not_ge ((ht.1 v hv).2.1.trans hvi.1)).elim
    · obtain ⟨u, ⟨hu, hi⟩, huniq⟩ := ht.2 i (by omega) hic
      refine ⟨u, ⟨Finset.mem_union_right _ hu, hi⟩, ?_⟩
      rintro v ⟨hv,hvi⟩
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (hib (hvi.2.trans_le (hs.1 v hv).2.2)).elim
      · exact huniq v ⟨hv,hvi⟩

theorem Regular.slots_tiling {L : Layout} (h : L.Regular) :
    IsTiling L.slots 0 (2*L.half) := h.xpos.append (by omega) (by omega) h.ypos

theorem Regular.disjoint_slots {L : Layout} (h : L.Regular) : Disjoint L.xslots L.yslots :=
  h.xpos.disjoint_of_le h.ypos le_rfl

theorem Regular.xslots_card {L : Layout} (h : L.Regular) : L.xslots.card = L.links.card :=
  Finset.card_image_of_injOn h.xmono

theorem Regular.yslots_card {L : Layout} (h : L.Regular) : L.yslots.card = L.links.card :=
  Finset.card_image_of_injOn h.ymono

theorem Regular.slots_card {L : Layout} (h : L.Regular) : L.slots.card = 2*L.links.card := by
  rw [slots, Finset.card_union_of_disjoint h.disjoint_slots, h.xslots_card, h.yslots_card, two_mul]

end Layout

/-- Package interval coverage with the number of slots so adjacent intervals can be counted
without separately proving injectivity for each of the three kinds of links. -/
private def Cuts (s : Finset Slot) (lo hi n : ℕ) := Layout.IsTiling s lo hi ∧ s.card = n

private theorem Cuts.append {s t : Finset Slot} {a b c n m : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hs : Cuts s a b n) (ht : Cuts t b c m) : Cuts (s ∪ t) a c (n+m) :=
  ⟨hs.1.append hab hbc ht.1, by
    rw [Finset.card_union_of_disjoint (hs.1.disjoint_of_le ht.1 le_rfl), hs.2, ht.2]⟩

private def cell (w i : ℕ) : Slot := ⟨i*w,w⟩
private def cells (w lo hi : ℕ) := (Finset.Ico lo hi).image (cell w)

private theorem mem_cells {w lo hi : ℕ} {s : Slot} :
    s ∈ cells w lo hi ↔ ∃ i, lo ≤ i ∧ i < hi ∧ cell w i = s := by
  simp [cells, and_assoc]

private theorem cells_cut {w : ℕ} (hw : 0 < w) (lo hi : ℕ) :
    Cuts (cells w lo hi) (lo*w) (hi*w) (hi-lo) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨i, hlo, hhi, rfl⟩ := mem_cells.mp hs
    exact ⟨hw, Nat.mul_le_mul_right w hlo, by
      simpa [cell, Slot.stop, Nat.succ_mul] using Nat.mul_le_mul_right w hhi⟩
  · intro b hlo hhi
    refine ⟨cell w (b/w), ⟨mem_cells.mpr ⟨_, (Nat.le_div_iff_mul_le hw).2 hlo,
      (Nat.div_lt_iff_lt_mul hw).2 hhi, rfl⟩, Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hw⟩, ?_⟩
    rintro s ⟨hs, hb⟩
    obtain ⟨i, _, _, rfl⟩ := mem_cells.mp hs
    have hdiv : b/w = i := Nat.div_eq_of_lt_le hb.1 (by
      simpa [cell, Slot.stop, Nat.succ_mul] using hb.2)
    rw [hdiv]
  · unfold cells
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hw (congrArg Slot.start h)

private theorem atom_align (w i j : ℕ) :
    (atom w i j).bits ∣ (atom w i j).x ∧ (atom w i j).bits ∣ (atom w i j).y :=
  ⟨Nat.dvd_mul_left .., Nat.dvd_mul_left ..⟩

theorem mem_uniform_links {w d : ℕ} {σ : Equiv.Perm (Fin d)} {e : Link} :
    e ∈ (uniform w d σ).links ↔ ∃ i : Fin d, atom w i.val (d+(σ i).val) = e := by
  simp [uniform]

/-- In a uniform layout the permutation changes only pairings, not the two grids. -/
private theorem uniform_slots (w d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (uniform w d σ).xslots = cells w 0 d ∧ (uniform w d σ).yslots = cells w d (2*d) := by
  constructor <;> ext s
  · rw [Layout.xslots, Finset.mem_image, mem_cells]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, rfl⟩ := mem_uniform_links.mp he
      exact ⟨i.val, by omega, i.isLt, rfl⟩
    · rintro ⟨i, _, hi, rfl⟩
      exact ⟨_, mem_uniform_links.mpr ⟨⟨i,hi⟩, rfl⟩, rfl⟩
  · rw [Layout.yslots, Finset.mem_image, mem_cells]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, rfl⟩ := mem_uniform_links.mp he
      exact ⟨d+(σ i).val, by omega, by omega, rfl⟩
    · rintro ⟨j, hlo, hhi, rfl⟩
      obtain ⟨i, hi⟩ := σ.surjective (⟨j-d, by omega⟩ : Fin d)
      refine ⟨_, mem_uniform_links.mpr ⟨i,rfl⟩, ?_⟩
      change cell w (d+(σ i).val) = cell w j
      rw [hi]; congr 1; simp; omega

/-- Recover both injectivity fields from the two projection counts. -/
private theorem regular_of_cuts {L : Layout} {n : ℕ}
    (hx : Cuts L.xslots 0 L.half n) (hy : Cuts L.yslots L.half (2*L.half) n)
    (hc : L.links.card ≤ n) (ha : ∀ e ∈ L.links, e.bits ∣ e.x ∧ e.bits ∣ e.y) :
    L.Regular ∧ L.links.card = n := by
  have hn : n ≤ L.links.card := hx.2 ▸ (Finset.card_image_le : L.xslots.card ≤ L.links.card)
  have hn' := hc.antisymm hn
  exact ⟨⟨hx.1, hy.1, Finset.card_image_iff.mp (hx.2.trans hn'.symm),
    Finset.card_image_iff.mp (hy.2.trans hn'.symm), ha⟩, hn'⟩

private theorem uniform_spec {w : ℕ} (hw : 0 < w) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (uniform w d σ).Regular ∧ (uniform w d σ).links.card = d := by
  obtain ⟨hx,hy⟩ := uniform_slots w d σ
  apply regular_of_cuts
  · rw [hx]; simpa [uniform] using cells_cut hw 0 d
  · rw [hy]; simpa [uniform, Nat.two_mul, Nat.add_mul] using cells_cut hw d (2*d)
  · simpa [uniform] using
      (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin d => atom w i.val (d+(σ i).val)))
  · intro e he
    obtain ⟨i,rfl⟩ := mem_uniform_links.mp he
    apply atom_align

theorem uniform_regular {w : ℕ} (hw : 0 < w) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (uniform w d σ).Regular := (uniform_spec hw d σ).1

theorem uniform_card {w : ℕ} (hw : 0 < w) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (uniform w d σ).links.card = d := (uniform_spec hw d σ).2

theorem uniform_width {w d : ℕ} {σ : Equiv.Perm (Fin d)} {e : Link}
    (he : e ∈ (uniform w d σ).links) : e.bits = w := by
  obtain ⟨i,rfl⟩ := mem_uniform_links.mp he
  rfl

/-- Internal common constructor: consume `k` consecutive width-`w` links to produce
 two width-`k*w` links. The exported constructors are the cases `k=2` and `k=1`. -/
private def rnd (k w d g : ℕ) : Layout :=
  ⟨(d+g)*(k*w),
    (Finset.range g).image (fun j => atom (k*w) j (2*d+2*j)) ∪
    (Finset.range g).image (fun j => atom (k*w) (d+j) (2*d+2*j+1)) ∪
    (Finset.Ico (k*g) (k*d)).image (fun i => atom w i (k*d+i))⟩

private theorem merge_eq (w d g : ℕ) : merge w d g = rnd 2 w d g := by
  unfold merge rnd; congr 1; ring

private theorem grow_eq (w d g : ℕ) : grow w d g = rnd 1 w d g := by simp [grow, rnd]

private theorem mem_rnd {k w d g : ℕ} {e : Link} : e ∈ (rnd k w d g).links ↔
    (∃ j < g, atom (k*w) j (2*d+2*j) = e) ∨
    (∃ j < g, atom (k*w) (d+j) (2*d+2*j+1) = e) ∨
    (∃ i, k*g ≤ i ∧ i < k*d ∧ atom w i (k*d+i) = e) := by
  simp [rnd, and_assoc]

private theorem rnd_xslots (k w d g : ℕ) : (rnd k w d g).xslots =
    cells (k*w) 0 g ∪ cells w (k*g) (k*d) ∪ cells (k*w) d (d+g) := by
  ext s
  simp only [Layout.xslots, Finset.mem_image, Finset.mem_union, mem_cells]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases mem_rnd.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩
    · exact Or.inl (Or.inl ⟨j, by omega, hj, rfl⟩)
    · exact Or.inr ⟨d+j, by omega, by omega, rfl⟩
    · exact Or.inl (Or.inr ⟨i,hlo,hhi,rfl⟩)
  · rintro ((⟨j,_,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩) | ⟨i,hlo,hhi,rfl⟩)
    · exact ⟨_, mem_rnd.mpr (.inl ⟨j,hj,rfl⟩), rfl⟩
    · exact ⟨_, mem_rnd.mpr (.inr (.inr ⟨i,hlo,hhi,rfl⟩)), rfl⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hlo
      exact ⟨_, mem_rnd.mpr (.inr (.inl ⟨j,by omega,rfl⟩)), rfl⟩

private theorem rnd_yslots (k w d g : ℕ) : (rnd k w d g).yslots =
    cells w (k*d+k*g) (2*(k*d)) ∪ cells (k*w) (2*d) (2*d+2*g) := by
  ext s
  simp only [Layout.yslots, Finset.mem_image, Finset.mem_union, mem_cells]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases mem_rnd.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩
    · exact Or.inr ⟨2*d+2*j, by omega, by omega, rfl⟩
    · exact Or.inr ⟨2*d+2*j+1, by omega, by omega, rfl⟩
    · exact Or.inl ⟨k*d+i, by omega, by omega, rfl⟩
  · rintro (⟨i,hlo,hhi,rfl⟩ | ⟨t,hlo,hhi,rfl⟩)
    · refine ⟨_, mem_rnd.mpr (.inr (.inr ⟨i-k*d,by omega,by omega,rfl⟩)), ?_⟩
      change cell w (k*d+(i-k*d)) = cell w i
      congr 1; omega
    · let j := (t-2*d)/2
      have hj : j < g := by dsimp [j]; omega
      have h : 2*d+2*j = t ∨ 2*d+2*j+1 = t := by dsimp [j]; omega
      rcases h with h | h
      · exact ⟨_, mem_rnd.mpr (.inl ⟨j,hj,rfl⟩), congrArg (cell (k*w)) h⟩
      · exact ⟨_, mem_rnd.mpr (.inr (.inl ⟨j,hj,rfl⟩)), congrArg (cell (k*w)) h⟩

private theorem rnd_spec {k w d g : ℕ} (hk : 0 < k) (hw : 0 < w) (hg : g ≤ d) :
    (rnd k w d g).Regular ∧ (rnd k w d g).links.card = g+(k*d-k*g)+g := by
  let u := k*w
  have hu : 0 < u := Nat.mul_pos hk hw
  have hgd := Nat.mul_le_mul_right u hg
  have kgw : k*g*w = g*u := by dsimp [u]; ring
  have kdw : k*d*w = d*u := by dsimp [u]; ring
  have hx₁ : Cuts (cells u 0 g) 0 (g*u) g := by simpa using cells_cut hu 0 g
  have hx₂ : Cuts (cells w (k*g) (k*d)) (g*u) (d*u) (k*d-k*g) := by
    rw [← kgw, ← kdw]; exact cells_cut hw _ _
  have hx₃ : Cuts (cells u d (d+g)) (d*u) ((d+g)*u) g := by simpa using cells_cut hu d (d+g)
  have htop : (2*(k*d))*w = (2*d)*u := by dsimp [u]; ring
  have hy₁ := cells_cut hw (k*d+k*g) (2*(k*d))
  rw [show (k*d+k*g)*w = (d+g)*u by dsimp [u]; ring, htop,
    show 2*(k*d)-(k*d+k*g) = k*d-k*g by omega] at hy₁
  have hy₂ := cells_cut hu (2*d) (2*d+2*g)
  rw [show (2*d+2*g)*u = 2*((d+g)*u) by ring, Nat.add_sub_cancel_left] at hy₂
  apply regular_of_cuts
  · rw [rnd_xslots]
    exact (hx₁.append (by omega) hgd hx₂).append (by omega) (Nat.mul_le_mul_right u (by omega)) hx₃
  · rw [rnd_yslots]
    have ht : (2*d)*u ≤ 2*((d+g)*u) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right u (by omega))
    have hy := hy₁.append (Nat.mul_le_mul_right u (by omega)) ht hy₂
    simpa only [u, rnd, show k*d-k*g + 2*g = g+(k*d-k*g)+g by omega] using hy
  · unfold rnd
    have h := (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le (s := Finset.range g) (f := fun j => atom (k*w) j (2*d+2*j)))
        (Finset.card_image_le (s := Finset.range g) (f := fun j => atom (k*w) (d+j) (2*d+2*j+1)))))
      (Finset.card_image_le (s := Finset.Ico (k*g) (k*d)) (f := fun i => atom w i (k*d+i))))
    simp only [Finset.card_range, Nat.card_Ico] at h
    exact h.trans (by omega)
  · intro e he
    rcases mem_rnd.mp he with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ | ⟨i,_,_,rfl⟩ <;> apply atom_align

theorem merge_regular {w d g : ℕ} (hw : 0 < w) (hg : g ≤ d) : (merge w d g).Regular := by
  rw [merge_eq]; exact (rnd_spec (by decide : 0 < 2) hw hg).1

theorem grow_regular {w d g : ℕ} (hw : 0 < w) (hg : g ≤ d) : (grow w d g).Regular := by
  rw [grow_eq]; exact (rnd_spec (by decide : 0 < 1) hw hg).1

theorem merge_card {w d g : ℕ} (hw : 0 < w) (hg : g ≤ d) : (merge w d g).links.card = 2*d := by
  rw [merge_eq, (rnd_spec (by decide : 0 < 2) hw hg).2]; omega

theorem grow_card {w d g : ℕ} (hw : 0 < w) (hg : g ≤ d) : (grow w d g).links.card = d+g := by
  rw [grow_eq, (rnd_spec (by decide : 0 < 1) hw hg).2]; simp; omega

/-- Exact incidence classes, with strict upper index bounds in all three classes. -/
theorem mem_merge_links {w d g : ℕ} {e : Link} : e ∈ (merge w d g).links ↔
    (∃ j < g, atom (2*w) j (2*d+2*j) = e) ∨
    (∃ j < g, atom (2*w) (d+j) (2*d+2*j+1) = e) ∨
    (∃ i, 2*g ≤ i ∧ i < 2*d ∧ atom w i (2*d+i) = e) := by rw [merge_eq, mem_rnd]

theorem mem_grow_links {w d g : ℕ} {e : Link} : e ∈ (grow w d g).links ↔
    (∃ j < g, atom w j (2*d+2*j) = e) ∨
    (∃ j < g, atom w (d+j) (2*d+2*j+1) = e) ∨
    (∃ i, g ≤ i ∧ i < d ∧ atom w i (d+i) = e) := by simp only [grow_eq, mem_rnd, one_mul]

theorem merge_width {w d g : ℕ} {e : Link} (he : e ∈ (merge w d g).links) :
    e.bits = w ∨ e.bits = 2*w := by
  rcases mem_merge_links.mp he with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ | ⟨i,_,_,rfl⟩ <;> simp [atom]

theorem grow_width {w d g : ℕ} {e : Link} (he : e ∈ (grow w d g).links) : e.bits = w := by
  rcases mem_grow_links.mp he with ⟨j,_,rfl⟩ | ⟨j,_,rfl⟩ | ⟨i,_,_,rfl⟩ <;> rfl

/-- The completed upper grid alternates the partners of the old x's and of the new x's.
The inverse reads parity and then divides by two. This also works on `Fin 0`. -/
def interlace (d : ℕ) : Equiv.Perm (Fin (2*d)) where
  toFun i := ⟨if i.val < d then 2*i.val else 2*(i.val-d)+1, by split <;> omega⟩
  invFun j := ⟨if j.val % 2 = 0 then j.val/2 else d+j.val/2, by split <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv j := by apply Fin.ext; dsimp; split_ifs <;> omega

theorem interlace_first {d : ℕ} {i : Fin (2*d)} (hi : i.val < d) :
    (interlace d i).val = 2*i.val := by simp [interlace,hi]

theorem interlace_second {d : ℕ} {i : Fin (2*d)} (hi : d ≤ i.val) :
    (interlace d i).val = 2*(i.val-d)+1 := by simp [interlace, Nat.not_lt.mpr hi]

private theorem eq_layout {L M : Layout} (h : L.half = M.half) (h' : L.links = M.links) : L=M := by
  cases L; cases M; congr

private theorem rnd_zero (k w d : ℕ) : rnd k w d 0 = uniform w (k*d) (Equiv.refl _) := by
  apply eq_layout
  · change (d+0)*(k*w) = k*d*w; ring
  · ext e
    rw [mem_rnd, mem_uniform_links]
    simp only [Nat.not_lt_zero, false_and, exists_false, false_or, Nat.mul_zero,
      Nat.zero_le, true_and, Equiv.refl_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.val,i.isLt,rfl⟩

@[simp] theorem merge_zero (w d : ℕ) : merge w d 0 = uniform w (2*d) (Equiv.refl _) := by
  rw [merge_eq, rnd_zero]

@[simp] theorem grow_zero (w d : ℕ) : grow w d 0 = uniform w d (Equiv.refl _) := by
  rw [grow_eq, rnd_zero]; exact congrArg (fun n => uniform w n (Equiv.refl _)) (one_mul d)

private theorem rnd_done (k w d : ℕ) : rnd k w d d = uniform (k*w) (2*d) (interlace d) := by
  apply eq_layout
  · change (d+d)*(k*w) = (2*d)*(k*w); ring
  · ext e
    rw [mem_rnd, mem_uniform_links]
    constructor
    · rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩)
      · let i : Fin (2*d) := ⟨j, by omega⟩
        refine ⟨i, ?_⟩; rw [interlace_first (show i.val < d from hj)]
      · let i : Fin (2*d) := ⟨d+j, by omega⟩
        refine ⟨i, ?_⟩; rw [interlace_second (show d ≤ i.val from Nat.le_add_right ..)]
        simp [i, Nat.add_assoc]
      · omega
    · rintro ⟨i,rfl⟩
      by_cases hi : i.val < d
      · exact .inl ⟨i.val, hi, by rw [interlace_first hi]⟩
      · refine .inr (.inl ⟨i.val-d, by omega, ?_⟩)
        rw [interlace_second (by omega), Nat.add_sub_of_le (by omega : d ≤ i.val), Nat.add_assoc]

/-- A merge doubles the width, retains `2*d` factors and interlaces the upper partners. -/
theorem merge_done (w d : ℕ) : merge w d d = uniform (2*w) (2*d) (interlace d) := by
  rw [merge_eq, rnd_done]

/-- A grow retains the width, doubles the factor count and uses the same interlacing. -/
theorem grow_done (w d : ℕ) : grow w d d = uniform w (2*d) (interlace d) := by
  simp only [grow_eq, rnd_done, one_mul]

/-- Compact incidence bounds are in units of the link's *own* width. -/
theorem uniform_indices {w d : ℕ} {σ : Equiv.Perm (Fin d)} {e : Link} (hw : 0 < w)
    (he : e ∈ (uniform w d σ).links) : e.xi < d ∧ d ≤ e.yi ∧ e.yi < 2*d := by
  obtain ⟨i,rfl⟩ := mem_uniform_links.mp he
  simp only [atom, Link.xi, Link.yi, Nat.mul_div_left _ hw]; omega

theorem merge_indices {w d g : ℕ} {e : Link} (hw : 0 < w) (hg : g ≤ d)
    (he : e ∈ (merge w d g).links) : e.xi < 2*d ∧ 2*d ≤ e.yi ∧ e.yi < 4*d := by
  have hu : 0 < 2*w := by omega
  rcases mem_merge_links.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩ <;>
    simp only [atom, Link.xi, Link.yi, Nat.mul_div_left _ hu, Nat.mul_div_left _ hw] <;> omega

theorem grow_indices {w d g : ℕ} {e : Link} (hw : 0 < w) (hg : g ≤ d)
    (he : e ∈ (grow w d g).links) : e.xi < d+g ∧ d+g ≤ e.yi ∧ e.yi < 2*(d+g) := by
  rcases mem_grow_links.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩ <;>
    simp only [atom, Link.xi, Link.yi, Nat.mul_div_left _ hw] <;> omega

namespace Layout

theorem Regular.y_range {L : Layout} (h : L.Regular) {e : Link} (he : e ∈ L.links) :
    L.half ≤ e.y ∧ e.y < 2*L.half := by
  have hv := h.ypos.1 e.ys (Finset.mem_image_of_mem Link.ys he)
  change 0 < e.bits ∧ L.half ≤ e.y ∧ e.y+e.bits ≤ 2*L.half at hv
  omega

/-- Exact local change. On the old side the discarded partners are at the bottom of y;
on the new side the two fresh partners are at or above the old exclusive upper bound. -/
structure Promotion (L M : Layout) (retired born : Finset Link) : Prop where
  removed : L.links \ M.links = retired
  added : M.links \ L.links = born
  common_old : L.links ∩ M.links = L.links.filter fun e => M.half ≤ e.y
  common_new : L.links ∩ M.links = M.links.filter fun e => e.y < 2*L.half

theorem Promotion.symmDiff_card {L M : Layout} {r b : Finset Link} (h : Promotion L M r b) :
    (symmDiff L.links M.links).card = r.card + b.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint, h.removed, h.added]
  exact Finset.disjoint_left.mpr fun _ he he' => (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp he').1

/-- The literal ordinary bit constraints on a specified set of physical links. -/
def HoldsOn (s : Finset Link) (R : Link → ℕ → ℕ → Prop) (a : ℕ) : Prop :=
  ∀ e ∈ s, R e (e.xs.value a) (e.ys.value a)

private theorem holds_union (s t : Finset Link) (R : Link → ℕ → ℕ → Prop) (a : ℕ) :
    HoldsOn (s ∪ t) R a ↔ HoldsOn s R a ∧ HoldsOn t R a := by
  simp [HoldsOn, or_imp, forall_and]

/-- Both sides test *the same predicate on the same ordinary digits* on the common links;
no relabeling, extraction in a new radix, or assumption about `R` is necessary. -/
theorem Promotion.holds_iff {L M : Layout} {r b : Finset Link} (h : Promotion L M r b)
    (R : Link → ℕ → ℕ → Prop) (a : ℕ) :
    (L.holds R a ↔ HoldsOn (L.links ∩ M.links) R a ∧ HoldsOn r R a) ∧
    (M.holds R a ↔ HoldsOn (L.links ∩ M.links) R a ∧ HoldsOn b R a) := by
  change (HoldsOn L.links R a ↔ _) ∧ (HoldsOn M.links R a ↔ _)
  rw [← h.removed, ← h.added, ← holds_union, ← holds_union, Finset.union_comm,
    Finset.sdiff_union_inter, Finset.inter_comm, Finset.union_comm, Finset.sdiff_union_inter]
  exact ⟨Iff.rfl, Iff.rfl⟩

private theorem promotion_of_exchange {L M : Layout} {r b : Finset Link}
    (hL : L.Regular) (hM : M.Regular)
    (ho : L.links ⊆ M.links ∪ r) (hn : M.links ⊆ L.links ∪ b)
    (hr : r ⊆ L.links) (hb : b ⊆ M.links)
    (hrlo : ∀ e ∈ r, e.y < M.half) (hbhi : ∀ e ∈ b, 2*L.half ≤ e.y) :
    Promotion L M r b := by
  constructor <;> ext e
  · rw [Finset.mem_sdiff]
    exact ⟨fun ⟨he,hm⟩ => (Finset.mem_union.mp (ho he)).resolve_left hm,
      fun he => ⟨hr he, fun hm => (hrlo _ he).not_ge (hM.y_range hm).1⟩⟩
  · rw [Finset.mem_sdiff]
    exact ⟨fun ⟨he,hl⟩ => (Finset.mem_union.mp (hn he)).resolve_left hl,
      fun he => ⟨hb he, fun hl => (hL.y_range hl).2.not_ge (hbhi _ he)⟩⟩
  · rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hl,hm⟩ => ⟨hl,(hM.y_range hm).1⟩, fun ⟨hl,hy⟩ =>
      ⟨hl,(Finset.mem_union.mp (ho hl)).resolve_right (fun he => (hrlo _ he).not_ge hy)⟩⟩
  · rw [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hl,hm⟩ => ⟨hm,(hL.y_range hl).2⟩, fun ⟨hm,hy⟩ =>
      ⟨(Finset.mem_union.mp (hn hm)).resolve_right (fun he => hy.not_ge (hbhi _ he)),hm⟩⟩

end Layout

/-- The old run consumed by promotion `g → g+1`: one link for grow, two for merge. -/
def retiringLinks (k w d g : ℕ) :=
  (Finset.Ico (k*g) (k*(g+1))).image fun i => atom w i (k*d+i)

/-- New links at output width `u`, with consecutive partners on top. -/
def appendedLinks (u d g : ℕ) : Finset Link :=
  {atom u g (2*d+2*g), atom u (d+g) (2*d+2*g+1)}

private theorem mem_retiring {k w d g : ℕ} {e : Link} : e ∈ retiringLinks k w d g ↔
    ∃ i, k*g ≤ i ∧ i < k*(g+1) ∧ atom w i (k*d+i) = e := by simp [retiringLinks, and_assoc]

private theorem rnd_promotion {k w d g : ℕ} (hk : 0 < k) (hw : 0 < w) (hg : g < d) :
    Layout.Promotion (rnd k w d g) (rnd k w d (g+1)) (retiringLinks k w d g) (appendedLinks (k*w) d g) := by
  have hs := Nat.mul_le_mul_left k (Nat.le_succ g)
  have hd := Nat.mul_le_mul_left k hg
  apply Layout.promotion_of_exchange (rnd_spec hk hw hg.le).1 (rnd_spec hk hw hg).1
  · intro e he
    apply Finset.mem_union.mpr
    rcases mem_rnd.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩
    · exact .inl (mem_rnd.mpr (.inl ⟨j,by omega,rfl⟩))
    · exact .inl (mem_rnd.mpr (.inr (.inl ⟨j,by omega,rfl⟩)))
    · by_cases h : i < k*(g+1)
      · exact .inr (mem_retiring.mpr ⟨i,hlo,h,rfl⟩)
      · exact .inl (mem_rnd.mpr (.inr (.inr ⟨i,Nat.le_of_not_gt h,hhi,rfl⟩)))
  · intro e he
    apply Finset.mem_union.mpr
    rcases mem_rnd.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨i,hlo,hhi,rfl⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact .inl (mem_rnd.mpr (.inl ⟨j,h,rfl⟩))
      · exact .inr (by simp [appendedLinks])
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact .inl (mem_rnd.mpr (.inr (.inl ⟨j,h,rfl⟩)))
      · exact .inr (by simp [appendedLinks])
    · exact .inl (mem_rnd.mpr (.inr (.inr ⟨i,hs.trans hlo,hhi,rfl⟩)))
  · intro e he
    obtain ⟨i,hlo,hhi,rfl⟩ := mem_retiring.mp he
    exact mem_rnd.mpr (.inr (.inr ⟨i,hlo,hhi.trans_le hd,rfl⟩))
  · intro e he
    simp only [appendedLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_rnd.mpr (.inl ⟨g,by omega,rfl⟩)
    · exact mem_rnd.mpr (.inr (.inl ⟨g,by omega,rfl⟩))
  · intro e he
    obtain ⟨i,_,hi,rfl⟩ := mem_retiring.mp he
    change (k*d+i)*w < (d+(g+1))*(k*w)
    rw [show (d+(g+1))*(k*w) = (k*d+k*(g+1))*w by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hw
  · intro e he
    change 2*((d+g)*(k*w)) ≤ _
    rw [show 2*((d+g)*(k*w)) = (2*d+2*g)*(k*w) by ring]
    simp only [appendedLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact le_rfl
    · exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem merge_promotion {w d g : ℕ} (hw : 0 < w) (hg : g < d) :
    Layout.Promotion (merge w d g) (merge w d (g+1)) (retiringLinks 2 w d g) (appendedLinks (2*w) d g) := by
  simpa only [merge_eq] using rnd_promotion (by decide : 0 < 2) hw hg

theorem grow_promotion {w d g : ℕ} (hw : 0 < w) (hg : g < d) :
    Layout.Promotion (grow w d g) (grow w d (g+1)) (retiringLinks 1 w d g) (appendedLinks w d g) := by
  simpa only [grow_eq, one_mul] using rnd_promotion (by decide : 0 < 1) hw hg

theorem retiringLinks_card (k : ℕ) {w : ℕ} (hw : 0 < w) (d g : ℕ) : (retiringLinks k w d g).card = k := by
  unfold retiringLinks
  rw [Finset.card_image_of_injOn, Nat.card_Ico, Nat.mul_succ, Nat.add_sub_cancel_left]
  intro i _ j _ h
  exact Nat.eq_of_mul_eq_mul_right hw (congrArg Link.x h)

theorem appendedLinks_card {u : ℕ} (hu : 0 < u) (d g : ℕ) : (appendedLinks u d g).card = 2 := by
  apply Finset.card_pair
  intro h
  have h' : 2*d+2*g = 2*d+2*g+1 := Nat.eq_of_mul_eq_mul_right hu (congrArg Link.y h)
  omega

theorem merge_symmDiff_card {w d g : ℕ} (hw : 0 < w) (hg : g < d) :
    (symmDiff (merge w d g).links (merge w d (g+1)).links).card = 4 := by
  rw [(merge_promotion hw hg).symmDiff_card, retiringLinks_card _ hw, appendedLinks_card (by omega)]

theorem grow_symmDiff_card {w d g : ℕ} (hw : 0 < w) (hg : g < d) :
    (symmDiff (grow w d g).links (grow w d (g+1)).links).card = 3 := by
  rw [(grow_promotion hw hg).symmDiff_card, retiringLinks_card _ hw, appendedLinks_card hw]

theorem merge_symmDiff_card_le {w d g : ℕ} (hw : 0 < w) (hg : g < d) :
    (symmDiff (merge w d g).links (merge w d (g+1)).links).card ≤ 4 := (merge_symmDiff_card hw hg).le

theorem grow_symmDiff_card_le {w d g : ℕ} (hw : 0 < w) (hg : g < d) :
    (symmDiff (grow w d g).links (grow w d (g+1)).links).card ≤ 4 := by rw [grow_symmDiff_card hw hg]; decide

#print axioms uniform_regular
#print axioms merge_regular
#print axioms grow_regular
#print axioms Layout.Regular.slots_tiling
#print axioms Layout.Regular.disjoint_slots
#print axioms Layout.Regular.xslots_card
#print axioms Layout.Regular.yslots_card
#print axioms Layout.Regular.slots_card
#print axioms uniform_card
#print axioms merge_card
#print axioms grow_card
#print axioms uniform_width
#print axioms merge_width
#print axioms grow_width
#print axioms mem_uniform_links
#print axioms mem_merge_links
#print axioms mem_grow_links
#print axioms uniform_indices
#print axioms merge_indices
#print axioms grow_indices
#print axioms interlace_first
#print axioms interlace_second
#print axioms merge_zero
#print axioms grow_zero
#print axioms merge_done
#print axioms grow_done
#print axioms merge_promotion
#print axioms grow_promotion
#print axioms Layout.Promotion.holds_iff
#print axioms merge_symmDiff_card
#print axioms grow_symmDiff_card
#print axioms merge_symmDiff_card_le
#print axioms grow_symmDiff_card_le

end E66Layout
